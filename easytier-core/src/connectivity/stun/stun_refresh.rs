//! The Android app owns the preview core's stdin. Its only command is a
//! coalesced default-network change, never a destination or a STUN server.
use std::{
    io::Read,
    sync::{Arc, Mutex, MutexGuard},
};
use tokio::sync::Notify;

#[derive(Clone, Default)]
pub(super) struct Network(Arc<Mutex<u64>>);

impl Network {
    pub(super) fn listen(notify: Arc<Notify>, reset: impl Fn() + Send + 'static) -> Self {
        let network = Self::default();
        if std::env::var("CHATLINK_MESH_PREVIEW").as_deref() == Ok("1")
            && std::env::var("CHATLINK_STUN_REFRESH").as_deref() == Ok("1")
        {
            // No Tokio blocking task: stopping a runtime must never wait for stdin.
            let reader = network.clone();
            let _ = std::thread::Builder::new()
                .name("chatlink-network".into())
                .spawn(move || reader.read(std::io::stdin().lock(), &notify, reset));
        }
        network
    }

    fn read(&self, mut input: impl Read, notify: &Notify, reset: impl Fn()) {
        let mut buffer = [0; 64];
        loop {
            let count = match input.read(&mut buffer) {
                Ok(0) => break,
                Ok(n) => n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => break,
            };
            if buffer[..count].contains(&b'R') {
                let mut epoch = self.0.lock().unwrap();
                *epoch = epoch.wrapping_add(1);
                reset();
                notify.notify_waiters();
            }
        }
    }

    // Create the wait future before any network I/O, while holding the same
    // lock used by reset. A change during detection must wake even a loop
    // whose result failed, and cannot be followed by a stale cache write.
    pub(super) fn begin<'a>(&self, notify: &'a Notify) -> (u64, impl Future<Output = ()> + 'a) {
        let epoch = self.0.lock().unwrap();
        (*epoch, notify.notified())
    }

    pub(super) fn current(&self, epoch: u64) -> Option<MutexGuard<'_, u64>> {
        let guard = self.0.lock().unwrap();
        (*guard == epoch).then_some(guard)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{cell::Cell, time::Duration};
    use tokio::time::timeout;

    #[tokio::test]
    async fn refresh_wakes_all_detectors_even_before_first_poll() {
        let path = Network::default();
        let signal = Notify::new();
        let (old, udp) = path.begin(&signal);
        let (_, tcp) = path.begin(&signal);
        let (_, v6) = path.begin(&signal);
        let resets = Cell::new(0);
        path.read(&b"RRR"[..], &signal, || resets.set(resets.get() + 1));
        assert_eq!(resets.get(), 1);
        assert!(path.current(old).is_none());
        timeout(Duration::from_secs(1), async {
            udp.await;
            tcp.await;
            v6.await;
        })
        .await
        .unwrap();
        let (new, _) = path.begin(&signal);
        assert!(path.current(new).is_some());
    }

    #[test]
    fn unknown_bytes_and_eof_leave_snapshot_intact() {
        let path = Network::default();
        let signal = Notify::new();
        let (initial, _) = path.begin(&signal);
        path.read(&b"other"[..], &signal, || panic!("unexpected refresh"));
        assert!(path.current(initial).is_some());
    }
}
