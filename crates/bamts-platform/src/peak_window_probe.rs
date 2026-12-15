pub(crate) fn reset_denial() -> Option<(&'static str, std::io::Error)> {
    #[cfg(target_os = "linux")]
    {
        let source = "/proc/self/clear_refs";
        match std::fs::OpenOptions::new().write(true).open(source) {
            Ok(_) => None,
            Err(error)
                if matches!(
                    error.kind(),
                    std::io::ErrorKind::PermissionDenied | std::io::ErrorKind::ReadOnlyFilesystem
                ) =>
            {
                Some((source, error))
            }
            Err(error) => panic!("failed to probe write access to {source}: {error}"),
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}
