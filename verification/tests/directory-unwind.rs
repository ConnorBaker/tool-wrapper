use std::{env, fs, panic};

#[link(
    name = "directory_observe",
    kind = "static",
    modifiers = "+whole-archive"
)]
unsafe extern "C" {}

fn main() {
    panic::set_hook(Box::new(|info| eprintln!("panic {info}")));
    let root = env::args_os().nth(1).unwrap();
    match panic::catch_unwind(|| fs::remove_dir_all(root)) {
        Ok(Ok(())) => println!("returned success"),
        Ok(Err(error)) => println!("returned errno {}", error.raw_os_error().unwrap()),
        Err(_) => println!("caught panic"),
    }
}
