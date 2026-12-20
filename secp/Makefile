.PHONY: check test cli cli-debug cli-release docwatch
check:
	cargo check --all-targets --all-features

test:
	cargo test
	cargo test --all-features

cli: cli-release
cli-debug:
	cargo build --features cli-rng
cli-release:
	cargo build --release --features cli-rng

docwatch:
	watch -n 5 cargo doc --all-features
