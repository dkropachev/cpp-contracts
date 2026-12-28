# This is a transport runner, not a rebuilt verification toolchain.
# Build from the repository root:
#   docker build -f environment/publication/Dockerfile -t cpp-contracts-publication .
FROM --platform=linux/amd64 ubuntu@sha256:b70dd3c4c01054b2d52f59986b17a9b070612a0a8eee1bc8a8dde885bd120e18 AS builder
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates=20261130ubuntu0.24.04.1 curl=8.5.0-2ubuntu10.17 \
    gcc=4:13.2.0-7ubuntu1 libc6-dev=2.39-0ubuntu8.4 \
    && rm -rf /var/lib/apt/lists/*
ENV CARGO_HOME=/opt/rust/cargo RUSTUP_HOME=/opt/rust/rustup
ENV PATH=/opt/rust/cargo/bin:/usr/local/bin:/usr/bin:/bin
RUN curl --fail --location --retry 3 \
    "https://static.rust-lang.org/rustup/archive/1.28.2/x86_64-unknown-linux-gnu/rustup-init" \
    --output /tmp/rustup-init \
    && echo "20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c  /tmp/rustup-init" | sha256sum --check \
    && chmod +x /tmp/rustup-init \
    && RUSTUP_INIT_SKIP_PATH_CHECK=yes /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain 1.93.0 \
    && rm /tmp/rustup-init
WORKDIR /src
COPY rust /src/rust
RUN cargo build --manifest-path /src/rust/Cargo.toml --release --locked -p xtask --bin xtask

FROM --platform=linux/amd64 ubuntu@sha256:b70dd3c4c01054b2d52f59986b17a9b070612a0a8eee1bc8a8dde885bd120e18
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates=20261130ubuntu0.24.04.1 curl=8.5.0-2ubuntu10.17 \
    git=1:2.43.0-1ubuntu7.5 \
    skopeo=1.13.3+ds1-2ubuntu0.24.04.3 libicu74=74.2-1ubuntu3.3 \
    libkrb5-3=1.20.1-6ubuntu2.12 libssl3t64=3.0.13-0ubuntu3.18 zlib1g=1:1.3.dfsg-3.1ubuntu2.3 \
    && rm -rf /var/lib/apt/lists/*
RUN mkdir -p /opt/actions-runner /publication && \
    curl --fail --location --max-time 180 -o /tmp/runner.tar.gz \
    https://github.com/actions/runner/releases/download/v2.338.2/actions-runner-linux-x64-2.338.2.tar.gz && \
    echo 'baebf204307bac6193480852732f0aba2ae97b6c5597c244f4d5558390147c40  /tmp/runner.tar.gz' | sha256sum --check && \
    tar -xzf /tmp/runner.tar.gz -C /opt/actions-runner && rm /tmp/runner.tar.gz && \
    useradd --uid 1003 --create-home runner && chown -R 1003:1003 /opt/actions-runner
COPY --from=builder /src/rust/target/release/xtask /publication/xtask
COPY environment/publication/guard.sh /publication/guard.sh
RUN chmod 755 /publication/xtask /publication/guard.sh
USER 1003:1003
WORKDIR /opt/actions-runner
ENTRYPOINT ["/publication/xtask", "toolchain"]
CMD ["publish-worker"]
