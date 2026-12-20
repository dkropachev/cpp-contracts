ARG BASE_IMAGE
FROM ${BASE_IMAGE}

ARG RUSTUP_URL
ARG RUSTUP_SHA256
ARG RUST_TOOLCHAIN
ARG BAZEL_URL
ARG BAZEL_SHA256
ARG RATTLE_REPOSITORY
ARG RATTLE_REVISION

ENV CARGO_HOME=/opt/rust/cargo RUSTUP_HOME=/opt/rust/rustup
ENV PATH=/opt/rust/cargo/bin:/opt/rattle/rattle/build:/opt/rattle/rattle/build/cargo/release:/usr/local/bin:/usr/bin:/bin
ENV CARGO_BUILD_JOBS=4 JOBS=4

RUN curl --fail --location --retry 3 "$RUSTUP_URL" --output /tmp/rustup-init \
    && echo "$RUSTUP_SHA256  /tmp/rustup-init" | sha256sum --check \
    && chmod +x /tmp/rustup-init \
    && RUSTUP_INIT_SKIP_PATH_CHECK=yes /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain none \
    && rustup toolchain install "$RUST_TOOLCHAIN" --profile minimal --component clippy,rustfmt --target x86_64-unknown-linux-musl \
    && rustup default "$RUST_TOOLCHAIN" \
    && rm /tmp/rustup-init

RUN curl --fail --location --retry 3 "$BAZEL_URL" --output /usr/local/bin/bazel \
    && echo "$BAZEL_SHA256  /usr/local/bin/bazel" | sha256sum --check \
    && chmod +x /usr/local/bin/bazel

RUN git init /opt/rattle \
    && git -C /opt/rattle remote add origin "$RATTLE_REPOSITORY" \
    && git -C /opt/rattle fetch --depth 1 origin "$RATTLE_REVISION" \
    && git -C /opt/rattle checkout --detach FETCH_HEAD \
    && test "$(git -C /opt/rattle rev-parse HEAD)" = "$RATTLE_REVISION"

WORKDIR /opt/rattle/rattle
RUN ./bootstrap.sh
WORKDIR /opt/rattle/antt
RUN cargo build --locked --release -p antt -p antt-core \
    && install target/release/antt target/release/antt-core /usr/local/bin/

COPY toolchain.lock.json /opt/cpp-contracts/toolchain.lock.json
# Bazel creates workspace symlinks while smoke execution uses the host user's UID.
RUN chmod 1777 /opt/rattle/rattle
WORKDIR /workspace
