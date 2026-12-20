#!/bin/sh
# A failed hook alone permits later always()/failure() steps in runner 2.338.2.
# Stay in the listener session, stop it before returning, and let its separate
# coordinator kill the entire group. Even a failed marker write cannot continue.
if timeout --foreground --kill-after=5s 20s python3 /publication/publish_toolchain.py _guard; then
    exit 0
fi
(: > /tmp/publication-guard-rejected) || true
kill -STOP 0
kill -KILL 0
exit 1
