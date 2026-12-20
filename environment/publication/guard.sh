#!/bin/sh
exec timeout --kill-after=5s 20s python3 /publication/publish_toolchain.py _guard
