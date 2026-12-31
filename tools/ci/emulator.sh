#!/usr/bin/env bash
# Boots a headless API 36 emulator, runs a command against it, and stops it:
#
#   tools/ci/emulator.sh <command>...
#
# ANDROID_SERIAL names the emulator to the command. The SDK must hold the
# `emulator` and `platform-tools` packages and the image below, which is
# Google's automated-test image: the full API 37 image doesn't boot within ten
# minutes on a two-core runner. API 36 is the compileSdk and targetSdk that the
# module and the apps build against.
set -euo pipefail

BOOT_DEADLINE_S=600

case $(uname -m) in
  x86_64) abi=x86_64 ;;
  arm64 | aarch64) abi=arm64-v8a ;;
  *) echo "no emulator image for $(uname -m)" >&2; exit 1 ;;
esac
port=${EMULATOR_PORT:-5554}
name=ci-$port
export ANDROID_SERIAL=emulator-$port
adb=$ANDROID_HOME/platform-tools/adb

"$ANDROID_HOME/cmdline-tools/latest/bin/avdmanager" create avd --force --name "$name" \
  --package "system-images;android-36;google_atd;$abi" <<< no

"$ANDROID_HOME/emulator/emulator" -avd "$name" -port "$port" -no-window -no-audio \
  -no-boot-anim -no-snapshot -no-metrics -gpu swiftshader_indirect &
emulator=$!

stop() {
  "$adb" emu kill || kill "$emulator" || true
  wait "$emulator" || true
}
trap stop EXIT

until [ "$("$adb" shell getprop sys.boot_completed 2> /dev/null | tr -d '\r')" = 1 ]; do
  if ! kill -0 "$emulator" 2> /dev/null; then
    echo "the emulator exited before it booted" >&2
    exit 1
  fi
  if [ "$SECONDS" -ge "$BOOT_DEADLINE_S" ]; then
    echo "the emulator did not boot in $BOOT_DEADLINE_S seconds" >&2
    exit 1
  fi
  sleep 2
done
echo "$ANDROID_SERIAL booted in $SECONDS seconds"

"$adb" shell input keyevent 82
for scale in window_animation_scale transition_animation_scale animator_duration_scale; do
  "$adb" shell settings put global "$scale" 0
done

"$@"
