#!/usr/bin/env bash
set -euo pipefail
umask 077
temp="$RUNNER_TEMP"
root="$GITHUB_WORKSPACE"
work="$temp/psr-check"
log="$work/logs"
test "$PWD" -ef "$root"
test "$GITHUB_SERVER_URL" = https://github.com
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
test "$LANE" = bundle || test "$LANE" = independent
test "$(git rev-parse HEAD:proof)" = 833827b478d6601a6df7bc5b0ac58261671018d0
test -z "$(git status --porcelain --ignored --untracked-files=all)"
printf '%s\n' "Audit lane $LANE" "Proof tree $(git rev-parse HEAD:proof)" "Workflow commit $GITHUB_SHA" \
  "$GITHUB_SERVER_URL/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID" "$RUNNER_OS $RUNNER_ARCH $RUNNER_NAME"
sha256sum audit/* .github/workflows/lean.yml | tee "$log/audit.sha256"
python3 -I -B -S -W error -X utf8 verify.py --integrity-only
if test "$LANE" = bundle; then
  python3 -I -B -S -W error -X utf8 checks/verify_tables.py paper/main.tex
fi
mkdir "$work/toolchain" "$work/fresh" "$work/home"
test "$RUNNER_OS" = Linux
archive=lean-4.37.1-linux.tar.zst
size=661235214
release=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1
url="https://github.com/leanprover/lean4/releases/download/v4.37.1/$archive"
printf '%s\n' "Official release $url"
curl --proto '=https' --proto-redir '=https' --max-time 420 --fail --silent --show-error --location \
  --output "$work/$archive" "$url"
test "$(stat -c %s "$work/$archive")" = "$size"
echo "$release  $work/$archive" | sha256sum --strict -c -
tar --zstd -xf "$work/$archive" -C "$work/toolchain" --strip-components=1
lean="$work/toolchain/bin/lean"
test -x "$lean"
sha256sum "$lean"
python3 -I -B -S -W error -X utf8 audit/host.py "$LANE" "$work" "$lean"
sha256sum --strict -c SHA256SUMS
git diff --exit-code --no-ext-diff --quiet HEAD
test -z "$(git status --porcelain --ignored --untracked-files=all)"
