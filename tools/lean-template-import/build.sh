#!/usr/bin/env bash
# Build against an existing extraction, without rebuilding the proof library.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
pipeline=${METALEAN_PIPELINE:-/home/rocq4lean/lean-arena-pipeline}
extracted=${ROCQ4ALL_EXTRACTION:-$pipeline/extraction/out}
target=${ROCQ4ALL_DIRECT_BUILD:-$pipeline/direct-template-build}
mkdir -p "$target/checker" "$target/importer"
rm -f "$target/checker/"*.ml "$target/checker/"*.mli "$target/importer/"*.ml
cp "$extracted/"*.{ml,mli} "$target/checker/"
cp "$here/"*.ml "$target/importer/"
if [[ -n "${ROCQ4ALL_BOUNDED:-}" ]]; then
  # The fueled checker, with the pipeline's conversion hook.
  cp "$here/optional/bounded.ml" "$target/importer/"
  cp "$pipeline/plugin/checker/conversion_hook.ml" "$target/checker/"
else
  # Undo the extraction's hook rewrite, which only the fueled checker reaches.
  cp "$here/optional/no_bounded.ml" "$target/importer/bounded.ml"
  sed -i 's/Conversion_hook\.isconv_term_view /isconv_term_view /' "$target/checker/TemplateAnnotationSearch.ml"
fi
if [[ -f "$extracted/SOURCE_REVISION" ]]; then
  cp "$extracted/SOURCE_REVISION" "$target/EXTRACTION_REVISION"
fi
cat > "$target/dune-project" <<'EOF'
(lang dune 3.0)
(name rocq4all_direct_template)
EOF
cat > "$target/checker/dune" <<'EOF'
(library (name metalean_checker) (flags (:standard -w -a))
 (libraries rocq-runtime.kernel unix))
EOF
cat > "$target/importer/dune" <<'EOF'
(executable (name main) (flags (:standard -w +a-4-40-42-44-45-48-70 -warn-error +a))
 (libraries metalean_checker yojson unix))
EOF
opam exec --switch="${ROCQ4ALL_SWITCH:-rocq-dev}" -- dune build --root "$target" --profile release importer/main.exe
printf 'Executable: %s/_build/default/importer/main.exe\n' "$target"
