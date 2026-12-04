#!/usr/bin/env bash
set -euo pipefail

tools=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$tools/../../.." && pwd)
translation_index=0
integer_memo_keys=0
case ${1:-} in
  --translation-index) translation_index=1; shift ;;
  --integer-memo-keys) translation_index=1; integer_memo_keys=1; shift ;;
esac
if [[ $# != 1 ]]; then
  echo "Usage: build-experiments.sh [--translation-index | --integer-memo-keys] NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
output=$1
pipeline="$root/pipeline/_build"
test -f "$pipeline/pipeline.cmxa"
mkdir "$output"
output=$(cd "$output" && pwd)
build="$output/extraction"
mkdir "$build"
export OCAMLPATH="$root/template${OCAMLPATH:+:$OCAMLPATH}"
ulimit -s unlimited
packages=rocq-runtime.kernel,unix,zarith

# Preserve the module order of the normal archive and copy only its sources.
mapfile -t units < <(ocamlobjinfo "$pipeline/pipeline.cmxa" | sed -n 's/^Name: //p')
sources=()
objects=()
for unit in "${units[@]}" main; do
  if [[ ! -f $pipeline/$unit.ml ]]; then unit=${unit,}; fi
  if [[ -f $pipeline/$unit.mli ]]; then
    cp "$pipeline/$unit.mli" "$build/"
    sources+=("$unit.mli")
  fi
  cp "$pipeline/$unit.ml" "$build/"
  sources+=("$unit.ml")
  if [[ $unit != main ]]; then objects+=("$unit.cmx"); fi
done

patch --directory="$build" --strip=1 --fuzz=0 --batch --forward < "$tools/annotation-shortcut.patch"
python3 "$tools/prepare-transforms.py" "$build/Ast.ml"
if (( translation_index )); then
  patch --directory="$build" --strip=1 --fuzz=0 --batch --forward < "$tools/translation-index.patch"
fi
if (( integer_memo_keys )); then
  patch --directory="$build" --strip=1 --fuzz=0 --batch --forward --ignore-whitespace < "$tools/integer-memo-keys.patch"
fi
python3 "$root/pipeline/prepare_reference_transforms.py" "$build/reference_transforms.ml"
cp "$root/pipeline/exact_sharing_tests.ml" "$tools/transform_edges.ml" "$build/"
(
  cd "$build"
  ocamlfind ocamlopt -w -a -package "$packages" -c "${sources[@]}"
  ocamlfind ocamlopt -a -o pipeline.cmxa "${objects[@]}"
  ocamlfind ocamlopt -w -a -package "$packages" -c reference_transforms.ml
  for test_name in exact_sharing_tests transform_edges; do
    ocamlfind ocamlopt -w -a -package "$packages" -linkpkg pipeline.cmxa \
      reference_transforms.cmx "$test_name.ml" -o "$output/$test_name.exe"
  done
)
FAST_CHECKER_PIPELINE_BUILD="$build" FAST_CHECKER_CARRY_INDEX=1 \
  FAST_CHECKER_LN_INFERENCE=1 FAST_CHECKER_LN_CUMUL=1 \
  "$root/prototype/fast-checker/build.sh" "$output"
