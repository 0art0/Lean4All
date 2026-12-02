#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
output=${1:?Usage: build.sh OUTPUT_DIRECTORY}
mkdir -p "$output"
output=$(cd "$output" && pwd)
work=$(mktemp -d "$output/native.XXXXXX")
trap 'find "$work" -depth -delete' EXIT
build="$root/pipeline/_build"
export OCAMLPATH="$root/template${OCAMLPATH:+:$OCAMLPATH}"
declare -A members
while read -r unit; do
  members["$unit"]=1
done < <(ocamlobjinfo "$build/pipeline.cmxa" | sed -n 's/^Name: //p')
for source in "$build/"*.ml; do
  stem=${source##*/}
  stem=${stem%.ml}
  if [[ $stem == main || -n ${members[${stem^}]:-} ]]; then
    for extension in ml mli cmx cmi o; do
      path="$build/$stem.$extension"
      if [[ -f $path ]]; then cp "$path" "$work/"; fi
    done
  fi
done
cp "$root/prototype/fast-checker/fast_constant.ml" "$work/"
cd "$work"
python3 - <<'PY'
from pathlib import Path
import re
path = Path("TemplateLNEnvironment.ml")
source = path.read_text()
source, count = re.subn(
    r'\bTemplateLNConstantCheck\.TemplateLNConstantCheck\.check_encoded_view\b',
    'Fast_constant.check', source)
if count != 1:
    raise SystemExit("Cannot find the extracted encoded worker")
path.write_text(source)
PY
ulimit -s unlimited
packages=rocq-runtime.kernel,unix,zarith
mapfile -t files < <(ocamlfind ocamldep -package "$packages" -sort ./*.ml | tr ' ' '\n' | sed '/^$/d')
rebuild=0
objects=()
for file in "${files[@]}"; do
  case "${file#./}" in
    main.ml) continue ;;
  esac
  case "${file#./}" in
    fast_constant.ml|TemplateLNEnvironment.ml) rebuild=1 ;;
  esac
  if ((rebuild)); then
    ocamlfind ocamlopt -w -a -package "$packages" -c "$file"
  fi
  objects+=("${file%.ml}.cmx")
done
ocamlfind ocamlopt -package "$packages" -a -o fast_pipeline.cmxa "${objects[@]}"
ocamlfind ocamlopt -package "$packages" -linkpkg fast_pipeline.cmxa main.ml -o "$output/fast_checker"
