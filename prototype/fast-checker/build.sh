#!/usr/bin/env bash
set -euo pipefail

if [[ ${FAST_CHECKER_LN_CUMUL:-0} == 1 && ${FAST_CHECKER_LN_INFERENCE:-0} != 1 ]]; then
  echo "FAST_CHECKER_LN_CUMUL requires FAST_CHECKER_LN_INFERENCE=1" >&2
  exit 2
fi

root=$(cd "$(dirname "$0")/../.." && pwd)
output=${1:?Usage: build.sh OUTPUT_DIRECTORY}
mkdir -p "$output"
output=$(cd "$output" && pwd)
work=$(mktemp -d "$output/native.XXXXXX")
trap 'find "$work" -depth -delete' EXIT
build=${FAST_CHECKER_PIPELINE_BUILD:-"$root/pipeline/_build"}
build=$(cd "$build" && pwd)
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
cp "$root/prototype/fast-checker/"{fast_constant,fast_annotation,fast_translation,fast_names}.ml "$work/"
if [[ ${FAST_CHECKER_CARRY_INDEX:-0} == 1 ]]; then
  cp "$root/prototype/fast-checker/checked_index.ml" "$work/"
fi
cd "$work"
python3 "$root/prototype/fast-checker/memoize_traversals.py"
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
if [[ ${FAST_CHECKER_LN_INFERENCE:-0} == 1 ]]; then
  python3 - <<'PY'
import os
from pathlib import Path

# The worker uses helpers from the inference modules. Typed hooks let it
# replace the two inference entry points without an OCaml dependency cycle.
def install_hook(module, name, following, arguments):
    path = Path(module + ".ml")
    source = path.read_text()
    start = source.index(f"let rec {name} ")
    end = source.index(f" val {following} :", start)
    end = source.rindex("[@@@ocaml.text", start, end)
    path.write_text(source[:start] + f"""let native_inference = ref None
let install_native_inference infer = native_inference := Some infer
let {name} {arguments} =
  match !native_inference with
  | Some infer -> infer {arguments}
  | None -> failwith "experimental LN inference was not installed"
""" + source[end:])

    path = Path(module + ".mli")
    source = path.read_text()
    start = source.index(f"val {name} :")
    end = source.index(f"val {following} :", start)
    signature = source[start:end].split(":", 1)[1].strip()
    path.write_text(source + "\nval install_native_inference : (" + signature + ") -> unit\n")

install_hook("TemplateDirectCheckEliminations", "template_direct_infer_terms",
             "template_direct_infer_casts", "ds u sigs backend vs vi guard term ctx")
install_hook("TemplateDirectCheck", "template_direct_infer", "direct_abstract_type",
             "ds u vs vi backend term ctx")

def patch(file, old, new):
    path = Path(file)
    source = path.read_text()
    if source.count(old) != 1:
        raise SystemExit(f"Cannot locate exactly one {old!r} in {file}")
    path.write_text(source.replace(old, new))

install_cumul = ""
if os.environ.get("FAST_CHECKER_LN_CUMUL") == "1":
    path = Path("TemplateDirectCheck.ml")
    source = path.read_text()
    start = source.index("let direct_check declarations0 ")
    end = source.index(" val direct_product :", start)
    end = source.rindex("[@@@ocaml.text", start, end)
    path.write_text(source[:start] + """let native_cumul = ref None
let install_native_cumul cumul = native_cumul := Some cumul
let direct_check ds universes _ context inferred expected =
  direct_bind inferred (fun actual ->
    match !native_cumul with
    | Some cumul -> cumul ds universes context actual expected
    | None -> failwith "experimental LN cumulativity was not installed")
""" + source[end:])
    path = Path("TemplateDirectCheck.mli")
    with path.open("a") as out:
        out.write("""
val install_native_cumul :
  (TemplateConversionTwoContexts.E.global_declarations ->
    template_universe_comparison -> TemplateConversionCumul.E.context ->
    term -> term -> unit option partial) -> unit
""")
    install_cumul = "  TemplateDirectCheck.install_native_cumul Fast_constant.cumul_template;\n"

patch("template_first.ml",
      "let answer = run.Partial.value proof in",
      """let answer = Fast_constant.with_declaration name (fun () ->
          run.Partial.value proof) in""")
# The pipeline build prints tuple patterns with parentheses.
patch("main.ml", "let (o, input, output) = parse_args () in",
      """Fast_constant.strict_inference := true;
  TemplateDirectCheckEliminations.install_native_inference Fast_constant.infer_template;
  TemplateDirectCheck.install_native_inference Fast_constant.infer_completed;
""" + install_cumul + """  let (o, input, output) = parse_args () in
  if not o.template_first then
    declined "experimental LN inference requires --template-first";""")
patch("main.ml", "| Stack_overflow ->",
      "| Fast_constant.Incomplete reason -> declined reason\n  | Stack_overflow ->")
PY
fi
if [[ -f checked_index.ml ]]; then
  python3 - <<'PY'
import re
from pathlib import Path

def patch(file, replacements, suffix=""):
    path = Path(file)
    source = path.read_text()
    for old, new in replacements:
        if source.count(old) != 1:
            raise SystemExit(f"Cannot locate exactly one {old!r} in {file}")
        source = source.replace(old, new)
    path.write_text(source + suffix)

patch("TemplateDeclarationIndex.ml",
      [("let template_shared_lookup ds =", "let reference_lookup ds =")],
      "\nlet template_shared_lookup = Checked_index.lookup reference_lookup\n")
patch("DeclarationIndexExtract.ml",
      [("let indexed_positivity_rank ds kn =", "let reference_rank ds kn =")],
      "\nlet indexed_positivity_rank = Checked_index.rank reference_rank\n")
path = Path("template_first.ml")
source = path.read_text()
for pattern, replacement in [
    (r"Option\.iter\s*\(fun _ ->\s*incr count;",
     "Option.iter (fun next ->\n          Checked_index.extend next.Driver.batch_checked;\n          incr count;"),
    (r'let carry = \(?Sys\.getenv_opt "ROCQ4ALL_CARRIED_INDEX"\)? <> \(?Some "0"\)? in',
     "let carry = false in"),
    (r"match execute checking with",
     "match Checked_index.with_prefix [] (fun () -> execute checking) with"),
]:
    source, count = re.subn(pattern, replacement, source)
    if count != 1:
        raise SystemExit(f"Cannot locate exactly one {pattern!r} in {path}")
path.write_text(source)
PY
fi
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
    Ast.ml|fast_names.ml|fast_annotation.ml|fast_translation.ml|LeanTranslate.ml|template_first.ml|fast_constant.ml|TemplateLNEnvironment.ml|checked_index.ml) rebuild=1 ;;
    TemplateDirectCheck.ml|TemplateDirectCheckEliminations.ml)
      if [[ ${FAST_CHECKER_LN_INFERENCE:-0} == 1 ]]; then
        rebuild=1
      fi ;;
  esac
  if ((rebuild)); then
    if [[ -f ${file%.ml}.mli ]]; then
      ocamlfind ocamlopt -w -a -package "$packages" -c "${file%.ml}.mli"
    fi
    ocamlfind ocamlopt -w -a -package "$packages" -c "$file"
  fi
  objects+=("${file%.ml}.cmx")
done
ocamlfind ocamlopt -package "$packages" -a -o fast_pipeline.cmxa "${objects[@]}"
ocamlfind ocamlopt -package "$packages" -linkpkg fast_pipeline.cmxa main.ml -o "$output/fast_checker"

if [[ ${FAST_CHECKER_TESTS:-0} == 1 ]]; then
  cp "$root/prototype/fast-checker/cache_tests.ml" .
  ocamlfind ocamlopt -package "$packages" -linkpkg fast_pipeline.cmxa cache_tests.ml -o cache_tests
  ./cache_tests
  python3 "$root/prototype/fast-checker/gcd_tests.py" "$output/fast_checker"
  python3 "$root/prototype/fast-checker/eta_tests.py" "$output/fast_checker"
  python3 "$root/pipeline/test_hidden_arity.py" "$output/fast_checker"
  options=()
  if [[ ${FAST_CHECKER_LN_INFERENCE:-0} == 1 ]]; then
    options+=(--template-first-only)
  fi
  python3 "$root/pipeline/test_lean_guard.py" "$output/fast_checker" "${options[@]}"
fi
