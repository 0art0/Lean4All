# Environment for compiling against the Rocq4All tree (read-only).
export OPAMSWITCH=rocq-dev OPAM_SWITCH_PREFIX=/opt/opam/rocq-dev
export PATH=/opt/opam/rocq-dev/bin:$PATH
ML="${ROCQ4ALL_SOURCE:-/home/rocq4lean/MetaLean}"
ROCQ4ALL_TEMPLATE_DIR="$ML/template"
ROCQ4ALL_TEMPLATE_PCUIC_DIR="$ML/template/translation"
if [[ ! -d "$ROCQ4ALL_TEMPLATE_DIR" ]]; then
  ROCQ4ALL_TEMPLATE_DIR="$ML/template-rocq"
  ROCQ4ALL_TEMPLATE_PCUIC_DIR="$ML/template-pcuic/theories"
fi
export OCAMLPATH="$ROCQ4ALL_TEMPLATE_DIR:${OCAMLPATH:-}"
ROCQ_PATHS=(-I /home/rocq4lean/lean-arena-pipeline/findlib -R $ML/utils/theories MetaRocq.Utils -R $ML/common/theories MetaRocq.Common
  -R $ML/pcuic/theories MetaRocq.PCUIC -R "$ROCQ4ALL_TEMPLATE_DIR/theories" MetaRocq.Template
  -R "$ROCQ4ALL_TEMPLATE_PCUIC_DIR" MetaRocq.TemplatePCUIC
  -R $ML/export/theories MetaRocq.Export)
if [[ -d "$ML/utils/partial" ]]; then
  ROCQ_PATHS+=(-R "$ML/utils/partial" Partial)
fi

checker_path_lines=$(python3 "$(dirname "${BASH_SOURCE[0]}")/../../checker_layout.py" --root "$ML" --lines) || return 1
mapfile -t checker_paths <<< "$checker_path_lines"
ROCQ_PATHS+=("${checker_paths[@]}")
