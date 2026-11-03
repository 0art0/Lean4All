# Environment for compiling against the MetaLean tree (read-only).
export OPAMSWITCH=rocq-dev OPAM_SWITCH_PREFIX=/opt/opam/rocq-dev
export PATH=/opt/opam/rocq-dev/bin:$PATH
ML="${METALEAN_SOURCE:-/home/rocq4lean/MetaLean}"
export OCAMLPATH="$ML/template-rocq:${OCAMLPATH:-}"
ROCQ_PATHS=(-I /home/rocq4lean/lean-arena-pipeline/findlib -R $ML/utils/theories MetaRocq.Utils -R $ML/common/theories MetaRocq.Common
  -R $ML/pcuic/theories MetaRocq.PCUIC -R $ML/template-rocq/theories MetaRocq.Template
  -R $ML/template-pcuic/theories MetaRocq.TemplatePCUIC -R $ML/safechecker/theories MetaRocq.SafeChecker
  -R $ML/export/theories MetaRocq.Export)
