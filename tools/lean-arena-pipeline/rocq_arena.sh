#!/bin/bash
# Run rocq with the pipeline's plugins and libraries on the load path:
# the patched extraction plugin, the MetaLean arena plugin, and the locally
# built rocq-lean-import.
P=/home/rocq4lean/lean-arena-pipeline
export OPAMSWITCH=rocq-dev OPAM_SWITCH_PREFIX=/opt/opam/rocq-dev PATH=/opt/opam/rocq-dev/bin:$PATH
exec rocq "$1" -I "$P/plugin/_build/install/default/lib" -R "$P/plugin/theories" MetaLeanArena \
  -I "$P/rocq-lean-import/src" -Q "$P/rocq-lean-import/src" LeanImport "${@:2}"
