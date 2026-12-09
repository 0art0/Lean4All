# Run 185 native typing-top driver: rebuild

Pure extraction of the current theories (no OCaml overlays, no mirror flags). Full sources are in this
directory as .txt.

## One command

    export S=/some/scratch/root     # default: /tmp/claude-1004/s/154336136332/scratchpad/r185
    mkdir -p $S && cp /home/rocq4lean/wt-setmodel-m6/setmodel/design/r185/build.sh.txt $S/build.sh
    S=$S bash $S/build.sh            # -> $S/ty.exe

Prerequisites: setmodel is built (`make -j8`), and tests-long/TypingAcceptanceDefs.vo,
TypingAcceptanceDefs3.vo, ConvSpecDefs.vo and TypingTopDefs.vo exist. The opam switch is rocq-dev
(c.sh and mk.sh set `eval $(opam env --switch=rocq-dev --set-switch)` and OCAMLPATH=../template).

## What build.sh does

1. It copies c.sh, mk.sh, TyList.v, gen.py, main.ml and exthead.v from here into $S and $S/ty.
2. `c.sh TyList.v > list.out` runs the Ltac2 DFS (module L1). It lists every functor constant reachable
   from the D.ty_run_* roots as DEF/OPQ lines and fails on any OPQ. It takes about 12 s and 3 GB, and
   produces 157 DEF lines today. Do NOT add the old `ty_run_valid` root: with it the DFS hangs.
3. `gen.py list.out exthead.v TyExt.v ext.new` writes closed copies `X_<label>` (one delta step,
   functor constants replaced by their copies), then Separate Extraction of the roots.
   - gen.py also replaces the functor record `BornBz.mvp_memo` (ModelNestedBornDenMv.v), and its
     constructor and matches, by a top-level clone `XR_mvp_memo`. Without this, extraction fails with
     "The informative inductive type prod has a Prop instance" (template `prod` instantiated inside the
     functor). The X_ copies are typed by the translated type (`L2.trans_ty`).
   - This step takes about 65 s and 6 GB. assumptions.out must not mention TyList.Z/C/F; today it lists
     only primitive int/float/string axioms and ProofIrrelevance (extraction-assumptions.out.txt).
   - Only extracted files whose content changed are copied into $S/ty/ext, so rebuilds are incremental.
4. `mk.sh 16` runs ocamldep, then a parallel ocamlopt via a generated Makefile.p (`make -j16`), then
   the link. It copies byte_string.ml/main.ml only if their content changed: touching byte_string.ml
   recompiles everything.
   - Cold: 25:46 wall, 14.3 GB peak RSS. PCUICNativeTypingData.ml (93 MB) alone takes about 25 min.
   - Incremental (TyList/main change): 0:40 to 1:30.

If an interrupted build leaves fresh mtimes everywhere, reset them and touch only the sources that
changed (`touch -d '...12:00' ext/*.ml ext/*.mli; touch -d '...12:30' ext/*.cm* ext/*.o`).

## Running

    $S/ty.exe [r=true|r=false] [o=base|o=pt181] [g] MODE...

- Modes:
  - `top`: scope line, gate vector + fails, cert vector + fails + nkeys + keyfails. This is the run 184
    line format.
  - `b`: the real gate/cert booleans (mvp_kkbx_born_okb / born_arm_certb_s), as a cross-check.
  - `keys`: one line per key, container/#args.
  - `kargs`: per-key cap sub-checks of cert 23. The bits are [params assumptions; capb_mt None;
    capb_mt (Some L); cap_tel_wb; born_dgo armb; born_kargs_arb].
- `o=base` (the default): the oracle is PT181 plus NEW421 (what the old driver used: CERTF=rec181b @
  old421). `o=pt181`: orct181 alone. Today both give the same lines.
- `g` is DIAGNOSTIC ONLY: the r=true copy table becomes born_ft2r extended by the untrusted generator
  port mvp_ft2_rd (BTU=4 RDU=6 ZW=1), as the old RDG hook did. mvp_ft2_rd is not wired into any gate
  arm of the theories.

Gate index layout (34): 0-3 np checks, 4 `true`, 5-24 the 20 stepchk conjuncts, 25-33 the 9 xokb
conjuncts.

Cert index layout (31):
- 0-1: pre_env_upa / zeta present
- 2: pre==md
- 3-7: np_okbw, closedu, no_projs, mono, variance
- 8: tau_nopib
- 9: mvp_fields_okb_g
- 10: noocc gs
- 11: bodies
- 12: innerd1
- 13: closedb X
- 14-18: nocase, nonnil, mono md', variance md', closedu md1
- 19: born_kfactsb
- 20: oldkey
- 21: born_keys_okb (the AND of the per-key list, i.e. nonempty keyfails)
- 22: tclosed
- 23: born_kargsb_ar_s
- 24-30: the wfbt tail

Print Assumptions baseline: PA10.v.txt / PA10.out.txt, regenerated at e7738dad1. Run it with
`c.sh PA10.v` after copying it to $S/ty/PA10.v.

Run 213: 41 externally named small theory files were absorbed into hosts (wrapper scheme of run 212;
old -> new map in design/r213/file-map.txt). Only the Require/Import lines of the archived driver sources
were edited to the new scheme (`Require Import H` + `Import MetaRocq.SetModel.Nested.H.X.`):
r185/TyList.v.txt, r185/exthead.v.txt, r185/head.v.txt, r205/TyList.v.txt, r205/C205.v.txt (and the HEAD
template in tests-extracted/gen.py). At the next re-extraction, absorbed X becomes submodule `H.X` inside
`H.ml`; delete the stale `ext/X.ml{,i}`.
