# Opt-in extracted check of `cs_accept` (run 154)

`make check-cs-extracted` (from `setmodel/`) runs the wrapper gate
`mvp_env_okb_nb` (oracle `orc169` since run 169, `orc161` since run 161, `orc158` since run 158, `orc421` before, flags `prop_checker_flags`) as extracted
OCaml on the same quoted environment `cs_Σ` (environment ending in
`convSpec0`, `tests-long/ConvSpecDefs.v`) as the kernel-checked long test
`tests-long/ConvSpec.v` (`cs_accept : mvp_env_okb_nb [] cs_Σ = true`).  It must
print `mvp_env_okb_nb [] cs_Sigma = true` and exit 0.

It is NOT part of the default build, NOT in `_RocqProject.in`, and NOT a proof:
it is a fast sanity check (minutes instead of hours) to use before launching
`make -j7 long-test-cs`.

Steps (`run.sh BUILD_DIR`, all products in `BUILD_DIR`, default
`${TMPDIR:-/tmp}/check-cs-extracted`; set `CSX_BUILD=...` with make):

1. `CsList.v`: instantiates `ModelNestedBornFold` at abstract `Z : IZFU`,
   `C : ChoiceOp Z` (the gate does not use them; there is no concrete `IZFU`)
   and prints, in postorder, every functor constant reachable from
   `F.mvp_env_okb_nb` (about 165; it fails on an opaque one).
2. `gen.py` writes `CsExt.v`: for each such constant a closed copy `X_<label>`
   (its body after one head delta step, lets kept, functor constants replaced by
   their earlier copies), then `cs_run tt := X_mvp_env_okb_nb prop_checker_flags
   orc169 [] cs_Σ`, `Print Assumptions cs_run` (must not mention `Z`, `C`, `F`)
   and `Separate Extraction cs_run` (bytestrings mapped to
   `pipeline/byte_string.ml`, as in the upb recorder).
3. `ocamlopt` of the ~510 extracted files with `main.ml` (about 20 min, 18 GB
   RAM; `PCUICNativeTypingData.ml` alone is ~100 MB), then `cs.exe`.

Trusted (beyond the kernel-checked definitions of the gate and of `cs_Σ`):

* the copying step: `X_<label>` is built by Ltac2 head delta reduction and
  constant renaming, Rocq type-checks every copy, but the equality
  `X_mvp_env_okb_nb = F.mvp_env_okb_nb` is not checked (doing so by
  `reflexivity` takes more than 10 min); a wrong copy would have to be a
  well-typed bool function that differs from the gate;
* Rocq extraction (including `ExtrOcamlBasic`, the primitive int/float/string
  realisations and the `Byte_string` mapping of `bytestring.String.t`,
  `append`, `eqb`, `compare`);
* the OCaml compiler and runtime, `main.ml`, `run.sh`.

The environment is not re-quoted or parsed: `cs_Σ` is the Rocq term of
`ConvSpecDefs.vo`, extracted as an OCaml value, so there is no loader to trust
beyond extraction itself.

Run 154 measurement (`make check-cs-extracted`, 1536 s total, 14.6 GB peak):
CsList + CsExt (copy and extraction) 64 s, ocamlopt 1393 s, `cs.exe` printed
`mvp_env_okb_nb [] cs_Sigma = true` in 77.3 s.  (A first version whose copies
were zeta-reduced, so lets were duplicated, took 236 s.)
