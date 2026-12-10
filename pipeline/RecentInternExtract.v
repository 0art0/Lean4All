(* Distributed under the terms of the MIT license. *)
From MetaRocq.Pipeline Require Import RecentIntern.
From Stdlib Require Import ZArith Extraction ExtrOcamlZInt.

(** Hashes are native signed words. XOR and arithmetic right shift preserve
    signed-word representability. Masking leaves exactly the low 14 bits.
    All literals fit even in a 31-bit OCaml int. These mappings are local to
    this standalone extraction. *)
Extract Inlined Constant Z.lxor => "(lxor)".
Extract Inlined Constant Z.shiftr => "(asr)".
Extract Inlined Constant Z.land => "(land)".
Extraction Inline probe.
Set Extraction Output Directory "extracted_recent".
Extraction "recent_intern.ml" capacity slot intern.
