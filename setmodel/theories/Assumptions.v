(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetTheory Consistency CheckerConsistency.

(** * Instantiations of the consistency theorems

    Instantiate [ConsistencySpec.v] and [CheckerConsistencySpec.v] at
    arbitrary models of [IZFU], [IZFU_EM] and [IZFU_AC].  Compilation is
    silent; see [setmodel/README.md] for interactive assumption audits. *)

Declare Module Z : SetTheory.IZFU.

(** Without axioms. *)
Module C := Consistency.Consistency Z.
Module K := CheckerConsistency.CheckerConsistency Z.

(** With the axioms of [safe_axioms]. *)
Module CX := Consistency.ConsistencyAxioms Z.
Module KX := CheckerConsistency.CheckerConsistencyAxioms Z.

(** In a model of [IZFU_EM]: the same, and excluded middle [ZE.ZFem]. *)
Declare Module ZE : SetTheory.IZFU_EM.
Module CE := Consistency.ConsistencyEM ZE.
Module KE := CheckerConsistency.CheckerConsistencyEM ZE.

(** In a model of [IZFU_AC]: the same, [ZA.ZFem], [ZA.ZFchoice] and
    [ZA.ZFchoice_spec]. *)
Declare Module ZA : SetTheory.IZFU_AC.
Module CA := Consistency.ConsistencyAC ZA.
Module KA := CheckerConsistency.CheckerConsistencyAC ZA.
