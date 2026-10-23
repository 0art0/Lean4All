(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetTheory Consistency CheckerConsistency.

(** * The assumptions of the consistency theorems

    Prints the axioms the theorems of [ConsistencySpec.v] and
    [CheckerConsistencySpec.v] depend on, instantiated at an arbitrary model
    of [IZFU] (resp. [IZFU_EM], [IZFU_AC]).  The expected output: the
    parameters and axioms of the module type of the model ([Z.*], resp.
    [ZE.*], which adds [ZE.ZFem], and [ZA.*], which adds [ZA.ZFem],
    [ZA.ZFchoice] and [ZA.ZFchoice_spec]) and the axioms of Rocq's primitive types ([PrimInt63],
    [PrimFloat], [PrimString] and their specifications), which the PCUIC
    syntax mentions; nothing else.  See [setmodel/README.md]. *)

Declare Module Z : SetTheory.IZFU.
Module C := Consistency.Consistency Z.
Module K := CheckerConsistency.CheckerConsistency Z.

Print Assumptions C.sprop_consistency.
Print Assumptions C.prop_consistency.
Print Assumptions C.empty_inductive.
Print Assumptions K.wf_env_no_forall_P_P.
Print Assumptions K.wf_env_no_empty_constant.

(** In a model of [IZFU_EM]: the same, and excluded middle [ZE.ZFem]. *)
Declare Module ZE : SetTheory.IZFU_EM.
Module CE := Consistency.ConsistencyEM ZE.
Module KE := CheckerConsistency.CheckerConsistencyEM ZE.

Print Assumptions CE.sprop_consistency.
Print Assumptions CE.prop_consistency.
Print Assumptions CE.empty_inductive.
Print Assumptions KE.wf_env_no_forall_P_P.
Print Assumptions KE.wf_env_no_empty_constant.

(** In a model of [IZFU_AC]: the same, excluded middle [ZA.ZFem] and the
    choice operator [ZA.ZFchoice] with its specification
    [ZA.ZFchoice_spec]. *)
Declare Module ZA : SetTheory.IZFU_AC.
Module CA := Consistency.ConsistencyAC ZA.
Module KA := CheckerConsistency.CheckerConsistencyAC ZA.

Print Assumptions CA.sprop_consistency.
Print Assumptions CA.prop_consistency.
Print Assumptions CA.empty_inductive.
Print Assumptions KA.wf_env_no_forall_P_P.
Print Assumptions KA.wf_env_no_empty_constant.
