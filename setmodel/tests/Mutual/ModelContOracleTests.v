(* Distributed under the terms of the MIT license. *)
(** Run 263, T1: registration with the environment oracle.  A family
    container may now register when its fields, its non-family parameter
    types and the domains of its family type are small by the environment
    check [fsmall2b] (earlier inductives through [bf_of], monomorphic
    constants through [cst_find], levels under [clos_cs φ s0]).  This is
    sound under a guard [G] (the global constraints [mono_sat]) and the
    oracle facts [orc_ok G] of every proper tail ([cs_envx], [tails_ok]),
    which [nested_shape_autoc] obtains from the [env_model] of the tails.
    Tests on the REAL quoted declarations of the elaborated [typing]
    environment, each in the environment of its own tail, with the real
    global constraints. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShapeC.
Local Open Scope bs_scope.

Module ModelContOracleTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShapeC.ModelNestedShapeC Z C.
Set Default Goal Selector "!".

(** The global constraints of the environment. *)
Definition ophi : UnivConstraintSet.t := snd typing_environment.(universes).

Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

(** Registration of the declaration [n] in its own tail, with the oracle
    ([Some ophi]) or without it ([None], the registration of run 262). *)
Definition oreg (xo : option UnivConstraintSet.t) (n : ident) : option ((ident × nat) × nat) :=
  match from_name n el_rest_b with
  | (kn, InductiveDecl md) :: rest =>
     option_map (fun c => (c.(ce_kn).2, c.(ce_p1), c.(ce_nq))) (reg_ofx xo rest (cs_of rest) kn md)
  | _ => None end.

(** ** Containers that now register *)

Lemma ale_oreg : oreg (Some ophi) "All_local_env" = Some ("All_local_env", 0, 0).
Proof. vm_compute. reflexivity. Qed.

Lemma alec_oreg : oreg (Some ophi) "All_local_env_c" = Some ("All_local_env_c", 0, 0).
Proof. vm_compute. reflexivity. Qed.

Lemma ci_oreg : oreg (Some ophi) "ctx_inst" = Some ("ctx_inst", 0, 1).
Proof. vm_compute. reflexivity. Qed.

Lemma cci_oreg : oreg (Some ophi) "conv_ctx_inst" = Some ("conv_ctx_inst", 0, 1).
Proof. vm_compute. reflexivity. Qed.

Lemma adt_oreg : oreg (Some ophi) "All_def_type_c" = Some ("All_def_type_c", 0, 1).
Proof. vm_compute. reflexivity. Qed.

Lemma adb_oreg : oreg (Some ophi) "All_def_body_c" = Some ("All_def_body_c", 0, 2).
Proof. vm_compute. reflexivity. Qed.

(** [All2i] registers at its third parameter: its [nat] parameter is now
    accepted as a small TYPE ([qsortsgb]), not only as a sort. *)
Lemma a2i_oreg : oreg (Some ophi) "All2i" = Some ("All2i", 2, 1).
Proof. vm_compute. reflexivity. Qed.

(** ** Without the oracle they still do not register *)

Lemma noorc_oreg :
  map (oreg None) ["All_local_env"; "ctx_inst"; "All2i"] = [None; None; None].
Proof. vm_compute. reflexivity. Qed.

End ModelContOracleTests.
