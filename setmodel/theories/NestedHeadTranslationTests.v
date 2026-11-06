(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedHeadTranslation NestedHeadTranslationRenaming
 NestedHeadCaptureSupport NestedCapturePruning NestedCapturePruningTests NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect ssrbool.
Definition nht_marker := mkInd nm_source 0.
Definition nht_destination := mkInd nm_target 1.
Definition nht_binding : nested_head_bindings :=
 [((nht_marker,[]),{| nht_inductive := nht_destination; nht_instance := []; nht_prefix := [tRel 1] |})].
Definition nht_translate := nested_translate_heads (nested_lift_head_translation (nested_head_lookup nht_binding)) 0.
Definition nht_field := tProd nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tInd nht_marker [] [tRel 0]).
Example nht_under_binder : nht_translate nht_field =
 tProd nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tInd nht_destination [] [tRel 2;tRel 0]).
Proof. reflexivity. Qed.
Example nht_source_only_loses_capture :
 capture_prune cp_context [nht_field] (fun _ => false) = Some [false;false;false].
Proof. reflexivity. Qed.
Example nht_target_roots_retain_capture :
 capture_prune cp_context (nht_field::nested_head_capture_roots nht_binding) (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example nht_compressed_field : nested_captured_head_translation [false;true;false] nht_binding nht_field =
 tProd nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tInd nht_destination [] [tRel 1;tRel 0]).
Proof. reflexivity. Qed.
Example nht_restores_translated_field :
 rename (capture_up [false;true;false]) (nested_captured_head_translation [false;true;false] nht_binding nht_field) =
 nht_translate nht_field.
Proof.
 exact (nested_head_capture_correct _ _ _ _ _ nht_target_roots_retain_capture).2.
Qed.
Example nht_lambda_annotation :
 nht_translate (tLambda nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tInd nht_marker [] []) (tRel 0)) =
 tLambda nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tInd nht_destination [] [tRel 2]) (tRel 0).
Proof. reflexivity. Qed.
Example nht_application_annotation :
 nht_translate (tApp nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tInd nht_marker [] []) (tRel 0) (tRel 0)) =
 tApp nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tInd nht_destination [] [tRel 2]) (tRel 0) (tRel 0).
Proof. reflexivity. Qed.
Example nht_matching_instance_required :
 nht_translate (tInd nht_marker (Instance.of_level_instance [Level.lzero]) []) = tInd nht_marker (Instance.of_level_instance [Level.lzero]) [].
Proof. reflexivity. Qed.
Example nht_nearest_binding_wins :
 nested_head_lookup
   (((nht_marker,[]),{| nht_inductive := mkInd nm_target 2; nht_instance := []; nht_prefix := [] |})::nht_binding)
   nht_marker [] = Some {| nht_inductive := mkInd nm_target 2; nht_instance := []; nht_prefix := [] |}.
Proof. reflexivity. Qed.

(** Fixpoint bodies bind the whole mutual family; their types do not. *)
Definition nht_fixdef : def sort term :=
 {| dname := nm_name; dtype := tInd nht_marker [] [];
    dbody := tInd nht_marker [] [tRel 0]; rarg := 0; dsort := Sort.type0 |}.
Example nht_mutual_fix_binders :
 nht_translate (tFix [nht_fixdef;nht_fixdef] 0) =
 tFix (repeat {| dname := nm_name; dtype := tInd nht_destination [] [tRel 1];
   dbody := tInd nht_destination [] [tRel 3;tRel 0]; rarg := 0; dsort := Sort.type0 |} 2) 0.
Proof. reflexivity. Qed.

Definition nht_case := tCase (mk_case_info nm_list 0 Relevant)
 {| puinst := []; psort := Sort.type0; pparams := []; pindices := [];
    pcontext := [cp_type]; preturn := tInd nht_marker [] [] |}
 (tRel 0) [{| bcontext := [cp_type;cp_type]; bbody := tInd nht_marker [] [] |}].
Example nht_case_binder_depths :
 match nht_translate nht_case with
 | tCase _ p _ [b] => (p.(preturn),b.(bbody))
 | _ => (tRel 0,tRel 0)
 end = (tInd nht_destination [] [tRel 2],tInd nht_destination [] [tRel 3]).
Proof. reflexivity. Qed.
