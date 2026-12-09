(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCapturePruningTests NestedMutualSyntaxTests.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslationRenaming MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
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

(* ---- run 211: merged from NestedCaptureBindersTests.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCapturePruningTests NestedCaptureMinimality
 NestedMutualDeclarations NestedGenericCopyCaptures.
Import MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive MetaRocq.SetModel.Nested.NestedGenericCopyCaptures.NestedCaptureBinders.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedCaptureMinimalityTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedCaptureIndependenceTests.
Set Default Goal Selector "!".
Definition ncb_target := (MPfile [], "capture_target").
Example ncb_binders : nested_capture_binders [false;true] nci_context =
 [nested_context_binder cp_type].
Proof. reflexivity. Qed.
Example ncb_context :
 nested_binders_context (nested_capture_binders [false;true] nci_context) = [cp_type].
Proof. reflexivity. Qed.
Example ncb_valid : nested_binders_valid ncm_owner ncb_target []
 (nested_capture_binders [false;true] nci_context).
Proof.
 destruct (nested_capture_binders_checked ncm_owner ncb_target nci_context nci_arguments
  (fun _ => false) [false;true] nci_capture nci_assumptions nci_nonrecursive) as [_ valid].
 - repeat constructor.
 - exact valid.
Qed.
Example ncb_names_sorts_types :
 map (fun b => (b.(nb_name),b.(nb_sort),b.(nb_type)))
  (nested_capture_binders [false;true] nci_context) =
 [(cp_name,Sort.super Sort.type0,tSort Sort.type0)].
Proof. reflexivity. Qed.

(* ---- run 211: merged from NestedCaptureCertificatesTests.v ---- *)
(** Openings where [rc_notin] and block-free lexical captures are compared.
    The first satisfies [rc_notin] but its captures cannot be block free: the
    left branch of [nested_copy_capture_assessment] does not follow from
    [rc_notin] alone (R2, annotations). The second is now rejected by
    [rc_notin].

    1. Annotation junk. The only root is an application whose codomain cache
       mentions the recursive local [x], while its skeleton does not.
       [noccur_plain] ignores [tApp] caches, so [rc_notin] holds, but every
       valid raw mask keeps [x]. Such a cache is typable using conversion:
       [(fun _ : Tree => Type) x] is convertible to [Type]. The shape fits
       inside a [nested_supported] block: the MVP container [W A := w :
       Container A -> W A] is legal, and the certificate opens [Container]
       and then [Box] in children, which the MVP syntax does not constrain.

    2. Dependency taint (regression). The context is [B : Tree -> Type] (an
       open nonuniform parameter), [x : Tree], [y : B x], [f : B x -> Type],
       and the root is [f y]. Before [f0829b59e], [y] and [f] were not
       flagged (their types name no undeclared inductive), so [rc_notin]
       held although capturing them forces [B] and [x], which are not block
       free. With the dependency-closed flags ([nested_rec_flag]) [y] and [f]
       are flagged through [x] and [B], every local is flagged, and
       [nested_capture_free] now rejects the occurrence. The unflagged mask
       is trivially closed under dependencies (R1). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnFreeVars.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureMinimality NestedCaptureCertificates.
Import MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive.
Set Default Goal Selector "!".

Definition ncc_owner : kername := (MPfile [], "Tree").
Definition ncc_tree := tInd (mkInd ncc_owner 0) [] [].
Definition ncc_box := mkInd (MPfile [], "Box") 0.
Definition ncc_name := mkBindAnn nAnon Relevant.
Definition ncc_env : global_env :=
 {| universes := ContextSet.empty; declarations := [];
    retroknowledge := Retroknowledge.empty |}.

(** ** 1. Annotation junk *)
Definition ncc_junk_context := [vass ncc_name Sort.type0 ncc_tree].
(** [(fun _ : nat => Type) 0] with codomain cache [(fun _ : Tree => Type) x]. *)
Definition ncc_junk_root :=
 tApp ncc_name Sort.type0 Sort.type0 (tSort Sort.type0)
   (tApp ncc_name Sort.type0 Sort.type0 (lift0 1 ncc_tree) (tSort Sort.type0)
     (tLambda ncc_name Sort.type0 Sort.type0 (lift0 1 ncc_tree) (tSort Sort.type0) (tSort Sort.type0))
     (tRel 1))
   (tLambda ncc_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tSort Sort.type0))
   (tSort Sort.type0).
Definition ncc_junk_occurrence := tInd ncc_box [] [ncc_junk_root].

Example ncc_junk_rc_notin : nested_capture_free ncc_env ncc_junk_context ncc_junk_occurrence.
Proof. reflexivity. Qed.
Example ncc_junk_capture :
 capture_prune ncc_junk_context [ncc_junk_root] (fun _ => false) = Some [true].
Proof. reflexivity. Qed.
Example ncc_junk_obstruction other :
 capture_check ncc_junk_context [ncc_junk_root] (fun _ => false) other ->
 capture_only (capture_block_free ncc_owner) other ncc_junk_context = false.
Proof. eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity. Qed.
(** The skeleton of the root reads no flagged local, its annotations do:
    exactly R2 ([capture_annotation_faithful]) fails. *)
Example ncc_junk_flagged : nested_rec_flags ncc_env ncc_junk_context = [true].
Proof. reflexivity. Qed.
Example ncc_junk_not_faithful :
 ~ capture_annotation_faithful (capture_selected (capture_unflagged_mask ncc_env ncc_junk_context))
   ncc_junk_root.
Proof. intros faithful. specialize (faithful eq_refl). discriminate. Qed.

(** ** 2. Dependency taint *)
(** Newest first: [f : B x -> Type], [y : B x], [x : Tree], [B : Tree -> Type]. *)
Definition ncc_family := tProd ncc_name Sort.type0 Sort.type0 ncc_tree (tSort Sort.type0).
(** [B x] in a context where [B] is [tRel (1+k)] and [x] is [tRel k]. *)
Definition ncc_Bx k :=
 tApp ncc_name Sort.type0 Sort.type0 ncc_tree (tSort Sort.type0) (tRel (S k)) (tRel k).
Definition ncc_taint_context :=
 [vass ncc_name Sort.type0 (tProd ncc_name Sort.type0 Sort.type0 (ncc_Bx 1) (tSort Sort.type0));
  vass ncc_name Sort.type0 (ncc_Bx 0);
  vass ncc_name Sort.type0 ncc_tree;
  vass ncc_name Sort.type0 ncc_family].
(** [f y], with the typed cache [B x] (here [B = tRel 3], [x = tRel 2]). *)
Definition ncc_taint_root :=
 tApp ncc_name Sort.type0 Sort.type0 (ncc_Bx 2) (tSort Sort.type0) (tRel 0) (tRel 1).
Definition ncc_taint_occurrence := tInd ncc_box [] [ncc_taint_root].

Example ncc_taint_rc_notin_rejected :
 nested_capture_free ncc_env ncc_taint_context ncc_taint_occurrence = false.
Proof. reflexivity. Qed.
Example ncc_taint_all_flagged :
 nested_rec_flags ncc_env ncc_taint_context = [true; true; true; true].
Proof. reflexivity. Qed.
Example ncc_taint_flag_closed :
 capture_dependencies (capture_unflagged_mask ncc_env ncc_taint_context) ncc_taint_context = true.
Proof. reflexivity. Qed.
Example ncc_taint_capture :
 capture_prune ncc_taint_context [ncc_taint_root] (fun _ => false) = Some [true; true; true; true].
Proof. reflexivity. Qed.
Example ncc_taint_obstruction other :
 capture_check ncc_taint_context [ncc_taint_root] (fun _ => false) other ->
 capture_only (capture_block_free ncc_owner) other ncc_taint_context = false.
Proof. eapply (capture_prune_only_obstruction _ _ _ [true; true; true; true]); reflexivity. Qed.
(** Even the skeleton roots [f] and [y] alone force the non-block-free locals. *)
Example ncc_taint_skeleton_obstruction other :
 capture_check ncc_taint_context [tRel 0; tRel 1] (fun _ => false) other ->
 capture_only (capture_block_free ncc_owner) other ncc_taint_context = false.
Proof. eapply (capture_prune_only_obstruction _ _ _ [true; true; true; true]); reflexivity. Qed.

(* ---- run 211: merged from NestedPositivityMaterializationTests.v ---- *)
(** Partial uniform prefixes retain the remaining parameters as copy indices.
    The empty container isolates argument layout from constructor translation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedCapturePruningTests
 NestedPositivitySelection.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedCopyCapturesTests.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition npm_params := [nmd_parameter;nmd_parameter].
Definition npm_block := nested_declaration_block nm_target Monomorphic_ctx npm_params [ncc_empty_view] [].
Definition npm_body := nested_declaration_body nm_target [] 1 npm_params 0 ncc_empty_view.
Definition npm_base := mk_global_env ContextSet.empty
 [(nm_target,InductiveDecl npm_block)] Retroknowledge.empty.
Definition npm_environment := (npm_base,Monomorphic_ctx).
Definition npm_arguments := [nm_tree;tSort Sort.type0].
Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition npm_request : nested_opening_request npm_environment nm_source nmd_rose.
Proof.
 refine {| nor_context := []; nor_ind := mkInd nm_target 0; nor_instance := [];
   nor_arguments := npm_arguments; nor_block := npm_block; nor_body := npm_body;
   nor_uniform := 1 |}.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - cbn. lia.
 - reflexivity.
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - intros. constructor.
Defined.
Definition npm_view := nested_materialize_field npm_environment nm_source nmd_rose
 (fun _ => ([],0)) (nsf_nested npm_environment nm_source nmd_rose npm_request).
Example npm_source_preserved : nested_field_source nm_source [] npm_view =
 tInd (mkInd nm_target 0) [] npm_arguments.
Proof. reflexivity. Qed.
Example npm_nonuniform_parameter_retained :
 nested_field_target nm_source [] 1 npm_view = tInd (mkInd nm_source 1) [] [tSort Sort.type0].
Proof. reflexivity. Qed.
Example npm_only_uniform_prefix_removed : npm_view =
 nfv_container (mkInd nm_target 0) [] [nm_tree] [] [tSort Sort.type0] 0.
Proof. reflexivity. Qed.
End Prefix.
