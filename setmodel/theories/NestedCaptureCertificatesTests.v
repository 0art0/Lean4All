(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureMinimality
 NestedCaptureNonrecursive NestedCaptureCertificates.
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
