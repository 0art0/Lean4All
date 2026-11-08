(* Distributed under the terms of the MIT license. *)
(** M2 (b): block-level wiring.  For a block whose constructor types are
    rigid sources over hereditarily rigid containers (restriction R3 of
    [SupportedNestedSpec.nested_supported]), every copy of the checked
    expansion takes the block-free branch of
    [nested_copy_capture_assessment]: its pruned capture context does not
    mention the block.

    R3 enters only through [NestedRigidSources.nested_rigid_invariant] and
    [NestedRigidSources.rigid_inv_faithful]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedPositivityExpansion NestedExpansionNumbering
 NestedCapturePruning NestedCaptureNonrecursive NestedCaptureCertificates NestedFaithfulAnnotations
 NestedRigidSources NestedCopyCaptures.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section RigidCaptures.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (owner : kername) (md : mutual_inductive_body).
Let Σ := (base,md.(ind_universes)).

(** The block-free capture plan of a copy. *)
Definition nested_copy_block_free_plan copy :=
 ∑ origin : nested_copy_origin Σ owner md copy, ∑ mask,
   (capture_prune (nco_context _ _ _ _ origin) copy.(nncopy_arguments) (fun _ => false) = Some mask) *
   nested_copy_capture_certificate Σ owner md copy origin mask *
   All (fun d => capture_block_free owner d) (capture_context mask (nco_context _ _ _ _ origin)).

(** The constructor types of the block are rigid sources accepting the
    block itself and hereditarily rigid containers. *)
Definition nested_block_rigid :=
 All (fun source => rigid_source (fun k => (k == owner) || rigid_containers base.(declarations) k)
   source.2.(cstr_type)) (nested_block_constructor_sources md).

(** R3 of [nested_supported] gives [nested_block_rigid]. *)
Lemma nested_block_rigid_of_sources :
 nested_rigid_sources base.(declarations) owner md -> nested_block_rigid.
Proof.
 unfold nested_rigid_sources, nested_block_rigid, nested_block_constructor_sources, mapi.
 cbn zeta. move/andP=> [_ hb]. generalize 0. induction (ind_bodies md) as [|b bs IH]; intros n.
 - constructor.
 - cbn in hb |- *. move/andP: hb=> [hc hbs]. apply All_app_inv; [|exact (IH hbs _)].
   apply All_map. eapply All_impl; [exact (forallb_All _ _ hc)|]. intros cd h.
   move/andP: h=> [h _]. exact h.
Qed.

Lemma nested_rigid_block_origins expanded numbered next :
 fresh_global owner base.(declarations) -> nested_block_rigid ->
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 All2 (fun source c => nested_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md) expanded ->
 nested_constructors_numbering [] next expanded numbered ->
 All (fun entry => nested_inv_origin Σ owner md (rigid_inv Σ) entry.2)
   (nested_numbered_constructors_copies numbered).
Proof.
 intros fresh rigid scopes sources.
 have nodup : NoDup (map fst Σ.1.(declarations)) by eapply NoDup_on_global_decls, (snd wfbase).
 pose proof (nested_rigid_invariant Σ owner nodup) as rinv.
 unfold nested_block_rigid in rigid. revert next numbered rigid scopes.
 induction sources as [|source c sources cs first rest IH]; intros next numbered rigid scopes numbering.
 - inversion numbering; subst. constructor.
 - inversion scopes as [|? ? first_scope rest_scopes]; subst.
   inversion rigid as [|? ? first_rigid rest_rigid]; subst.
   inversion numbering as [|? ? ? ? first_numbered rest_numbered first_ok rest_ok]; subst.
   cbn. apply All_app_inv.
   + eapply (@nested_constructor_copy_origins_inv cf gc Σ owner md gcc wfbase _ rinv);
       [exact first|constructor|reflexivity|exact first_scope|exact first_ok|].
     split; [reflexivity|]. eapply rigid_source_mono; [|exact first_rigid].
     intros k hk. cbn beta in hk. unfold rigid_ok. move: hk.
     destruct (eqb_spec k owner) as [ek|_]; [|cbn; move=> -> //].
     intros _. subst k. cbn. unfold lookup_env. rewrite (proj1 (fresh_global_iff_lookup_global_None _ _) fresh). apply orbT.
   + exact (IH _ _ rest_rigid rest_scopes rest_ok).
Qed.

(** Every copy of a rigid block takes the block-free branch. *)
Theorem nested_capture_checked_block_free :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md -> nested_block_rigid ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => nested_copy_block_free_plan entry.2)
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked rigid.
 destruct (nested_number_checked_block Σ owner md checked) as [expanded [numbered [sources numbering]]].
 exists expanded, numbered. split; [now split|].
 pose proof (nested_checked_constructor_scopes base wfbase owner md fresh universes checked) as scopes.
 pose proof (nested_rigid_block_origins _ _ _ fresh rigid scopes sources numbering) as origins.
 eapply All_impl; [exact origins|]. intros entry [origin inv].
 destruct (capture_prune_total _ _ (fun _ => false) (nco_context_scoped _ _ _ _ origin)
   (nco_arguments_scoped _ _ _ _ origin)) as [mask computed].
 exists origin, mask. split; [split; [exact computed|now eapply nested_copy_capture_correct]|].
 destruct (rigid_inv_faithful _ _ _ _ _ inv) as [hctx hind].
 eapply (capture_prune_block_free_of_annotations Σ.1 owner _ _ _ _ (fun _ => false)).
 - exact (proj1 (fresh_global_iff_lookup_global_None _ _) fresh).
 - exact (nco_context_assumptions _ _ _ _ origin).
 - exact (nco_context_scoped _ _ _ _ origin).
 - exact (nco_arguments_scoped _ _ _ _ origin).
 - exact (nco_capture_free _ _ _ _ origin).
 - exact (nested_supported_annotations_faithful _ _ _ _ _ hctx hind).
 - intros i. exact (capture_protected_none_unflagged _ _ i).
 - exact computed.
Qed.

(** A block-free plan is an assessed plan in the left (block-free) branch. *)
Definition nested_copy_block_free_assessed copy :
 nested_copy_block_free_plan copy -> nested_copy_capture_assessed_plan Σ owner md copy (fun _ => false).
Proof.
 intros [origin [mask [[computed certificate] free]]].
 exists origin, mask. split; [split; [exact computed|exact certificate]|]. left. exact free.
Defined.

(** Supported sources (R3 of [nested_supported]): every copy takes the
    block-free branch. *)
Theorem nested_supported_capture_block_free :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md -> nested_rigid_sources base.(declarations) owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => nested_copy_block_free_plan entry.2)
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked rigid.
 exact (nested_capture_checked_block_free fresh universes checked (nested_block_rigid_of_sources rigid)).
Defined.
End RigidCaptures.
