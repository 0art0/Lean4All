(* Distributed under the terms of the MIT license. *)
(** Recursive-field independence supplies nonrecursive capture masks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
 PCUICOnFreeVars PCUICClosed.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SupportedSpec NestedCapturePruning
 NestedCaptureMinimality.
Import MetaRocq.SetModel.Nested.Pipeline.NestedCaptureMinimality.NestedCaptureSupport MetaRocq.SetModel.Nested.Pipeline.NestedCaptureMinimality.NestedCaptureNonrecursive.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition capture_avoids (positions : list nat) i :=
 forallb (fun j => negb (Nat.eqb i j)) positions.
Lemma capture_outside_one k i : capture_outside k 1 i = negb (Nat.eqb i k).
Proof.
 unfold capture_outside. destruct (Nat.eqb_spec i k); destruct (Nat.ltb_spec i k);
 destruct (Nat.leb_spec (k+1) i); cbn; try reflexivity; lia.
Qed.
Lemma capture_support_avoids t p positions :
 on_free_vars p t -> forallb (fun i => noccur_between i 1 t) positions ->
 on_free_vars (fun i => p i && capture_avoids positions i) t.
Proof.
 induction positions as [|i positions IH]; intro supported; cbn; [|move/andP=> [head tail]].
 - intro. eapply on_free_vars_impl; [|exact supported]. intro j. now rw andb_true_r.
 - pose proof (capture_support_avoid t p i 1 supported head) as first.
   pose proof (IH supported tail) as rest.
   eapply capture_support_merge; [|exact first|exact rest].
   move=> j /andP [pj outside] /andP [_ avoided].
   change (p j && (negb (Nat.eqb j i) && capture_avoids positions j)).
   now rw pj -capture_outside_one outside avoided.
Qed.
Definition capture_covers_omissions mask positions :=
 forall i, i < #|mask| -> capture_selected mask i = false -> In i positions.
Lemma capture_independent_support mask positions t :
 closedn #|mask| t -> capture_covers_omissions mask positions ->
 forallb (fun i => noccur_between i 1 t) positions -> on_free_vars (capture_selected mask) t.
Proof.
 intros scoped covers independent. rw closedP_on_free_vars in scoped.
 pose proof (capture_support_avoids t _ _ scoped independent) as supported.
 eapply on_free_vars_impl; [|exact supported].
 move=> i /andP [inside avoids].
 destruct (capture_selected mask i) eqn:selected; [reflexivity|].
 assert (bound : i < #|mask|).
 { unfold closedP in inside. destruct (i <? #|mask|) eqn:lt; [now apply Nat.ltb_lt|discriminate]. }
 unfold capture_avoids in avoids.
 pose proof (proj1 (forallb_forall _ _) avoids i (covers i bound selected)) as absent.
 now rw Nat.eqb_refl in absent.
Qed.
Lemma capture_covers_push b mask positions : capture_covers_omissions mask positions ->
 capture_covers_omissions (b::mask) (if b then map S positions else 0::map S positions).
Proof.
 intros covers [|i] bound absent; destruct b; cbn in absent |- *; try discriminate; [now left| |].
 all: first [apply in_map|right; apply in_map]; apply covers; [cbn in bound; lia|exact absent].
Qed.
Definition capture_nonrecursive_mask kn Γ := map (capture_block_free kn) Γ.
Lemma capture_nonrecursive_mask_only kn Γ :
 capture_only (capture_block_free kn) (capture_nonrecursive_mask kn Γ) Γ.
Proof.
 induction Γ as [|d Γ IH]; cbn [capture_nonrecursive_mask map capture_only]; [reflexivity|].
 change (capture_only (capture_block_free kn) (capture_nonrecursive_mask kn Γ) Γ &&
   (if capture_block_free kn d then capture_block_free kn d else true)).
 rw IH. destruct (capture_block_free kn d); reflexivity.
Qed.

(** Passing a checked constructor prefix establishes the capture dependencies
    and identifies all omitted (recursive) variables for the remaining fields. *)
Lemma capture_rec_args_prefix kn fields : forall Γ positions rest,
 All (fun d => d.(decl_body) = None) fields ->
 closedn_ctx 0 (List.rev fields ++ Γ) -> rec_args_ok kn positions (fields ++ rest) ->
 capture_dependencies (capture_nonrecursive_mask kn Γ) Γ ->
 capture_covers_omissions (capture_nonrecursive_mask kn Γ) positions ->
 { positions' : list nat &
   (capture_dependencies (capture_nonrecursive_mask kn (List.rev fields ++ Γ)) (List.rev fields ++ Γ) *
    capture_covers_omissions (capture_nonrecursive_mask kn (List.rev fields ++ Γ)) positions' *
    rec_args_ok kn positions' rest)%type }.
Proof.
 induction fields as [|d fields IH]; intros Γ positions rest assumptions scoped independent deps covers.
 - exists positions. cbn in *. repeat split; assumption.
 - inversion assumptions as [|? ? body_none tail]; subst.
   destruct d as [na body A s]; cbn in body_none. subst body.
   cbn [List.rev] in scoped |- *. rw -app_assoc in scoped |- *. cbn [app] in scoped |- *.
   cbn [app rec_args_ok decl_body decl_type] in independent.
   move/andP: independent=> [field_independent remaining].
   assert (local_scoped : closedn_ctx 0 (vass na s A :: Γ)).
   { rw closedn_ctx_app in scoped. now move/andP: scoped=> [local_scoped _]. }
   rw closedn_ctx_cons in local_scoped. move/andP: local_scoped=> [_ field_scoped].
   assert (supported : on_free_vars (capture_selected (capture_nonrecursive_mask kn Γ)) A).
   { eapply capture_independent_support; [|exact covers|].
     - unfold capture_nonrecursive_mask. rw length_map. exact field_scoped.
     - eapply forallb_impl; [|exact field_independent]. intros i _. cbn. now move/andP=> [h _]. }
   eapply IH; [exact tail|exact scoped|exact remaining| |].
   + cbn [capture_nonrecursive_mask map capture_dependencies].
     apply/andP; split; [exact deps|].
     unfold capture_block_free. cbn. rw andb_true_r.
     destruct (no_ind_occ kn A); [exact supported|reflexivity].
   + pose proof (capture_covers_push (capture_block_free kn (vass na s A)) _ _ covers) as pushed.
     change (capture_covers_omissions
       ((no_ind_occ kn A && true) :: capture_nonrecursive_mask kn Γ)
       (if negb (no_ind_occ kn A) then 0::map S positions else map S positions)).
     rw andb_true_r.
     unfold capture_block_free in pushed. cbn in pushed. rw andb_true_r in pushed.
     destruct (no_ind_occ kn A); exact pushed.
Defined.

Theorem capture_rec_args_field kn Γ na s t :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 rec_args_ok kn [] (List.rev Γ ++ [vass na s t]) ->
 (capture_dependencies (capture_nonrecursive_mask kn Γ) Γ *
  on_free_vars (capture_selected (capture_nonrecursive_mask kn Γ)) t)%type.
Proof.
 intros assumptions scoped field_scoped independent.
 assert (prefix_scoped : closedn_ctx 0 (List.rev (List.rev Γ) ++ [])).
 { now rw List.rev_involutive app_nil_r. }
 assert (empty_cover : capture_covers_omissions (capture_nonrecursive_mask kn []) []).
 { intros i bound. cbn in bound. lia. }
 destruct (capture_rec_args_prefix kn (List.rev Γ) [] [] [vass na s t]
   (All_rev _ _ _ assumptions) prefix_scoped independent eq_refl empty_cover)
   as [positions [[deps covers] remaining]].
 rw List.rev_involutive app_nil_r in deps, covers.
 split; [exact deps|].
 eapply capture_independent_support; [|exact covers|].
 - unfold capture_nonrecursive_mask. now rw length_map.
 - cbn [rec_args_ok] in remaining. move/andP: remaining=> [checks _].
   eapply forallb_impl; [|exact checks]. intros i _. cbn. now move/andP=> [check _].
Qed.

Theorem capture_rec_args_opening_nonrecursive kn Γ na s ind u args mask :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ ->
 forallb (closedn #|Γ|) args ->
 rec_args_ok kn [] (List.rev Γ ++ [vass na s (tInd ind u args)]) ->
 capture_prune Γ args (fun _ => false) = Some mask ->
 All (fun d => capture_block_free kn d) (capture_context mask Γ).
Proof.
 intros assumptions scoped args_scoped independent computed.
 destruct (capture_rec_args_field kn Γ na s (tInd ind u args)
   assumptions scoped args_scoped independent) as [deps supported].
 eapply capture_prune_nonrecursive; [exact computed| |apply capture_nonrecursive_mask_only].
 unfold capture_check. apply/andP; split; [now apply/andP; split|].
 apply forallb_forall. intros i _. reflexivity.
Qed.

Theorem capture_rec_args_opening_total kn Γ na s ind u args :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ ->
 forallb (closedn #|Γ|) args ->
 rec_args_ok kn [] (List.rev Γ ++ [vass na s (tInd ind u args)]) ->
 {mask : list bool &
   ((capture_prune Γ args (fun _ => false) = Some mask) *
    All (fun d => capture_block_free kn d) (capture_context mask Γ))%type}.
Proof.
 intros assumptions scoped args_scoped independent.
 destruct (capture_prune_total Γ args (fun _ => false) scoped args_scoped) as [mask computed].
 exists mask. split; [exact computed|].
 eapply capture_rec_args_opening_nonrecursive; eassumption.
Defined.
