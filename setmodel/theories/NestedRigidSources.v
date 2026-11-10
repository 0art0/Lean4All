(* Distributed under the terms of the MIT license. *)
(** M2 (b): the rigid-source restriction R3 ([SupportedNestedSpec.rigid_source])
    is an invariant of the positivity expansion.  Every reduction step of the
    expansion of a rigid term stutters, abstraction and instantiation keep
    terms rigid, and opening a hereditarily rigid container produces rigid
    contexts and instances.  The copy origins of a supported source are
    therefore made of rigid, hence faithfully annotated, types.

    This file is the only place where R3 is used: the rest of the
    development consumes [nested_rigid_invariant] through the abstract
    [expansion_invariant] interface of [NestedCopyCaptures.v].  Generalising
    R3 only requires another instance of that interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInduction PCUICLiftSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedFaithfulAnnotations NestedRigidExpansion
 NestedFreshMarkers NestedCopyCaptures.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma closed1_up {k t} : closedn 1 t -> closedn (S k) t.
Proof. intros h. eapply closed_upwards; [exact h|lia]. Qed.

Section Terms.
Context (ok : kername -> bool).

Lemma rigid_source_positivity_rigid t : rigid_source ok t -> positivity_rigid t.
Proof. destruct t; cbn; try discriminate; reflexivity. Qed.

Lemma rigid_source_mono (ok' : kername -> bool) t :
 (forall k, ok k -> ok' k) -> rigid_source ok t -> rigid_source ok' t.
Proof.
 intros hok. induction t using term_forall_list_ind; cbn [rigid_source]; intros h;
   try discriminate h; try exact h.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 hA)|exact (IHt2 hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 hA)|].
   apply/andP; split; [exact hC|exact (IHt3 hb)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact (hok _ hi)|].
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p hx)|exact (IHX hl)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact (hok _ hi)|].
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p hx)|exact (IHX hl)].
Qed.

Lemma rigid_source_faithful t : forall k, rigid_source ok t -> faithful_syntax k t.
Proof.
 induction t using term_forall_list_ind; intros k h; cbn [rigid_source] in h;
   try discriminate h; cbn [faithful_syntax]; apply/orP; right; try reflexivity.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ hA)|exact (IHt2 _ hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ hA)|].
   apply/andP; split; [exact (closed1_up hC)|exact (IHt3 _ hb)].
 - move/andP: h=> [_ hl]. induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
 - move/andP: h=> [_ hl]. induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
Qed.

Lemma rigid_source_lift t : forall n k, rigid_source ok t -> rigid_source ok (lift n k t).
Proof.
 induction t using term_forall_list_ind; intros nl k h; cbn [rigid_source] in h;
   try discriminate h; cbn [lift rigid_source]; try reflexivity.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ _ hA)|exact (IHt2 _ _ hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ _ hA)|].
   rewrite (lift_closed nl (S k) _ (closed1_up hC)).
   apply/andP; split; [exact hC|exact (IHt3 _ _ hb)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rewrite forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ _ hx)|exact (IHX hl)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rewrite forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ _ hx)|exact (IHX hl)].
Qed.

Lemma rigid_source_subst σ t : forallb (rigid_source ok) σ ->
 forall k, rigid_source ok t -> rigid_source ok (subst σ k t).
Proof.
 intros hσ. induction t using term_forall_list_ind; intros k h; cbn [rigid_source] in h;
   try discriminate h; cbn [subst rigid_source]; try reflexivity.
 - destruct Nat.leb; [|reflexivity].
   destruct nth_error eqn:e; [|reflexivity].
   apply rigid_source_lift. exact (proj1 (forallb_forall _ _) hσ _ (nth_error_In _ _ e)).
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ hA)|exact (IHt2 _ hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ hA)|].
   rewrite (subst_closedn σ (S k) _ (closed1_up hC)).
   apply/andP; split; [exact hC|exact (IHt3 _ hb)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rewrite forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rewrite forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
Qed.

Lemma rigid_source_subst_instance u t : rigid_source ok t -> rigid_source ok (subst_instance u t).
Proof.
 induction t using term_forall_list_ind; intros h; cbn [rigid_source] in h;
   try discriminate h; cbn; try reflexivity.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 hA)|exact (IHt2 hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 hA)|].
   apply/andP; split; [rewrite closedn_subst_instance; exact hC|exact (IHt3 hb)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rewrite forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p hx)|exact (IHX hl)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rewrite forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p hx)|exact (IHX hl)].
Qed.

End Terms.

Section Contexts.
Context (ok : kername -> bool).
Definition rigid_context (Γ : context) : bool := forallb (fun d => rigid_source ok d.(decl_type)) Γ.

Lemma rigid_context_subst σ k Γ : forallb (rigid_source ok) σ -> rigid_context Γ ->
 rigid_context (subst_context σ k Γ).
Proof.
 intros hσ. induction Γ as [|d Γ IH]; [reflexivity|].
 rewrite subst_context_snoc. cbn. move=> /andP [hd hΓ].
 apply/andP; split; [exact (rigid_source_subst _ _ _ hσ _ hd)|exact (IH hΓ)].
Qed.

Lemma rigid_context_subst_instance u Γ : rigid_context Γ -> rigid_context (subst_instance u Γ).
Proof.
 induction Γ as [|d Γ IH]; [reflexivity|]. cbn. move=> /andP [hd hΓ].
 apply/andP; split; [exact (rigid_source_subst_instance _ _ _ hd)|exact (IH hΓ)].
Qed.

Lemma rigid_context_firstn n Γ : rigid_context Γ -> rigid_context (firstn n Γ).
Proof.
 induction Γ as [|d Γ IH] in n |- *; destruct n; try reflexivity. cbn. move=> /andP [hd hΓ].
 apply/andP; split; [exact hd|exact (IH _ hΓ)].
Qed.

Lemma rigid_context_app Γ Δ : rigid_context Γ -> rigid_context Δ -> rigid_context (Γ ,,, Δ).
Proof. rewrite /rigid_context /app_context forallb_app. move=> -> -> //. Qed.

Lemma rigid_context_faithful Γ : rigid_context Γ -> forallb (fun d => faithful_syntax 0 d.(decl_type)) Γ.
Proof.
 induction Γ as [|d Γ IH]; [reflexivity|]. cbn. move=> /andP [hd hΓ].
 apply/andP; split; [exact (rigid_source_faithful _ _ _ hd)|exact (IH hΓ)].
Qed.
End Contexts.

(** ** Hereditarily rigid containers *)

Lemma rigid_containers_declared decls k : rigid_containers decls k -> lookup_global decls k <> None.
Proof.
 induction decls as [|d rest IH]; cbn; [discriminate|].
 destruct (k == d.1); [discriminate|exact IH].
Qed.

Lemma rigid_containers_container decls kn m : NoDup (map fst decls) ->
 lookup_global decls kn = Some (InductiveDecl m) -> rigid_containers decls kn ->
 rigid_container (rigid_containers decls) kn m.
Proof.
 induction decls as [|d rest IH]; cbn; [discriminate|]. intros nd.
 inversion nd as [|? ? H nd']; subst; clear nd; rename nd' into nd.
 assert (sub : forall k', rigid_containers rest k' -> rigid_containers (d :: rest) k').
 { intros k' h'. cbn. destruct (eqb_spec k' d.1) as [->|_]; [|exact h'].
   exfalso. apply (rigid_containers_declared _ _ h'), lookup_global_None. exact H. }
 destruct (eqb_spec kn d.1) as [->|ne].
 - intros [= e] hm. rewrite e in hm. unfold rigid_container in hm |- *.
   move/andP: hm=> [hp hb]. apply/andP; split.
   + eapply forallb_impl; [|exact hp]. intros x _ hx. eapply rigid_source_mono; [|exact hx].
     intros kk hk. cbn beta in hk. cbn.
     destruct (eqb_spec kk d.1); [rewrite e; unfold rigid_container; rewrite hp hb //|exact hk].
   + eapply forallb_impl; [|exact hb]. intros b _ hb'. eapply forallb_impl; [|exact hb'].
     intros c _ hc. eapply rigid_source_mono; [|exact hc].
     intros kk hk. cbn beta in hk. cbn.
     destruct (eqb_spec kk d.1); [rewrite e; unfold rigid_container; rewrite hp hb //|exact hk].
 - rewrite (proj2 (eqb_spec_false _ _) ne) || idtac. intros hl hr. specialize (IH nd hl hr). unfold rigid_container in IH |- *.
   move/andP: IH=> [hp hb]. apply/andP; split.
   + eapply forallb_impl; [|exact hp]. intros x _ hx. exact (rigid_source_mono _ _ _ sub hx).
   + eapply forallb_impl; [|exact hb]. intros b _ hb'. eapply forallb_impl; [|exact hb'].
     intros c _ hc. exact (rigid_source_mono _ _ _ sub hc).
Qed.

(** ** Abstraction keeps sources rigid

    A rigid source has no reduct, so the abstraction of a constructor of a
    rigid container is the rigid term obtained by replacing the recursive
    occurrences by the (accepted) marker. *)
Lemma rigid_source_canc {cf : checker_flags} {Pcmp} Σ owner marker u nrec (ok ok' : kername -> bool) :
 (forall k, ok k -> ok' k) -> ok' marker.(inductive_mind) ->
 forall pars Γ t a,
 comparison_abstract_nested_constructor Pcmp Σ owner marker u nrec pars Γ t a ->
 rigid_source ok t -> rigid_source ok' a.
Proof.
 intros hok hm. fix IH 5. intros pars Γ t a c. destruct c; intros h.
 - exact (rigid_source_mono _ _ _ hok h).
 - cbn in h |- *. move/andP: h=> [_ hl]. rewrite hm /=.
   apply forallb_skipn. eapply forallb_impl; [|exact hl]. intros x _ hx.
   exact (rigid_source_mono _ _ _ hok hx).
 - cbn in h |- *. move/andP: h=> [hi hl]. rewrite (hok _ hi) /=.
   clear n; induction a as [|x y xs ys cxy cs IHcs]; [reflexivity|]. cbn in hl |- *.
   move/andP: hl=> [hx hl]. rewrite (IH _ _ _ _ cxy hx) /=. exact (IHcs hl).
 - cbn in h |- *. move/andP: h=> [hA hB].
   rewrite (IH _ _ _ _ c1 hA) /=. exact (IH _ _ _ _ c2 hB).
 - cbn in h |- *. move/andP: h=> [hA /andP [hC hb]].
   rewrite (IH _ _ _ _ c1 hA) hC /=. exact (IH _ _ _ _ c2 hb).
 - have e := positivity_red_rigid _ _ _ _ p (rigid_source_positivity_rigid _ _ h).
   subst reduct. exact (IH _ _ _ _ c h).
 - discriminate h.
 - discriminate h.
Qed.

(** ** The rigid expansion invariant *)

Lemma forallb_firstn' {A} (p : A -> bool) n l : forallb p l -> forallb p (firstn n l).
Proof.
 induction l as [|x l IH] in n |- *; destruct n; try reflexivity. cbn. move=> /andP [hx hl].
 rewrite hx /=. exact (IH _ hl).
Qed.

Section Invariant.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (owner : kername).
Hypothesis nodup : NoDup (map fst Σ.1.(declarations)).

(** Accepted names: hereditarily rigid containers, and undeclared names
    (the owner block and the specialization markers). *)
Definition rigid_ok (k : kername) : bool :=
  rigid_containers Σ.1.(declarations) k ||
  match lookup_env Σ.1 k with None => true | Some _ => false end.

Definition rigid_inv (Γ : context) (t : term) : Type :=
  (rigid_context rigid_ok Γ * rigid_source rigid_ok t)%type.

Definition nested_rigid_invariant : expansion_invariant Σ owner rigid_inv.
Proof.
 constructor.
 - intros Γ na sA sB A B [hΓ h]. cbn in h. move/andP: h=> [hA hB].
   split; [apply/andP; split; [exact hA|exact hΓ]|exact hB].
 - intros Γ na sA sB A B [hΓ h]. cbn in h. move/andP: h=> [hA hB]. exact (hΓ, hA).
 - intros Γ na s b A B T [_ h]. discriminate h.
 - intros Γ t reduct red [hΓ h].
   rewrite (positivity_red_rigid _ _ _ _ red (rigid_source_positivity_rigid _ _ h)). exact (hΓ, h).
 - intros Γ s s' A [_ h]. discriminate h.
 - intros Γ T s' f [_ h]. discriminate h.
 - intros heads Γ ind u args container body nrec marker decl _ _ _ fresh [hΓ h].
   cbn in h. move/andP: h=> [hok hargs].
   destruct decl as [hmind hbody].
   have hlook := proj1 (lookup_global_Some_iff_In_NoDup _ _ _ nodup) hmind.
   have hrc : rigid_containers Σ.1.(declarations) ind.(inductive_mind).
   { move/orP: hok=> [h|h]; [exact h|]. unfold lookup_env in h. rewrite hlook in h. discriminate h. }
   have hc := rigid_containers_container _ _ _ nodup hlook hrc.
   unfold rigid_container in hc. move/andP: hc=> [hp hb].
   have hctors := proj1 (forallb_forall _ _) hb body (nth_error_In _ _ hbody).
   have hmk : rigid_ok marker.(inductive_mind).
   { unfold rigid_ok. rewrite (smf_lookup _ _ _ _ _ _ fresh). apply orbT. }
   have hsub : forall k, rigid_containers Σ.1.(declarations) k -> rigid_ok k.
   { intros k hk. unfold rigid_ok. rewrite hk //. }
   eapply All_impl; [exact (forallb_All _ _ hctors)|]. intros cd hcd abstracted canc.
   split.
   + apply rigid_context_app; [exact hΓ|].
     apply rigid_context_subst.
     * rewrite forallb_rev. exact (forallb_firstn' _ _ _ hargs).
     * apply rigid_context_subst_instance, rigid_context_firstn.
       eapply forallb_impl; [|exact hp]. intros x _ hx. exact (rigid_source_mono _ _ _ hsub hx).
   + unfold nested_constructor_instance. apply rigid_source_subst.
     * rewrite forallb_rev /nested_open_arguments forallb_app !forallb_map. apply/andP; split.
       -- eapply forallb_impl; [|exact (forallb_firstn' _ _ _ hargs)]. intros x _ hx.
          exact (rigid_source_lift _ _ _ _ hx).
       -- apply forallb_forall. intros x _. reflexivity.
     * apply rigid_source_subst_instance.
       exact (rigid_source_canc _ _ _ _ _ _ _ hsub hmk _ _ _ _ canc hcd).
Defined.

(** The interface lemma: every copy origin of an expansion of a rigid
    source has a faithfully annotated context and arguments. *)
Lemma rigid_inv_faithful Γ ind u args : rigid_inv Γ (tInd ind u args) ->
 forallb (fun d => faithful_syntax 0 d.(decl_type)) Γ * faithful_syntax 0 (tInd ind u args).
Proof.
 intros [hΓ h]. split; [exact (rigid_context_faithful _ _ hΓ)|exact (rigid_source_faithful _ _ _ h)].
Qed.
End Invariant.
