(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuard.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedPositivityExpansion.
Require MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedCaptureMinimality MetaRocq.SetModel.Nested.NestedCaptureCertificates.
Require MetaRocq.SetModel.Nested.NestedFaithfulAnnotations MetaRocq.SetModel.Nested.NestedCopyCaptures.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** M2 (b), explicit route: positivity reductions cannot fire on rigid
    terms (variables, sorts, products, abstractions, inductives and
    constructors). Expansions and abstractions of rigid terms therefore only
    contain stuttering reduction steps, and the contexts of the copy origins
    they produce are made of syntactic subterms of the (instantiated) source
    and container constructor types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInduction PCUICLiftSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedFaithfulAnnotations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition positivity_rigid (t : term) : bool :=
 match t with
 | tRel _ | tVar _ | tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _
 | tInd _ _ _ | tConstruct _ _ _ _ => true
 | _ => false
 end.

Lemma positivity_rigid_mkApps f args :
 positivity_rigid f = false -> positivity_rigid (mkApps f args) = false.
Proof.
 induction args as [|a args IH] in f |- *; intros h; [exact h|].
 cbn. apply IH. reflexivity.
Qed.

Lemma positivity_step_rigid Σ Γ t u :
 positivity_step Σ Γ t u -> positivity_rigid t = false.
Proof.
 destruct 1; try reflexivity; apply positivity_rigid_mkApps; reflexivity.
Qed.

Lemma positivity_reduction_rigid Σ Γ t v :
 positivity_reduction Σ Γ t v -> positivity_rigid t -> v = t.
Proof.
 destruct 1 as [t|t u v step _]; intros rigid; [reflexivity|].
 now rw (positivity_step_rigid _ _ _ _ step) in rigid.
Qed.

(** The production instance, as used by expansions and abstractions. *)
Lemma positivity_red_rigid Σ Γ t v :
 positivity_red Σ Γ t v -> positivity_rigid t -> v = t.
Proof. exact (positivity_reduction_rigid Σ Γ t v). Qed.

(** * Rigid faithful terms

    [rigid_faithful k t]: every node of [t] that is not closed in [k] locals
    is rigid, and its annotations read only locals bound inside [t]. It
    strengthens [faithful_syntax] by excluding open applications (a beta
    redex could fire there). *)
Fixpoint rigid_faithful (k : nat) (t : term) : bool :=
 closedn k t ||
 match t with
 | tRel _ | tVar _ | tSort _ => true
 | tProd _ _ _ A B => rigid_faithful k A && rigid_faithful (S k) B
 | tLambda _ _ _ A C b => rigid_faithful k A && (closedn (S k) C && rigid_faithful (S k) b)
 | tInd _ _ args | tConstruct _ _ _ args => forallb (rigid_faithful k) args
 | _ => false
 end.

Lemma rigid_faithful_closed k t : closedn k t -> rigid_faithful k t.
Proof. intros h. destruct t; cbn -[closedn]; rw h; reflexivity. Qed.

Lemma rigid_faithful_open k t : rigid_faithful k t -> closedn k t = false -> positivity_rigid t.
Proof. destruct t; cbn -[closedn]; intros h e; rw ?e in h; try discriminate h; reflexivity. Qed.

Lemma rigid_faithful_syntax t : forall k, rigid_faithful k t -> faithful_syntax k t.
Proof.
 induction t using term_forall_list_ind; intros k; cbn [rigid_faithful faithful_syntax];
   move=> /orP [cl|h]; try (apply/orP; left; exact cl); apply/orP; right;
   try exact h; try discriminate h.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ hA)|exact (IHt2 _ hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ hA)|].
   apply/andP; split; [exact hC|exact (IHt3 _ hb)].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
Qed.

Lemma rigid_faithful_reduction Σ Γ t v k :
 positivity_reduction Σ Γ t v -> rigid_faithful k t -> rigid_faithful k v.
Proof.
 intros red rf. destruct (closedn k t) eqn:cl.
 - apply rigid_faithful_closed. exact (positivity_reduction_closed Σ Γ t v red k cl).
 - pose proof (rigid_faithful_open k t rf cl) as rigid.
   now rw (positivity_reduction_rigid Σ Γ t v red rigid).
Qed.

Lemma rigid_faithful_red Σ Γ t v k :
 positivity_red Σ Γ t v -> rigid_faithful k t -> rigid_faithful k v.
Proof. exact (rigid_faithful_reduction Σ Γ t v k). Qed.

Lemma rigid_faithful_mono t : forall k k', k <= k' -> rigid_faithful k t -> rigid_faithful k' t.
Proof.
 induction t using term_forall_list_ind; intros k k' hle; cbn [rigid_faithful];
   move=> /orP [cl|h]; try (apply/orP; left; exact (cu cl hle)); apply/orP; right;
   try exact h; try discriminate h.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ _ hle hA)|apply (IHt2 (S k)); [lia|exact hB]].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ _ hle hA)|].
   apply/andP; split; [exact (cuS hC hle)|apply (IHt3 (S k)); [lia|exact hb]].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
Qed.

Lemma rigid_faithful_lift t : forall n k j, k <= j -> rigid_faithful k t -> rigid_faithful k (lift n j t).
Proof.
 induction t using term_forall_list_ind; intros nl k j hle; cbn [rigid_faithful];
   move=> /orP [cl|h];
   try (rw (lift_closed nl j _ (cu cl hle)); apply rigid_faithful_closed, cl);
   try discriminate h; cbn [lift]; apply/orP; right; try exact h.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ _ _ hle hA)|apply IHt2; [lia|exact hB]].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ _ _ hle hA)|].
   rw (lift_closed nl (S j) _ (cuS hC hle)).
   apply/andP; split; [exact hC|apply IHt3; [lia|exact hb]].
 - rw forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ _ hle hx)|exact (IHX hl)].
 - rw forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ _ hle hx)|exact (IHX hl)].
Qed.

Lemma rigid_faithful_subst σ t : forallb (rigid_faithful 0) σ ->
 forall k j, k <= j -> rigid_faithful k t -> rigid_faithful k (subst σ j t).
Proof.
 intros hσ. induction t using term_forall_list_ind; intros k j hle; cbn [rigid_faithful];
   move=> /orP [cl|h];
   try (rw (subst_closedn σ j _ (cu cl hle)); apply rigid_faithful_closed, cl);
   try discriminate h; cbn [subst].
 - destruct Nat.leb; [|apply/orP; right; reflexivity].
   destruct nth_error eqn:e; [|apply/orP; right; reflexivity].
   apply (rigid_faithful_mono _ 0); [lia|]. apply rigid_faithful_lift; [lia|].
   exact (proj1 (forallb_forall _ _) hσ _ (nth_error_In _ _ e)).
 - apply/orP; right; reflexivity.
 - apply/orP; right; reflexivity.
 - apply/orP; right. move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ _ hle hA)|apply IHt2; [lia|exact hB]].
 - apply/orP; right. move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ _ hle hA)|].
   rw (subst_closedn σ (S j) _ (cuS hC hle)).
   apply/andP; split; [exact hC|apply IHt3; [lia|exact hb]].
 - apply/orP; right. rw forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
 - apply/orP; right. rw forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
Qed.

(* ---- run 211: merged from NestedRigidSources.v ---- *)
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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedFaithfulAnnotations NestedPositivityExpansion NestedCopyCaptures.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers.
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
   rw (lift_closed nl (S k) _ (closed1_up hC)).
   apply/andP; split; [exact hC|exact (IHt3 _ _ hb)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rw forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ _ hx)|exact (IHX hl)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rw forallb_map.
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
   rw (subst_closedn σ (S k) _ (closed1_up hC)).
   apply/andP; split; [exact hC|exact (IHt3 _ hb)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rw forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rw forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
Qed.

Lemma rigid_source_subst_instance u t : rigid_source ok t -> rigid_source ok t@[u].
Proof.
 induction t using term_forall_list_ind; intros h; cbn [rigid_source] in h;
   try discriminate h; cbn; try reflexivity.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 hA)|exact (IHt2 hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 hA)|].
   apply/andP; split; [rw closedn_subst_instance; exact hC|exact (IHt3 hb)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rw forallb_map.
   induction X; cbn in *; [reflexivity|]. move/andP: hl=> [hx hl].
   apply/andP; split; [exact (p hx)|exact (IHX hl)].
 - move/andP: h=> [hi hl]. apply/andP; split; [exact hi|]. rw forallb_map.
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
 rw subst_context_snoc. cbn. move=> /andP [hd hΓ].
 apply/andP; split; [exact (rigid_source_subst _ _ _ hσ _ hd)|exact (IH hΓ)].
Qed.

Lemma rigid_context_subst_instance u Γ : rigid_context Γ -> rigid_context Γ@[u].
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
Proof. rw /rigid_context /app_context forallb_app. move=> -> -> //. Qed.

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
 - intros [= e] hm. rw e in hm. unfold rigid_container in hm |- *.
   move/andP: hm=> [hp hb]. apply/andP; split.
   + eapply forallb_impl; [|exact hp]. intros x _ hx. eapply rigid_source_mono; [|exact hx].
     intros kk hk. cbn beta in hk. cbn.
     destruct (eqb_spec kk d.1); [rw e; unfold rigid_container; rw hp hb //|exact hk].
   + eapply forallb_impl; [|exact hb]. intros b _ hb'. eapply forallb_impl; [|exact hb'].
     intros c _ hc. eapply rigid_source_mono; [|exact hc].
     intros kk hk. cbn beta in hk. cbn.
     destruct (eqb_spec kk d.1); [rw e; unfold rigid_container; rw hp hb //|exact hk].
 - rw (proj2 (eqb_spec_false _ _) ne) || idtac. intros hl hr. specialize (IH nd hl hr). unfold rigid_container in IH |- *.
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
 - cbn in h |- *. move/andP: h=> [_ hl]. rw hm /=.
   apply forallb_skipn. eapply forallb_impl; [|exact hl]. intros x _ hx.
   exact (rigid_source_mono _ _ _ hok hx).
 - cbn in h |- *. move/andP: h=> [hi hl]. rw (hok _ hi) /=.
   clear n; induction a as [|x y xs ys cxy cs IHcs]; [reflexivity|]. cbn in hl |- *.
   move/andP: hl=> [hx hl]. rw (IH _ _ _ _ cxy hx) /=. exact (IHcs hl).
 - cbn in h |- *. move/andP: h=> [hA hB].
   rw (IH _ _ _ _ c1 hA) /=. exact (IH _ _ _ _ c2 hB).
 - cbn in h |- *. move/andP: h=> [hA /andP [hC hb]].
   rw (IH _ _ _ _ c1 hA) hC /=. exact (IH _ _ _ _ c2 hb).
 - have e := positivity_red_rigid _ _ _ _ p (rigid_source_positivity_rigid _ _ h).
   subst reduct. exact (IH _ _ _ _ c h).
 - discriminate h.
 - discriminate h.
Qed.

(** ** The rigid expansion invariant *)

Lemma forallb_firstn' {A} (p : A -> bool) n l : forallb p l -> forallb p (firstn n l).
Proof.
 induction l as [|x l IH] in n |- *; destruct n; try reflexivity. cbn. move=> /andP [hx hl].
 rw hx /=. exact (IH _ hl).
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
   rw (positivity_red_rigid _ _ _ _ red (rigid_source_positivity_rigid _ _ h)). exact (hΓ, h).
 - intros Γ s s' A [_ h]. discriminate h.
 - intros Γ T s' f [_ h]. discriminate h.
 - intros heads Γ ind u args container body nrec marker decl _ _ _ fresh [hΓ h].
   cbn in h. move/andP: h=> [hok hargs].
   destruct decl as [hmind hbody].
   have hlook := proj1 (lookup_global_Some_iff_In_NoDup _ _ _ nodup) hmind.
   have hrc : rigid_containers Σ.1.(declarations) ind.(inductive_mind).
   { move/orP: hok=> [h|h]; [exact h|]. unfold lookup_env in h. rw hlook in h. discriminate h. }
   have hc := rigid_containers_container _ _ _ nodup hlook hrc.
   unfold rigid_container in hc. move/andP: hc=> [hp hb].
   have hctors := proj1 (forallb_forall _ _) hb body (nth_error_In _ _ hbody).
   have hmk : rigid_ok marker.(inductive_mind).
   { unfold rigid_ok. rw (smf_lookup _ _ _ _ _ _ fresh). apply orbT. }
   have hsub : forall k, rigid_containers Σ.1.(declarations) k -> rigid_ok k.
   { intros k hk. unfold rigid_ok. rw hk //. }
   eapply All_impl; [exact (forallb_All_box _ _ hctors)|]. intros cd [hcd] abstracted canc.
   split.
   + apply rigid_context_app; [exact hΓ|].
     apply rigid_context_subst.
     * rw forallb_rev. exact (forallb_firstn' _ _ _ hargs).
     * apply rigid_context_subst_instance, rigid_context_firstn.
       eapply forallb_impl; [|exact hp]. intros x _ hx. exact (rigid_source_mono _ _ _ hsub hx).
   + unfold nested_constructor_instance. apply rigid_source_subst.
     * rw forallb_rev /nested_open_arguments forallb_app !forallb_map. apply/andP; split.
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

(* ---- run 212: merged from NestedRigidCaptures.v ---- *)
Module NestedRigidCaptures.
(** M2 (b): block-level wiring.  For a block whose constructor types are
    rigid sources over hereditarily rigid containers (restriction R3 of
    [SupportedNestedSpec.nested_supported]), every copy of the checked
    expansion takes the block-free branch of
    [nested_copy_capture_assessment]: its pruned capture context does not
    mention the block.

    R3 enters only through [NestedRigidSources.nested_rigid_invariant] and
    [NestedRigidSources.rigid_inv_faithful]. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuard MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCaptureMinimality MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive MetaRocq.SetModel.Nested.NestedCaptureCertificates MetaRocq.SetModel.Nested.NestedFaithfulAnnotations MetaRocq.SetModel.Nested.NestedCopyCaptures.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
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
     intros _. subst k. cbn. unfold lookup_env. rw (proj1 (fresh_global_iff_lookup_global_None _ _) fresh). apply orbT.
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
End NestedRigidCaptures.
