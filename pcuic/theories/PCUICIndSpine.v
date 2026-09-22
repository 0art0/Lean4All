(* Distributed under the terms of the MIT license. *)

(** Inversion of typing at an applied inductive. Recover instance consistency
   and typed arguments, then derive parameter substitutions by turning the
   typing spine into an arity spine. [telescope_chain_app] supplies the
   required product-chain inversion. Longer notes:
   [proof-commentary.md#pcuicindspine]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICValidity PCUICInduction
     PCUICValidityCase PCUICValidityProj PCUICClosed PCUICSortRelevance.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* Inductive-spine typings arise from [type_Ind], application, and
   conversion. The following syntax lemmas support inversion on those three
   cases. *)
Lemma mkApps_tInd_eq_tApp {ind u args t a} :
  mkApps (tInd ind u) args = tApp t a ->
  ∑ args', (args = args' ++ [a]) × (t = mkApps (tInd ind u) args').
Proof.
  induction args using rev_ind.
  - cbn. intros e. discriminate e.
  - intros e. rw mkApps_app in e. cbn in e. noconf e.
    exists args. split; reflexivity.
Qed.

(** Every rule but [type_Ind], [type_App] and [type_Cumul] falls to this: its
    subject is a former that is neither an application nor a [tInd]. *)
Ltac ind_clash :=
  match goal with
  | e : _ = mkApps (tInd _ _) _ |- _ =>
      exfalso;
      let e' := fresh in
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]; discriminate e'
  end.

(** The closure of the inductive types under the two moves the typing rules
    make on the way up a spine.  [iat_app] is [type_App], with all three of
    its premises kept; [iat_cumul] is [type_Cumul]. *)
Inductive ind_app_type {cf} (Σ : global_env_ext) (Γ : context)
    (ind : inductive) (u : Instance.t) : list term -> term -> Type :=
| iat_decl mdecl idecl :
    wf_local Σ Γ ->
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ (ind_universes mdecl) u ->
    ind_app_type Σ Γ ind u [] (idecl.(ind_type)@[u])
| iat_app args na A B s a :
    ind_app_type Σ Γ ind u args (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ind_app_type Σ Γ ind u (args ++ [a]) (B {0 := a})
| iat_cumul args A B s :
    ind_app_type Σ Γ ind u args A ->
    Σ ;;; Γ |- B : tSort s ->
    @cumulSpec0 _ typing Σ Γ Conv A B (tSort s) ->
    ind_app_type Σ Γ ind u args B.
Arguments iat_decl {cf Σ Γ ind u} [mdecl idecl].
Arguments iat_app {cf Σ Γ ind u} [args na A B s a].
Arguments iat_cumul {cf Σ Γ ind u} [args A B s].

(** The whole typing side, in one induction: the three rules that survive
    [ind_clash] are exactly the three constructors above. *)
Lemma typing_ind_app_type {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall ind u args, t = mkApps (tInd ind u) args -> ind_app_type Σ Γ ind u args T.
Proof.
  induction H; intros ind0 u0 sp Heq; try ind_clash.
  - (* type_App *)
    destruct (mkApps_tInd_eq_tApp (eq_sym Heq)) as [sp' [-> e]].
    refine (iat_app (IHtyping2 ind0 u0 sp' e) _ _); eassumption.
  - (* type_Ind *)
    cbn in Heq.
    destruct (mkApps_nisApp (eq_sym Heq) eq_refl) as [e' ->].
    noconf e'. eapply iat_decl; eassumption.
  - (* type_Cumul *)
    refine (iat_cumul (IHtyping1 ind0 u0 sp Heq) _ _); eassumption.
Qed.

(* ========================================================================== *)
(** * 2. [ind_spine_inversion]                                                *)
(* ========================================================================== *)

Section IndSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Reading the two easy facts off the family: [iat_decl] gives the instance
    (the declaration it produces is the given one by [declared_inductive_inj]),
    [iat_app] adds one typed argument, and [iat_cumul] changes neither. *)
Lemma ind_app_type_args {Γ ind u args T mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  ind_app_type Σ Γ ind u args T ->
  consistent_instance_ext Σ mdecl.(ind_universes) u
  × All (fun a => ∑ T, Σ ;;; Γ |- a : T) args.
Proof using wfΣ.
  intros decli h.
  induction h as [mdecl' idecl' wfΓ decli' cu
                 |args na A B s a h ih hprod ha
                 |args A B s h ih hB hc].
  - pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli) as decli_.
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli') as decli'_.
    destruct (declared_inductive_inj decli_ decli'_) as [<- <-].
    split; [exact cu|constructor].
  - destruct ih as [cu hall]. split; [exact cu|].
    apply All_app_inv; [exact hall|].
    constructor; [|constructor]. now exists A.
  - exact ih.
Qed.

(** The declaration the family started from, which [ind_app_type_args] needs
    as an input rather than produces. *)
Lemma ind_app_type_declared {Γ ind u args T} :
  ind_app_type Σ Γ ind u args T ->
  ∑ mdecl idecl, declared_inductive Σ ind mdecl idecl.
Proof using Type.
  induction 1 as [mdecl idecl wfΓ decli cu|args na A B s a h ih _ _
                 |args A B s h ih _ _].
  - exists mdecl, idecl. exact decli.
  - exact ih.
  - exact ih.
Qed.

(** Apply validity to the scrutinee type, then invert the resulting typing of
   the inductive application to recover instance consistency and typed
   arguments. *)
Theorem ind_spine_inversion (gv : validity_global Σ) :
  forall Γ (ind : inductive) univ args mdecl idecl w,
    declared_inductive Σ ind mdecl idecl ->
    Σ ;;; Γ |- w : mkApps (tInd ind univ) args ->
    consistent_instance_ext Σ mdecl.(ind_universes) univ
    × All (fun a => ∑ T, Σ ;;; Γ |- a : T) args.
Proof using wfΣ.
  intros Γ ind univ args mdecl idecl w decli hw.
  destruct (validity_mod gv hw) as (_ & s & hs & _).
  exact (ind_app_type_args decli (typing_ind_app_type hs ind univ args eq_refl)).
Qed.

End IndSpine.

(* Build a substitution for a smashed telescope from its arity spine,
   proceeding from the outermost binder. Definitions disappear by zeta;
   assumptions contribute the argument typings required by [subslet]. *)

Section Smash.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A telescope of definitions smashes to nothing. *)
Lemma smash_context_no_assumptions Δ :
  context_assumptions Δ = 0 -> smash_context [] Δ = [].
Proof using Type.
  intros h.
  assert (hl : #|smash_context [] Δ| = 0) by (rw smash_context_length /= h //).
  destruct (smash_context [] Δ); [reflexivity|discriminate hl].
Qed.

(** The main induction.  Nothing about inductives enters here: [Δ] is an
    arbitrary telescope and [B] an arbitrary codomain. *)
Lemma arity_spine_subslet {Γ} Δ {B args B'} :
  #|args| = context_assumptions Δ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ B) args B' ->
  subslet Σ Γ (List.rev args) (smash_context [] Δ).
Proof using Type.
  revert B args B'.
  induction Δ using ctx_length_rev_ind; intros B args B' hlen sp.
  - (* the telescope is exhausted, hence so is the spine *)
    cbn in hlen. destruct args as [|a args]; [constructor|discriminate hlen].
  - rename Γ0 into Δ. rename X into IH.
    rw it_mkProd_or_LetIn_app in sp.
    rw context_assumptions_app in hlen.
    destruct d as [na [b|] ty]; cbn in sp, hlen |- *.
    + (* a definition: [cumul_zeta] on the spine, gone from the smashing *)
      rw smash_context_app_def.
      rw Nat.add_0_r in hlen.
      depelim sp.
      * (* the spine stops here; then the whole telescope is definitions *)
        rw (smash_context_no_assumptions (subst_context [b] 0 Δ)); [len; lia|].
        constructor.
      * refine (IH (subst_context [b] 0 Δ) _ _ _ _ _ _); [len; lia|len; lia|].
        rw /subst1 subst_it_mkProd_or_LetIn in sp. exact sp.
    + (* an assumption: it is the outermost entry of the smashing *)
      rw smash_context_app_ass.
      destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen.
      depelim sp.
      cbn [List.rev].
      apply (subslet_app Σ Γ (List.rev args) [a] (smash_context [] Δ) [vass na ty]).
      * rw -(smash_context_subst []) subst_context_nil.
        refine (IH (subst_context [a] 0 Δ) _ _ _ _ _ _); [len; lia|len; lia|].
        rw /subst1 subst_it_mkProd_or_LetIn in sp. exact sp.
      * now apply subslet_ass_tip.
Qed.

End Smash.

(* Turn an inductive application's typing spine into the declaration's arity
   spine. The remaining issue is transporting applications across intervening
   [type_Cumul] steps; [telescope_chain_app] below supplies that step. *)
Definition ind_app_arity_spine {cf} (Σ : global_env_ext) : Type :=
  forall Γ (ind : inductive) u args T mdecl idecl,
    declared_inductive Σ ind mdecl idecl ->
    ind_app_type Σ Γ ind u args T ->
    ∑ T', arity_spine (Σ := Σ) Γ (idecl.(ind_type)@[u]) args T'.

(* Refuted interface, retained for
   [PCUICPiInjectivity.arity_spine_chain_app_absurd]. An arbitrary source may
   be a beta redex, which [arity_spine] cannot traverse. Use
   [telescope_chain_app], whose source is a telescope over a rigid codomain. *)
Definition arity_spine_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ T0 na A B s a,
    Chain Σ Γ T0 (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1, arity_spine (Σ := Σ) Γ T0 [a] T1 × Chain Σ Γ T1 (B {0 := a}).

(* Rigid codomains are sorts or applied inductives. This shape survives spine
   substitution and excludes a beta redex at the end of the telescope,
   allowing the shared application-chain invariant. *)
Definition rigid_concl (C : term) : Type :=
  (∑ ps, C = tSort ps) + (∑ ind u l, C = mkApps (tInd ind u) l).

Definition rigid_concl_sort ps : rigid_concl (tSort ps) :=
  inl (ps; eq_refl).

Definition rigid_concl_ind ind u l : rigid_concl (mkApps (tInd ind u) l) :=
  inr (ind; (u; (l; eq_refl))).

(** Apply an argument directly to a rigid telescope that is chain-related to a
   product, preserving a chain to the application's result. Product
   injectivity handles assumptions; zeta handles telescope definitions. *)
Definition telescope_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ C na A B s a,
    (rigid_concl C + (context_assumptions Δ <> 0)) ->
    Chain Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1, arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
          × Chain Σ Γ T1 (B {0 := a}).

(** PCUICTelescopeChain.v reduces this to THREE facts about the conversion
    relation alone, none of which mentions a telescope, a spine or a
    declaration: injectivity of [tProd] along a chain, that a rigid codomain
    does not chain-convert to a product, and that a [tLetIn] typed at a sort
    has its body sorted.  Everything else the statement asks for, the typings
    the two [arity_spine] binder constructors carry, the retyping of the
    argument at the domain the telescope presents, the substitution of the
    codomain relation and the [tLetIn] step, is discharged there. *)

(** The DECORATED form, and the one to prefer.  The two occurrences of [Chain]
    become [typed_cumul_path], so the sorting of every step's target travels
    with the relation instead of being recovered from it, which is what made
    the undecorated form consume the specification's endpoint-typing theorem.
    The decoration covers TARGETS only, so the telescope's own sorting is an
    extra premise; every caller has it, the telescope being the declared type
    the arguments are applied to.

    [PCUICTelescopeChain.telescope_chain_app_sorted_of] proves this with no
    endpoint typing and no normalization, from rigid-head no-confusion and the
    decorated product injectivity [TypedProductPathInjectivity].

    The RESULT is sorted too, which the undecorated form has no reason to say.
    A client that applies several arguments in a row feeds this statement its
    own previous result as the next telescope, so without that the next source
    sorting would have to be recovered from the path, and recovering anything
    about a path's SOURCE is exactly what endpoint typing is for. With it the
    statement propagates, and
    [PCUICConstructSpine.construct_app_arity_spine_sorted] walks a whole
    constructor application on it. *)
Definition telescope_chain_app_sorted {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ C na A B s0 s a,
    (rigid_concl C + (context_assumptions Δ <> 0)) ->
    Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : tSort s0 ->
    typed_cumul_path Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1 s1,
      arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
      × typed_cumul_path Σ Γ T1 (B {0 := a})
      × (Σ ;;; Γ |- T1 : tSort s1).

(** The environment-quantified form, written as the LIFT.  It is what validity
    costs once PCUICValidityFull.v runs its induction without threading
    [validity_global], and therefore what every client of validity in the
    development takes. *)
Definition telescope_chain_app_env {cf : checker_flags} : Type :=
  forall Σ : global_env_ext, wf Σ -> telescope_chain_app Σ.

Lemma mkApps_tInd_not_tProd {ind u l na A B} :
  mkApps (tInd ind u) l = tProd na A B -> False.
Proof.
  intros e. destruct (mkApps_nisApp e eq_refl) as [e' _]. discriminate e'.
Qed.

Lemma mkApps_tInd_not_tLetIn {ind u l na a A B} :
  mkApps (tInd ind u) l = tLetIn na a A B -> False.
Proof.
  intros e. destruct (mkApps_nisApp e eq_refl) as [e' _]. discriminate e'.
Qed.

Section ArityChain.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A spine grows at its end, which is the end [ind_app_type] grows at. *)
Lemma arity_spine_snoc {Γ T args T0 a T1} :
  arity_spine (Σ := Σ) Γ T args T0 ->
  arity_spine (Σ := Σ) Γ T0 [a] T1 ->
  arity_spine (Σ := Σ) Γ T (args ++ [a]) T1.
Proof using Type.
  intros sp. induction sp; intros sp1; cbn.
  - exact sp1.
  - econstructor; [eassumption|eassumption|]. now apply IHsp.
  - econstructor; [eassumption|eassumption|]. now apply IHsp.
Qed.

(** A spine over a type that is neither a product nor a let-in is empty. *)
Lemma arity_spine_nonbinder {Γ T args T0} (sp : arity_spine (Σ := Σ) Γ T args T0) :
  (forall na a A B, T = tLetIn na a A B -> False) ->
  (forall na A B, T = tProd na A B -> False) ->
  (args = []) × (T0 = T).
Proof using Type.
  induction sp; intros h1 h2.
  - split; reflexivity.
  - exfalso. now eapply h1.
  - exfalso. now eapply h2.
Qed.

Lemma rigid_concl_not_tProd {C} :
  rigid_concl C -> forall na A B, C = tProd na A B -> False.
Proof using Type.
  intros [[ps ->]|[ind [u [l ->]]]] na A B e; [discriminate e|].
  destruct (mkApps_nisApp e eq_refl) as [e' _]. discriminate e'.
Qed.

Lemma rigid_concl_not_tLetIn {C} :
  rigid_concl C -> forall na b A B, C = tLetIn na b A B -> False.
Proof using Type.
  intros [[ps ->]|[ind [u [l ->]]]] na b A B e; [discriminate e|].
  destruct (mkApps_nisApp e eq_refl) as [e' _]. discriminate e'.
Qed.

(** Rigidity survives the substitutions a spine performs: a sort has no
    subterms and an inductive application keeps its head. *)
Lemma rigid_concl_subst {C} : rigid_concl C -> forall s k, rigid_concl (subst s k C).
Proof using Type.
  intros [[ps ->]|[ind [u [l ->]]]] s k; cbn.
  - exact (rigid_concl_sort ps).
  - rw subst_mkApps. cbn. exact (rigid_concl_ind ind u _).
Qed.

(** Where a spine down a telescope lands, for any codomain that is neither a
    binder nor destroyed by the substitutions the spine performs: at a
    telescope over such a codomain again.  This is why [telescope_chain_app]
    does not have to say so itself, and it is the abstract form of
    [PCUICConstructSpine.arity_spine_ind_concl], which says the same for an
    inductive codomain and counts the spines as well. *)
Lemma arity_spine_concl_pred {Γ} (P : term -> Type)
  (hPprod : forall C, P C -> forall na A B, C = tProd na A B -> False)
  (hPlet : forall C, P C -> forall na b A B, C = tLetIn na b A B -> False)
  (hPsubst : forall C, P C -> forall s k, P (subst s k C))
  Δ {C args T0} :
  P C ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) args T0 ->
  ∑ Δ' C', P C' × (T0 = it_mkProd_or_LetIn Δ' C').
Proof using Type.
  revert C args T0.
  induction Δ using ctx_length_rev_ind; intros C args T0 pc sp.
  - (* the telescope is exhausted, hence so is the spine *)
    cbn in sp.
    destruct (arity_spine_nonbinder sp
                (fun na b A B e => hPlet C pc na b A B e)
                (fun na A B e => hPprod C pc na A B e)) as [_ ->].
    exists [], C. split; [exact pc|reflexivity].
  - rename Γ0 into Δ. rename X into IH.
    rw it_mkProd_or_LetIn_app in sp.
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + (* a definition *)
      depelim sp.
      * exists (Δ ++ [vdef na b ty]), C.
        rw it_mkProd_or_LetIn_app /=. split; [exact pc|reflexivity].
      * rw /subst1 subst_it_mkProd_or_LetIn in sp.
        exact (IH (subst_context [b] 0 Δ) ltac:(len; lia) _ _ _
                 (hPsubst C pc _ _) sp).
    + (* an assumption *)
      depelim sp.
      * exists (Δ ++ [vass na ty]), C.
        rw it_mkProd_or_LetIn_app /=. split; [exact pc|reflexivity].
      * rw /subst1 subst_it_mkProd_or_LetIn in sp.
        exact (IH (subst_context [hd] 0 Δ) ltac:(len; lia) _ _ _
                 (hPsubst C pc _ _) sp).
Qed.

(** The instance the induction below needs: rigidity is preserved. *)
Lemma arity_spine_rigid {Γ} Δ {C args T0} :
  rigid_concl C ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) args T0 ->
  ∑ Δ' C', rigid_concl C' × (T0 = it_mkProd_or_LetIn Δ' C').
Proof using Type.
  refine (arity_spine_concl_pred rigid_concl _ _ _ Δ).
  - intros C0 rc. exact (rigid_concl_not_tProd rc).
  - intros C0 rc. exact (rigid_concl_not_tLetIn rc).
  - intros C0 rc. exact (rigid_concl_subst rc).
Qed.

(** The sharper instance for an ARITY: a spine down a telescope over a sort
    lands at a telescope over the SAME sort, substitution having nothing to do
    to a sort.  PCUICPiInjectivity.v uses it to recover, from
    [telescope_chain_app], the shape-preserving form [arity_chain_app] whose
    content it analyses. *)
Lemma arity_spine_sort {Γ} Δ {ps args T0} :
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) args T0 ->
  ∑ Δ', T0 = it_mkProd_or_LetIn Δ' (tSort ps).
Proof using Type.
  intros sp.
  unshelve refine (let r := arity_spine_concl_pred (fun C => C = tSort ps)
                             _ _ _ Δ (C := tSort ps) eq_refl sp in _).
  - intros C0 -> na A B e. discriminate e.
  - intros C0 -> na b A B e. discriminate e.
  - intros C0 -> s k. reflexivity.
  - destruct r as (Δ' & C' & -> & ->). now exists Δ'.
Qed.

(** The declared arity of an inductive, instantiated, is a telescope over a
    sort: the base case of the induction below already has the shape the
    hypothesis wants.  Only [ind_arity_eq] of [on_declared_inductive] is
    used. *)
Lemma ind_type_arity {ind mdecl idecl u} :
  declared_inductive Σ ind mdecl idecl ->
  idecl.(ind_type)@[u]
  = it_mkProd_or_LetIn ((ind_params mdecl ,,, ind_indices idecl)@[u])
                       (tSort (idecl.(ind_sort)@[u])).
Proof using wfΣ.
  intros decli.
  destruct (on_declared_inductive decli) as [_ oib].
  rw oib.(ind_arity_eq).
  rewrite <- it_mkProd_or_LetIn_app.
  rw subst_instance_it_mkProd_or_LetIn. reflexivity.
Qed.

(** With it, the hypothesis of section 4a is the same three-case induction as
    before, with one step added: at [iat_app] the type the spine has arrived
    at is put back into the shape [telescope_chain_app] asks for, which
    [arity_spine_rigid] does from the spine itself. *)
(** The walk, with the CHAIN to the actual type kept.  [ind_app_arity_spine]
    below forgets it, which is all [ind_params_subslet_at] needs; what needs
    it is the relevance certificate [ind_relevance_certificate] of
    Conversion/PCUICWeakHead.v, which has to tell the sort the derivation
    ended at from the one the DECLARATION announces, and the chain is the only
    thing that relates the two. *)
Theorem ind_app_arity_spine_chain_from_telescope (h : telescope_chain_app Σ) :
  forall Γ (ind : inductive) u args T mdecl idecl,
    declared_inductive Σ ind mdecl idecl ->
    ind_app_type Σ Γ ind u args T ->
    ∑ T', arity_spine (Σ := Σ) Γ (idecl.(ind_type)@[u]) args T'
          × Chain Σ Γ T' T.
Proof using wfΣ.
  intros Γ ind u args T mdecl idecl decli hiat.
  pose proof (ind_type_arity (u := u) decli) as harity.
  (* the spine has been replayed over the declared arity, and the type the
     derivation is at is chain-connected to where it lands *)
  induction hiat as [mdecl' idecl' wfΓ decli' cu
                              |args na A B s a hiat ih hprod ha
                              |args A B s hiat ih hB hc].
  - pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli) as decli_.
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli') as decli'_.
    destruct (declared_inductive_inj decli_ decli'_) as [_ e]. subst.
    eexists. split; [constructor|constructor].
  - destruct ih as [T0 [sp ch]].
    pose proof sp as sp'. rw harity in sp'.
    destruct (arity_spine_rigid _ (rigid_concl_sort _) sp')
      as (Δ' & C' & rc & e0).
    subst T0.
    destruct (h Γ Δ' C' na A B s a (inl rc) ch hprod ha) as [T1 [sp1 ch1]].
    exists T1. split; [exact (arity_spine_snoc sp sp1)|exact ch1].
  - destruct ih as [T0 [sp ch]]. exists T0. split; [exact sp|].
    eapply chain_snoc; [exact ch|]. exists s. exact hc.
Qed.

Theorem ind_app_arity_spine_from_telescope :
  telescope_chain_app Σ -> ind_app_arity_spine Σ.
Proof using wfΣ.
  intros h Γ ind u args T mdecl idecl decli hiat.
  destruct (ind_app_arity_spine_chain_from_telescope h Γ ind u args T
              mdecl idecl decli hiat) as [T0 [sp _]].
  now exists T0.
Qed.

Lemma arity_spine_ind_concl {Γ} Δ {ind u l args T0} :
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) args T0 ->
  ∑ Δ' l',
    (T0 = it_mkProd_or_LetIn Δ' (mkApps (tInd ind u) l'))
    × (#|l'| = #|l|)
    × (context_assumptions Δ' + #|args| = context_assumptions Δ)%nat.
Proof using Type.
  revert l args T0.
  induction Δ using ctx_length_rev_ind; intros l args T0 sp.
  - (* the telescope is exhausted, hence so is the spine *)
    cbn in sp.
    destruct (arity_spine_nonbinder sp
                (fun na a A B e => mkApps_tInd_not_tLetIn e)
                (fun na A B e => mkApps_tInd_not_tProd e)) as [-> ->].
    exists [], l. cbn. refine (eq_refl, (eq_refl, eq_refl)).
  - rename Γ0 into Δ. rename X into IH.
    rw it_mkProd_or_LetIn_app in sp.
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + (* a definition *)
      depelim sp.
      * (* the spine stops here *)
        exists (Δ ++ [vdef na b ty]), l.
        rw it_mkProd_or_LetIn_app /=.
        refine (eq_refl, (eq_refl, _)). now rw Nat.add_0_r.
      * rw /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        destruct (IH (subst_context [b] 0 Δ) ltac:(len; lia) _ _ _ sp)
          as (Δ' & l' & -> & hlen & hass).
        exists Δ', l'. refine (eq_refl, (_, _)).
        -- rw hlen. now rw length_map.
        -- rw context_assumptions_app /=.
           rw context_assumptions_subst_context in hass. lia.
    + (* an assumption *)
      depelim sp.
      * exists (Δ ++ [vass na ty]), l.
        rw it_mkProd_or_LetIn_app /=.
        refine (eq_refl, (eq_refl, _)). now rw Nat.add_0_r.
      * rw /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        destruct (IH (subst_context [hd] 0 Δ) ltac:(len; lia) _ _ _ sp)
          as (Δ' & l' & -> & hlen & hass).
        exists Δ', l'. refine (eq_refl, (_, _)).
        -- rw hlen. now rw length_map.
        -- rw context_assumptions_app /=.
           rw context_assumptions_subst_context in hass. cbn. lia.
Qed.


End ArityChain.

Section IndParams.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Isolate the sorting of the scrutinee's type needed by parameter-spine
   inversion. Passing this local fact lets a validity induction use its own
   hypothesis without assuming the complete validity theorem. *)
Definition ind_app_isType : Type :=
  forall Γ (ind : inductive) u args c,
    Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
    ∑ s, Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s.

(** The primitive form, at ONE instance.  Not a restatement of
    [IndParamsStatement]: it carries a premise that statement does not, the
    sort of [c]'s type, and it is stated at an instance because that is how the
    [type_Proj] case of [typing_ind_env] can supply it.  That case hands over

      [P Σ Γ c (mkApps (tInd p.(proj_ind) u) args)]

    for the very [Γ], [u], [c] and [args] of its conclusion, so with [P] taken
    to be [isType] the induction hypothesis IS this premise, at exactly this
    instance and no other. *)
Theorem ind_params_subslet_at (hsp : ind_app_arity_spine Σ)
  {Γ} {ind : inductive} {mdecl idecl u c args} :
  declared_inductive Σ ind mdecl idecl ->
  Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
  (∑ s, Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s) ->
  #|args| = ind_npars mdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u
  × subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u]).
Proof using wfΣ.
  intros decli hc hsort hlen.
  destruct hsort as (s & hs).
  pose proof (typing_ind_app_type hs ind u args eq_refl) as hiat.
  split; [exact (fst (ind_app_type_args decli hiat))|].
  destruct (hsp Γ ind u args _ mdecl idecl decli hiat) as [T' sp].
  (* the arity of a declared inductive is a telescope of parameters over a
     telescope of indices over a sort *)
  pose proof (on_declared_inductive decli) as [onmind oib].
  rw oib.(ind_arity_eq) subst_instance_it_mkProd_or_LetIn in sp.
  refine (arity_spine_subslet _ _ sp).
  (* the parameters are exactly as many as the arguments *)
  rw context_assumptions_subst_instance (onNpars onmind). exact hlen.
Qed.

(** Its universal closure, under the sorting fact at every instance. *)
Theorem ind_params_subslet_of (h : ind_app_isType) (hsp : ind_app_arity_spine Σ) :
  @IndParamsStatement cf Σ.
Proof using wfΣ.
  intros Γ ind mdecl idecl u c args decli hc hlen.
  exact (ind_params_subslet_at hsp decli hc (h Γ ind u args c hc) hlen).
Qed.

(** The form the development has been using.  Validity supplies
    [ind_app_isType], so this is the composite; the point of the split above is
    that the composite is NOT what the [type_Proj] case of validity can use. *)
Theorem ind_params_subslet (gv : validity_global Σ) (hsp : ind_app_arity_spine Σ) :
  @IndParamsStatement cf Σ.
Proof using wfΣ.
  refine (ind_params_subslet_of _ hsp).
  intros Γ ind u args c hc.
  destruct (validity_mod gv hc) as (_ & s & hs & _).
  exists s. exact hs.
Qed.

End IndParams.
