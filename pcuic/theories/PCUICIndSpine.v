(* Distributed under the terms of the MIT license. *)

(** * Inversion of a typing at an applied inductive type.

    Two statements assumed elsewhere in the development are proved here:

    - [ind_spine_inversion], assumed as [hIndSpine] in
      Conversion/PCUICAlgoConvSound.v: the instance of a well typed
      [mkApps (tInd ind u) args] is consistent and each of its arguments is
      well typed.  It is PROVED, from validity and nothing else.

    - [ind_params_subslet], assumed as [hIndParams] in PCUICValidityProj.v:
      when the arguments are exactly the parameters they form, reversed, a
      substitution for the smashed parameter context.  It is proved from
      validity and ONE further hypothesis, [ind_app_arity_spine], stated in
      section 4 and discussed there.

    Both are stated verbatim as their assumption sites state them, so they
    plug straight in.  Upstream both come out of
    [PCUICInductives.isType_mkApps_Ind_inv], which rests on [PCUICSpine.v] and
    [PCUICArities.v]; neither file is in pcuic/_RocqProject.in on this branch.

    ** The four sections

    1. The types an inductive spine can have.  Only [type_Ind], [type_App] and
       [type_Cumul] can conclude at a subject of the form
       [mkApps (tInd ind u) args], and [typing_ind_app_type] reads that off a
       derivation once and for all, into the family [ind_app_type].  This is
       the device of section 2 of Conversion/PCUICTypeShape.v, for a head
       [tInd] instead of a head [tConstruct], and keeping the spine.  Nothing
       is assumed.

    2. [ind_spine_inversion], read off that family.  Validity is what turns
       the typing of a term into a typing of its type; it is parked behind
       [validity_global] on this branch, so it is an explicit argument.

    3. [arity_spine_subslet]: applying [args] to a telescope
       [it_mkProd_or_LetIn Delta B], with as many arguments as [Delta] has
       assumptions, makes [List.rev args] a substitution for
       [smash_context [] Delta].  Upstream this is
       [PCUICSpine.ctx_inst_spine_subst] followed by
       [PCUICSpine.spine_subst_smash]; here it is one induction on the
       telescope.  Nothing about inductives enters and nothing is assumed.
       [arity_spine] is the relation of PCUICValidityCase.v.

    4. [ind_params_subslet], assembled from 1, 3 and the [on_declared_inductive]
       invariants, plus the single hypothesis [ind_app_arity_spine]: that the
       [type_Cumul] steps of section 1 can be pushed out of the spine.  That
       hypothesis is not the residue either: section 4c proves it from
       [telescope_chain_app], which speaks of ONE application step, by
       carrying the [type_Cumul] steps in a conversion chain.  So the residue
       of the whole file is [telescope_chain_app], and it is injectivity of
       [tProd] for the typed conversion, the gap section 3 of
       Conversion/PCUICTypeShape.v parks as [ind_arity_upto_tProd_inv].

       The looser shape [arity_spine_chain_app] of section 4b, with an
       arbitrary source term, is REFUTABLE, by PCUICPiInjectivity.v: such a
       source may be a beta redex, and [arity_spine] cannot start at a redex.
       It is kept only as the subject of that refutation and nothing is proved
       from it.  [telescope_chain_app] avoids the refutation by restricting
       the source to a telescope over a RIGID codomain, a sort or an applied
       inductive, which is what the two clients (this file, and
       PCUICConstructSpine.v for a constructor's type) actually supply.

    Nothing is admitted and this file declares no axiom; through typing it
    inherits the branch's usual [guard_checking] axioms. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICValidity PCUICInduction
     PCUICValidityCase PCUICValidityProj PCUICValidityDecl
     PCUICClosed PCUICSortRelevance
     PCUICNormal PCUICOpenStatementsCore.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. The types an inductive spine can have                                *)
(*                                                                            *)
(*  The same device as section 2 of Conversion/PCUICTypeShape.v, for a head    *)
(*  [tInd] instead of a head [tConstruct], and keeping track of the spine.     *)
(*  Only three typing rules can conclude at a subject of the form              *)
(*  [mkApps (tInd ind u) args]: [type_Ind] (with [args = []]), [type_App]      *)
(*  (peeling the last argument off the spine) and [type_Cumul].                *)
(* ========================================================================== *)

(** The syntax needed to case on such a derivation. *)
Lemma mkApps_tInd_eq_tApp {ind u args t a} :
  mkApps (tInd ind u) args = tApp t a ->
  ∑ args', (args = args' ++ [a]) × (t = mkApps (tInd ind u) args').
Proof.
  induction args using rev_ind.
  - cbn. intros e. discriminate e.
  - intros e. rewrite mkApps_app in e. cbn in e. noconf e.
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
    @cumulSpec0 _ typing Σ Γ Cumul A B (tSort s) ->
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

(** [ind_spine_inversion] of Conversion/PCUICAlgoConvSound.v, verbatim (the
    definition there is exactly this [forall], so this plugs straight into
    [hIndSpine] as [ind_spine_inversion gv]).

    The only thing it needs beyond section 1 is validity, to turn the typing
    of [w] into a typing of its type; validity is parked behind
    [validity_global] on this branch, so it is taken as an argument here
    rather than assumed. *)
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

(* ========================================================================== *)
(** * 3. From a spine over a telescope to a substitution for its smashing     *)
(*                                                                            *)
(*  Upstream this is [PCUICSpine.ctx_inst_spine_subst] followed by             *)
(*  [PCUICSpine.spine_subst_smash].  Neither the intermediate [spine_subst]    *)
(*  nor the [context_subst] it carries is needed for the statement wanted      *)
(*  here, so the two are collapsed into a single induction on the telescope,   *)
(*  from the OUTERMOST binder in (the last entry of the context list).  The    *)
(*  three steps are:                                                          *)
(*                                                                            *)
(*    a definition, [smash_context_app_def]: the binder disappears from the    *)
(*    smashing, and the spine steps over it by [arity_spine_def] (zeta);       *)
(*                                                                            *)
(*    an assumption, [smash_context_app_ass]: the binder survives as the       *)
(*    outermost entry of the smashing, and [arity_spine_ass] supplies exactly  *)
(*    the typing of the argument that [subslet] wants there;                   *)
(*                                                                            *)
(*    the empty telescope, where the length premise forces the spine to be     *)
(*    exhausted as well.                                                       *)
(*                                                                            *)
(*  [arity_spine] is the relation of PCUICValidityCase.v.                      *)
(* ========================================================================== *)

Section Smash.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A telescope of definitions smashes to nothing. *)
Lemma smash_context_no_assumptions Δ :
  context_assumptions Δ = 0 -> smash_context [] Δ = [].
Proof using Type.
  intros h.
  assert (hl : #|smash_context [] Δ| = 0) by (rewrite smash_context_length /= h //).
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
    rewrite it_mkProd_or_LetIn_app in sp.
    rewrite context_assumptions_app in hlen.
    destruct d as [na [b|] ty]; cbn in sp, hlen |- *.
    + (* a definition: [cumul_zeta] on the spine, gone from the smashing *)
      rewrite smash_context_app_def.
      rewrite Nat.add_0_r in hlen.
      depelim sp.
      * (* the spine stops here; then the whole telescope is definitions *)
        rewrite (smash_context_no_assumptions (subst_context [b] 0 Δ)); [len; lia|].
        constructor.
      * refine (IH (subst_context [b] 0 Δ) _ _ _ _ _ _); [len; lia|len; lia|].
        rewrite /subst1 subst_it_mkProd_or_LetIn in sp. exact sp.
    + (* an assumption: it is the outermost entry of the smashing *)
      rewrite smash_context_app_ass.
      destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen.
      depelim sp.
      cbn [List.rev].
      apply (subslet_app Σ Γ (List.rev args) [a] (smash_context [] Δ) [vass na ty]).
      * rewrite -(smash_context_subst []) subst_context_nil.
        refine (IH (subst_context [a] 0 Δ) _ _ _ _ _ _); [len; lia|len; lia|].
        rewrite /subst1 subst_it_mkProd_or_LetIn in sp. exact sp.
      * now apply subslet_ass_tip.
Qed.

End Smash.

(* ========================================================================== *)
(** * 4. [ind_params_subslet]                                                 *)
(* ========================================================================== *)

(** What is NOT proved here, and the only thing that is not.

    Section 1 turns the typing of an inductive application into the family
    [ind_app_type]: a base [type_Ind], a [type_App] step per argument, and
    [type_Cumul] steps interleaved anywhere.  Section 3 consumes an
    [arity_spine], which is the same data with the [type_Cumul] steps GONE:
    each argument is typed at the domain the declaration prescribes, and the
    only conversion left is the zeta step of [arity_spine_def], which is what
    a let-in of the telescope needs.

    Moving from the first to the second is exactly the inversion of the
    [type_Cumul] steps, upstream's [typing_spine] inversion
    ([PCUICSpine.typing_spine_strengthen], and the [ws_cumul_pb_Prod_r_inv]
    it calls): a conversion out of a telescope over a sort into a [tProd]
    must expose the same binder, up to conversion on its domain.  That is
    injectivity of [tProd] for the typed conversion, the same gap section 3
    of Conversion/PCUICTypeShape.v parks as [ind_arity_upto_tProd_inv];
    upstream reaches it through confluence of the untyped reduction, and none
    of the files that establish it survives on this branch.

    It is taken as a hypothesis here, as [ind_app_arity_spine], and section 4b
    reduces it further, to one application step.  Note that it says nothing
    about parameters, lengths or smashed contexts: those are section 3 and the
    assembly below.  It also does not mention the type the spine ends at,
    since no use of it does. *)
Definition ind_app_arity_spine {cf} (Σ : global_env_ext) : Type :=
  forall Γ (ind : inductive) u args T mdecl idecl,
    declared_inductive Σ ind mdecl idecl ->
    ind_app_type Σ Γ ind u args T ->
    ∑ T', arity_spine (Σ := Σ) Γ (idecl.(ind_type)@[u]) args T'.

(* ========================================================================== *)
(** * 4b. What that hypothesis reduces to                                     *)
(*                                                                            *)
(*  [ind_app_arity_spine] is not left as the residue: all of it except one     *)
(*  local statement about the conversion relation is proved below.  The        *)
(*  invariant that carries the [type_Cumul] steps of section 1 is the same     *)
(*  device as [ind_arity_upto] in Conversion/PCUICTypeShape.v: not a syntactic *)
(*  shape, which [cumul_beta] read backwards would destroy, but that shape up  *)
(*  to the conversion chains [Chain] of Conversion/PCUICSortRelevance.v, which *)
(*  compose at unrelated type indices, exactly as [iat_cumul] needs.           *)
(* ========================================================================== *)

(** REFUTED.  DO NOT ASSUME THIS AGAIN, AND DO NOT PROVE ANYTHING FROM IT.

    [PCUICPiInjectivity.arity_spine_chain_app_absurd] refutes it outright, for
    every global environment and with no hypothesis at all: the source [T0] is
    universally quantified, so it may be a BETA REDEX whose contractum is the
    product, and [arity_spine] cannot start at a redex, none of its three
    constructors having an application as its subject, while a one-step
    conversion chain reaches the product by [cumul_beta].

    It is kept only because that refutation has to name something.  What this
    file assumes instead is [telescope_chain_app] of section 4c, whose source
    is a telescope over a RIGID codomain and so is never a redex. *)
Definition arity_spine_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ T0 na A B s a,
    Chain Σ Γ T0 (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1, arity_spine (Σ := Σ) Γ T0 [a] T1 × Chain Σ Γ T1 (B {0 := a}).

(* ========================================================================== *)
(** * 4c. The repaired hypothesis: one application step down a telescope      *)
(*                                                                            *)
(*  The source of the chain is not an arbitrary term but the type the spine    *)
(*  has ARRIVED at, and every spine in this development starts at a telescope  *)
(*  whose codomain is one of exactly two shapes: the sort a declared           *)
(*  inductive's arity ends at (this file), and the applied inductive a         *)
(*  constructor's type ends at (PCUICConstructSpine.v).  Both are stable       *)
(*  under the substitutions the spine performs, so the shape is an invariant   *)
(*  of the induction rather than an accident of its base case, and neither is  *)
(*  an application whose head is a [tLambda], which is what the refutation of  *)
(*  section 4b exploits.                                                       *)
(*                                                                            *)
(*  So the two clients share ONE hypothesis, parameterised by that codomain.   *)
(*  Its conclusion does not have to preserve the shape: [arity_spine_rigid]    *)
(*  below recovers it from the spine itself, at every step.                    *)
(* ========================================================================== *)

(** The codomains a telescope may have here: a sort, or an applied inductive.
    Both are rigid in the sense that matters, namely that a telescope over one
    of them is a [tProd], a [tLetIn], a [tInd] or an application headed by a
    [tInd], and never a redex. *)
Definition rigid_concl (C : term) : Type :=
  (∑ ps, C = tSort ps) + (∑ ind u l, C = mkApps (tInd ind u) l).

Definition rigid_concl_sort ps : rigid_concl (tSort ps) :=
  inl (ps; eq_refl).

Definition rigid_concl_ind ind u l : rigid_concl (mkApps (tInd ind u) l) :=
  inr (ind; (u; (l; eq_refl))).

(** The one thing missing, in one application step: a type reached by the
    spine so far is chain-connected to the product [type_App] used, and the
    argument has to be applicable to that type directly, landing chain-
    connected to where [type_App] lands.  For a [tProd] on the nose this is
    [arity_spine_ass] and an empty chain; for a [tLetIn] it is
    [arity_spine_def] (zeta) followed by the same; in general it is
    injectivity of [tProd] for the typed conversion, which is what upstream
    gets from confluence of the untyped reduction
    ([PCUICSpine.typing_spine_strengthen] and [ws_cumul_pb_Prod_r_inv]) and
    what section 3 of Conversion/PCUICTypeShape.v parks as
    [ind_arity_upto_tProd_inv].  It mentions no constructor, no declaration,
    and no spine of length more than one; the codomain is the only thing it
    knows about the inductives at all.

    Its two degenerate instances, [Δ] empty at either codomain, are the two
    no-confusion facts "a sort does not chain-convert to a product" and "an
    applied inductive does not chain-convert to a product"; its one-binder
    instances are injectivity of [tProd] on both components, at either
    codomain.  Sections 4 and 4b of PCUICPiInjectivity.v check all of that, so
    that the restriction is known not to be a sideways trade, and
    [telescope_source_not_beta_redex] there checks that the refutation of
    [arity_spine_chain_app] does not reach this statement. *)
(** The TELESCOPE'S OWN TYPING is a premise, and it has to be: the conclusion
    BUILDS an [arity_spine], whose two stepping constructors each carry a
    typing at the binder they step through ([arity_spine_ass] the product's
    sort and the argument's type, [arity_spine_def] the definition's
    judgement), and those are binders of the telescope, not of the product
    the chain reaches.  Without this premise the ingredients the conclusion is
    made of are not among the inputs, and no strengthening of the injectivity
    it stands for supplies them; this is the same statement-shape defect
    sections 110 and 111 of TO_REVIEW.md record at [ct_app], [ar_app],
    [cs_app] and [cstep], and section 118 at this statement.

    Every consumer has it.  Both build the telescope from a DECLARATION,
    [ind_app_arity_spine_from_telescope] below from [ind_type_arity] and
    [PCUICConstructSpine.construct_app_arity_spine] from
    [type_of_constructor_shape], and [validity_Ind] and [validity_Construct]
    type those unconditionally.  The consumers that need only the SHAPE of
    where the step lands, and have no typing to hand, use the shape-only
    reading instead: [PCUICConstructSpine.ind_arity_upto_tProd_inv_of_inj].

    With it, the statement is no longer assumed anywhere:
    [PCUICConstructSpine.telescope_chain_app_of_inj] derives it from Property
    1 of Conversion/PCUICWhnfTypeShape.v and its reduction half. *)
Definition telescope_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ C na A B s a,
    rigid_concl C ->
    (∑ Ty, Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : Ty) ->
    Chain Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1, arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
          × Chain Σ Γ T1 (B {0 := a}).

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
  - rewrite subst_mkApps. cbn. exact (rigid_concl_ind ind u _).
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
    rewrite it_mkProd_or_LetIn_app in sp.
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + (* a definition *)
      depelim sp.
      * exists (Δ ++ [vdef na b ty]), C.
        rewrite it_mkProd_or_LetIn_app /=. split; [exact pc|reflexivity].
      * rewrite /subst1 subst_it_mkProd_or_LetIn in sp.
        exact (IH (subst_context [b] 0 Δ) ltac:(len; lia) _ _ _
                 (hPsubst C pc _ _) sp).
    + (* an assumption *)
      depelim sp.
      * exists (Δ ++ [vass na ty]), C.
        rewrite it_mkProd_or_LetIn_app /=. split; [exact pc|reflexivity].
      * rewrite /subst1 subst_it_mkProd_or_LetIn in sp.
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

(** A spine that starts at a TYPE ends at one.  Each stepping constructor
    already carries the typing of the binder it steps through, so only the
    empty spine needs the hypothesis; the two steps substitute, by
    [substitution_let] and [substitution0] of PCUICSubstitution.v.  This is
    what lets the induction below thread the premise [telescope_chain_app]
    now asks for: the type the spine has ARRIVED at is typed because the
    declared arity it started from is. *)
Lemma arity_spine_welltyped {Γ T args T0} :
  arity_spine (Σ := Σ) Γ T args T0 ->
  (∑ Ty, Σ ;;; Γ |- T : Ty) -> ∑ Ty, Σ ;;; Γ |- T0 : Ty.
Proof using wfΣ.
  induction 1 as [T|na a A B B' tl s hj hB sp ih
                   |na A B B' hd tl s hprod hhd sp ih]; intros hT.
  - exact hT.
  - apply ih. exists (tSort s). exact (substitution_let (T := tSort s) hB).
  - apply ih. destruct (inversion_Prod_codom hprod) as [s2 hB].
    exists (tSort s2). exact (substitution0 (T := tSort s2) hB hhd).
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
  rewrite oib.(ind_arity_eq).
  rewrite <- it_mkProd_or_LetIn_app.
  rewrite subst_instance_it_mkProd_or_LetIn. reflexivity.
Qed.

(** With it, the hypothesis of section 4a is the same three-case induction as
    before, with one step added: at [iat_app] the type the spine has arrived
    at is put back into the shape [telescope_chain_app] asks for, which
    [arity_spine_rigid] does from the spine itself. *)
Theorem ind_app_arity_spine_from_telescope :
  telescope_chain_app Σ -> ind_app_arity_spine Σ.
Proof using wfΣ.
  intros h Γ ind u args T mdecl idecl decli hiat.
  pose proof (ind_type_arity (u := u) decli) as harity.
  (* the invariant: the spine has been replayed over the declared arity, and
     the type the derivation is at is chain-connected to where it lands *)
  (* the invariant also carries a typing of that type, which is what the
     hypothesis now asks for: the base case has it from [validity_Ind], and
     each step keeps it by [arity_spine_welltyped] *)
  assert (inv : ∑ T0, arity_spine (Σ := Σ) Γ (idecl.(ind_type)@[u]) args T0
                      × Chain Σ Γ T0 T × (∑ Ty, Σ ;;; Γ |- T0 : Ty)).
  { induction hiat as [mdecl' idecl' wfΓ decli' cu
                                |args na A B s a hiat ih hprod ha
                                |args A B s hiat ih hB hc].
    - pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli) as decli_.
      pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli') as decli'_.
      destruct (declared_inductive_inj decli_ decli'_) as [_ e]. subst.
      eexists. split; [constructor|].
      split; [constructor|].
      destruct (validity_Ind wfΓ decli' cu) as (_ & s0 & hs0 & _).
      exists (tSort s0). exact hs0.
    - destruct ih as [T0 [sp [ch hT0]]].
      pose proof sp as sp'. rewrite harity in sp'.
      destruct (arity_spine_rigid _ (rigid_concl_sort _) sp')
        as (Δ' & C' & rc & e0).
      subst T0.
      destruct (h Γ Δ' C' na A B s a rc hT0 ch hprod ha) as [T1 [sp1 ch1]].
      exists T1. split; [exact (arity_spine_snoc sp sp1)|].
      split; [exact ch1|exact (arity_spine_welltyped sp1 hT0)].
    - destruct ih as [T0 [sp [ch hT0]]]. exists T0. split; [exact sp|].
      split; [|exact hT0].
      eapply chain_snoc; [exact ch|]. exists (tSort s). exact hc. }
  destruct inv as [T0 [sp _]]. now exists T0.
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
    rewrite it_mkProd_or_LetIn_app in sp.
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + (* a definition *)
      depelim sp.
      * (* the spine stops here *)
        exists (Δ ++ [vdef na b ty]), l.
        rewrite it_mkProd_or_LetIn_app /=.
        refine (eq_refl, (eq_refl, _)). now rewrite Nat.add_0_r.
      * rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        destruct (IH (subst_context [b] 0 Δ) ltac:(len; lia) _ _ _ sp)
          as (Δ' & l' & -> & hlen & hass).
        exists Δ', l'. refine (eq_refl, (_, _)).
        -- rewrite hlen. now rewrite length_map.
        -- rewrite context_assumptions_app /=.
           rewrite context_assumptions_subst_context in hass. lia.
    + (* an assumption *)
      depelim sp.
      * exists (Δ ++ [vass na ty]), l.
        rewrite it_mkProd_or_LetIn_app /=.
        refine (eq_refl, (eq_refl, _)). now rewrite Nat.add_0_r.
      * rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        destruct (IH (subst_context [hd] 0 Δ) ltac:(len; lia) _ _ _ sp)
          as (Δ' & l' & -> & hlen & hass).
        exists Δ', l'. refine (eq_refl, (_, _)).
        -- rewrite hlen. now rewrite length_map.
        -- rewrite context_assumptions_app /=.
           rewrite context_assumptions_subst_context in hass. cbn. lia.
Qed.


End ArityChain.

Section IndParams.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [hIndParams] of PCUICValidityProj.v, verbatim (so this plugs straight in
    as [ind_params_subslet gv hsp]).  Upstream calls it
    [PCUICInductives.isType_mkApps_Ind_inv], phrased there over [isType] of
    the inductive application rather than over a typing at it.

    Beyond the hypothesis just described, the only thing used is validity,
    to get from the typing of [c] to a typing of its type; it is parked
    behind [validity_global] on this branch, so it is an argument here. *)
(** Everything [validity_global] is used for below, and no more: the type of
    the subject has a sort.  It is separated out because the packaging matters
    for circularity.  [validity_global] is what PCUICValidityFull.v is PROVING
    when it reaches the [type_Proj] case, so a proof of [IndParamsStatement]
    that asks for validity outright cannot be used there.  This one asks only
    for the sort of [c]'s type, and [c] is a STRICT SUBTERM of the [tProj]
    whose case needs it, so an induction proving validity has it from its own
    induction hypothesis.  The circularity is in the packaging, not in the
    argument. *)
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
  rewrite oib.(ind_arity_eq) subst_instance_it_mkProd_or_LetIn in sp.
  refine (arity_spine_subslet _ _ sp).
  (* the parameters are exactly as many as the arguments *)
  rewrite context_assumptions_subst_instance (onNpars onmind). exact hlen.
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

(* ========================================================================== *)
(** * 6. The statement is DERIVED, from Property 1 and one let-in inversion   *)
(*                                                                            *)
(*  [telescope_chain_app] is no longer assumed anywhere.  It is proved below   *)
(*  from [ChainTypeConstructorsInj] of PCUICOpenStatementsCore.v, which is     *)
(*  Property 1 of Lennon-Bertrand, FSCD 2025, and from nothing else.  Section  *)
(*  122 of TO_REVIEW.md records how the let-in of a telescope, which needs its *)
(*  body typed at a SORT and gets it at an arbitrary type, stopped costing      *)
(*  anything: the failure is confined to a telescope with no assumption at     *)
(*  all, and such a telescope never chain-converts to a product.               *)
(*                                                                            *)
(*  It is in THIS FILE, and not next to the rest of Property 1's consequences *)
(*  in PCUICConstructSpine.v, because the first consumer of                   *)
(*  [telescope_chain_app_env] is PCUICValidityFull.v, and the derivation has   *)
(*  to be upstream of it for the consumers to wire it in.  Section 120 of      *)
(*  TO_REVIEW.md records that move.                                           *)
(*                                                                            *)
(*  The reduction half of Property 1 is NOT used: the induction peels the      *)
(*  telescope's outermost declaration, so the source is a product or a let-in  *)
(*  on the nose at every step and never has to be reduced.                    *)
(* ========================================================================== *)

(** A rigid telescope that has a type EITHER has a sort type or has no
    assumption at all.  The disjunction is the point: [arity_spine_def] wants
    the let's body typed at a SORT, [type_LetIn] gives it at an arbitrary type,
    and reading one off the other is not available (section 122 of
    TO_REVIEW.md).  What IS available is
    that the failure is confined to an all-definitions telescope, and such a
    telescope never chain-converts to a product, which
    [no_chain_all_def_telescope] below shows without any sorting at all.

    The two cases that do not recurse carry the whole argument.  An ASSUMPTION
    outermost makes the telescope a [tProd], and [inversion_Prod_sorted] sorts
    a product whatever type it was given.  The EMPTY telescope is the right
    disjunct outright, with no typing used.  Only a DEFINITION outermost
    recurses, and there [type_LetIn_sort] puts the let back together once the
    body is sorted. *)
Lemma rigid_telescope_sorted {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} Δ {Γ C T} :
  rigid_concl C ->
  Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : T ->
  (∑ s, Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : tSort s)
  + (context_assumptions Δ = 0).
Proof.
  revert Γ C T.
  induction Δ using ctx_length_rev_ind; intros Γ' C T rc h.
  - right. reflexivity.
  - rename Γ into Δ. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in h |- *.
    destruct d as [nd [bd|] td]; cbn in h |- *.
    + (* a definition: recurse under the binder, then [type_LetIn_sort] *)
      pose proof (inversion_LetIn_judge h) as hj.
      destruct (inversion_LetIn_body h) as [Dty hD].
      destruct (IH Δ ltac:(len; lia) _ _ _ rc hD) as [[s1 hs1]|hass].
      * left. exists s1. exact (type_LetIn_sort hj hs1).
      * right. rewrite context_assumptions_app. cbn. lia.
    + (* an assumption: a product, and a product that has a type has a sort *)
      left. exact (inversion_Prod_sorted h).
Qed.

Section TelescopeOfInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hinj : ChainTypeConstructorsInj Σ).

(** Both rigid codomains are weak head normal forms, which is what makes the
    head view applicable at the end of a telescope. *)
Lemma whnf_rigid_concl {Γ C} : rigid_concl C -> whnf Σ Γ C.
Proof using Type.
  intros [[ps ->]|[ind [u [l ->]]]]; [apply whnf_tSort|apply whnf_tInd].
Qed.

(** The empty telescope, refuted: the head view's off diagonal.  This is the
    pair of no-confusion facts PCUICPiInjectivity.v measures as
    [arity_chain_app_sort_not_prod] and [telescope_chain_app_ind_not_prod],
    now proved rather than read off the hypothesis. *)
Lemma rigid_concl_no_chain_tProd {Γ C na A B} :
  rigid_concl C -> Chain Σ Γ C (tProd na A B) -> False.
Proof using wfΣ hinj.
  intros rc ch.
  destruct (hinj Γ C (tProd na A B) (whnf_rigid_concl rc)
              (whnf_tProd _ _ _ _ _) ch)
    as [[[hs | hp] | hi] | [_ w']].
  - destruct hs as (s0 & s0' & _ & e1 & _). discriminate e1.
  - destruct hp as (na1 & na2 & A1 & A2 & B1 & B2 & s1 & s2 & e1 & _).
    destruct rc as [[ps ->]|[ind [u [l ->]]]]; [discriminate e1|].
    exact (mkApps_tInd_not_tProd e1).
  - destruct hi as (i & v & v' & args & args' & _ & e1 & _).
    exact (mkApps_tInd_not_tProd (eq_sym e1)).
  - exact (whne_tProd_False w').
Qed.

(** One application step, at a source that IS a product: the head view's
    product case, cashed into the two things the step needs.  The argument is
    retyped at the source's own domain along the contravariant component,
    which is where [cumul_Prod]'s own premise [j_vass_s] is used: it pins the
    domain at the sort the comparison is indexed by, and [type_Cumul] asks for
    both at one sort.  The codomain component is then substituted by
    [substitution_cumulSpec0_0]. *)
Lemma chain_tProd_step {Γ na0 A0 D na A B a} :
  Chain Σ Γ (tProd na0 A0 D) (tProd na A B) ->
  Σ ;;; Γ |- a : A ->
  (Σ ;;; Γ |- a : A0) × Chain Σ Γ (D {0 := a}) (B {0 := a}).
Proof using wfΣ hinj.
  intros ch ha.
  destruct (hinj Γ _ _ (whnf_tProd _ _ _ _ _) (whnf_tProd _ _ _ _ _) ch)
    as [[[hs | hp] | hi] | [w _]].
  - exfalso. destruct hs as (s0 & s0' & e1 & _). discriminate e1.
  - destruct hp
      as (na1 & na2 & A1 & A2 & B1 & B2 & s1 & s2 & e1 & e2 & _ & hdom & hcod & hj).
    noconf e1. noconf e2.
    assert (hA0 : Σ ;;; Γ |- A0 : tSort s1).
    { destruct hj as (_ & s' & hs & e & _). cbn in e. subst s'. exact hs. }
    assert (haA0 : Σ ;;; Γ |- a : A0).
    { eapply type_Cumul; [exact ha|exact hA0|].
      exact (cumul_Sym typing Σ Γ Cumul _ _ _
               (cumul_Sym typing Σ Γ Conv _ _ _ hdom)). }
    split; [exact haA0|].
    pose proof (typing_wf_local ha) as wfΓ.
    assert (wfΓ' : wf_local Σ (Γ ,, vass na0 A0)).
    { exact (All_local_env_snoc (decl := vass na0 A0) wfΓ
               (lift_sorting_forget_univ hj)). }
    eapply chain_cons; [|apply chain_nil].
    exists (tSort s2).
    exact (substitution_cumulSpec0_0 (subslet_ass_tip haA0) wfΓ' hcod).
  - exfalso. destruct hi as (i & v & v' & args & args' & e1 & _).
    exact (mkApps_tInd_not_tProd (eq_sym e1)).
  - exact (False_rect _ (whne_tProd_False w)).
Qed.

(** The SPINE reading.  The induction peels the telescope's outermost
    declaration: a definition zeta-steps and recurses, an assumption is the
    application step itself, and the empty telescope is refuted. *)

(** The all-definitions case, refuted with no sorting anywhere: zeta-step the
    chain forward declaration by declaration, which [cumul_zeta] does from the
    let's own judgement and ANY typing of its body, and the empty telescope at
    the end is the head view's off diagonal.  This is why
    [rigid_telescope_sorted]'s right disjunct is harmless. *)
Lemma no_chain_all_def_telescope Δ {Γ C na A B} :
  rigid_concl C -> context_assumptions Δ = 0 ->
  (∑ Ty, Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : Ty) ->
  Chain Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) -> False.
Proof using wfΣ hinj.
  revert Γ C na A B.
  induction Δ using ctx_length_rev_ind; intros Γ' C na A B rc hass hT ch.
  - cbn in ch. exact (rigid_concl_no_chain_tProd rc ch).
  - rename Γ into Δ. rename H into IH.
    destruct hT as [Ty hTy].
    rewrite it_mkProd_or_LetIn_app in hTy, ch.
    rewrite context_assumptions_app in hass.
    destruct d as [nd [bd|] td]; cbn in hTy, ch, hass.
    + pose proof (inversion_LetIn_judge hTy) as hj.
      destruct (inversion_LetIn_body hTy) as [Dty hD].
      assert (chz : Chain Σ Γ' ((it_mkProd_or_LetIn Δ C) {0 := bd}) (tProd na A B)).
      { eapply chain_cons; [|exact ch]. exists (Dty {0 := bd}).
        exact (cumul_Sym typing Σ Γ' Cumul _ _ _
                 (cumul_zeta typing Σ Γ' Conv nd td _ bd Dty hj hD)). }
      assert (hTz : ∑ Ty', Σ ;;; Γ' |- (it_mkProd_or_LetIn Δ C) {0 := bd} : Ty')
        by (exists (Dty {0 := bd}); exact (substitution_let hD)).
      unfold subst1 in chz, hTz.
      rewrite subst_it_mkProd_or_LetIn Nat.add_0_r in chz.
      rewrite subst_it_mkProd_or_LetIn Nat.add_0_r in hTz.
      refine (IH (subst_context [bd] 0 Δ) ltac:(len; lia) _ _ na A B
                 (rigid_concl_subst rc [bd] #|Δ|) _ hTz chz).
      rewrite context_assumptions_subst_context. lia.
    + exfalso. cbn in hass. lia.
Qed.

Lemma telescope_chain_app_aux {Γ} Δ {C na A B s a} :
  rigid_concl C ->
  (∑ Ty, Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : Ty) ->
  Chain Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) ->
  Σ ;;; Γ |- tProd na A B : tSort s ->
  Σ ;;; Γ |- a : A ->
  ∑ T1, arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
        × Chain Σ Γ T1 (B {0 := a}).
Proof using wfΣ hinj.
  revert C na A B s a.
  induction Δ using ctx_length_rev_ind; intros C na A B s a rc hT ch hprod ha.
  - cbn in ch |- *. exact (False_rect _ (rigid_concl_no_chain_tProd rc ch)).
  - rename Γ0 into Δ. rename X into IH.
    destruct hT as [Ty hTy].
    pose proof ch as ch0. pose proof hTy as hTy0.
    rewrite it_mkProd_or_LetIn_app in ch, hTy.
    rewrite it_mkProd_or_LetIn_app.
    destruct d as [nd [bd|] td]; cbn in ch, hTy |- *.
    + (* a DEFINITION outermost.  [type_LetIn] gives the body a type and not a
         sort, and [arity_spine_def] wants a sort, so ask
         [rigid_telescope_sorted] which of its two answers holds of the body. *)
      pose proof (inversion_LetIn_judge hTy) as hj.
      destruct (inversion_LetIn_body hTy) as [Dty hD].
      destruct (rigid_telescope_sorted (wfΣ := wfΣ) Δ rc hD) as [[s1 hs1]|hass].
      * (* sorted: peel the let with [arity_spine_def] and recurse *)
        assert (chz : Chain Σ Γ ((it_mkProd_or_LetIn Δ C) {0 := bd}) (tProd na A B)).
        { eapply chain_cons; [|exact ch]. exists ((tSort s1) {0 := bd}).
          exact (cumul_Sym typing Σ Γ Cumul _ _ _
                   (cumul_zeta typing Σ Γ Conv nd td _ bd (tSort s1) hj hs1)). }
        assert (hTz : ∑ Ty', Σ ;;; Γ |- (it_mkProd_or_LetIn Δ C) {0 := bd} : Ty')
          by (exists (tSort s1); exact (substitution_let (T := tSort s1) hs1)).
        unfold subst1 in chz, hTz.
        rewrite subst_it_mkProd_or_LetIn Nat.add_0_r in chz.
        rewrite subst_it_mkProd_or_LetIn Nat.add_0_r in hTz.
        destruct (IH (subst_context [bd] 0 Δ) ltac:(len; lia) _ na A B s a
                     (rigid_concl_subst rc [bd] #|Δ|) hTz chz hprod ha)
          as [T1 [sp1 ch1]].
        exists T1. split; [|exact ch1].
        eapply arity_spine_def; [exact hj|exact hs1|].
        unfold subst1. rewrite subst_it_mkProd_or_LetIn Nat.add_0_r. exact sp1.
      * (* no assumption anywhere: the chain to a product is refuted, so there
           is nothing to build *)
        exfalso.
        refine (no_chain_all_def_telescope (Δ ++ [vdef nd bd td]) rc _
                  (Ty; hTy0) ch0).
        rewrite context_assumptions_app. cbn. lia.
    + (* an ASSUMPTION outermost: the telescope IS a product, and a product
         that has a type has a sort type, which is what the step needs *)
      destruct (inversion_Prod_sorted hTy) as [s0 hs0].
      destruct (chain_tProd_step ch ha) as [hatd ch1].
      exists ((it_mkProd_or_LetIn Δ C) {0 := a}). split; [|exact ch1].
      eapply arity_spine_ass; [exact hs0|exact hatd|constructor].
Qed.

Theorem telescope_chain_app_of_inj : telescope_chain_app Σ.
Proof using wfΣ hinj.
  intros Γ Δ C na A B s a rc hT ch hprod ha.
  exact (telescope_chain_app_aux Δ rc hT ch hprod ha).
Qed.


End TelescopeOfInj.

(** The lift, which is what the consumers of validity take. *)
Theorem telescope_chain_app_env_of_inj {cf : checker_flags}
  (hinj : @ChainTypeConstructorsInj_env cf) :
  @telescope_chain_app_env cf.
Proof.
  intros Σ wfΣ.
  exact (@telescope_chain_app_of_inj cf Σ wfΣ (hinj Σ wfΣ)).
Qed.
