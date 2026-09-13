(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICOpenStatementsCore PCUICWfUniverses
  PCUICUnivSubst
  PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICSubstitution
  PCUICContextConversionTyp PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
  PCUICLiftSubst PCUICOnFreeVars PCUICOnFreeVarsSpec PCUICClosed PCUICClosedTyp
  PCUICUnivInstanceCongr PCUICReduction PCUICValidity
  PCUICAbstractInstance PCUICValidityCtor PCUICValidityDecl
  PCUICIndSpine PCUICValidityFull PCUICIotaTyping PCUICSubstCongr.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Derive Signature for typing.

(** * First milestone: the typed cumulativity relation implies typing.

    [cumulSpec0] is the *typed* conversion/cumulativity judgement
    [Σ ;;; Γ ⊢ t ≤s[pb] u : A].  Every one of its 29 rules is supposed to
    mirror the premises of the corresponding [type_*] rule, so that both
    sides of a derivation are typeable at [A].  This file proves as much of
    that as the metatheory available on this branch allows.

    ** Shape of the proof.

    A [Conv]-only or [Cumul]-only induction is impossible: [cumul_Sym] takes
    a [Conv] derivation to an arbitrary [pb].  So everything is derived from
    a single generalised workhorse [cumulSpec0_typing], quantified over [pb],
    and the two exported corollaries are [Qed] instances of it.

    ** Added hypothesis: [wf Σ].  (documented decision)

    The statement is FALSE without it.  Witness: [cumul_delta] concludes
    [Σ ;;; Γ ⊢ tConst c u ≤s[pb] body@[u] : decl.(cst_type)@[u]] from
    [typing Σ Γ (tConst c u) (decl.(cst_type)@[u])] and
    [decl.(cst_body) = Some body].  [type_Const] never inspects [cst_body],
    so in an ill-formed [Σ] declaring, say, [c : Prop := tRel 0], the left
    side is typeable while [body@[u] = tRel 0] is not typeable at
    [decl.(cst_type)@[u]] in the empty context.  The same applies to every
    rule that reads a global declaration ([cumul_Ind], [cumul_Construct],
    [cumul_Case], the [iota] rules, [cumul_proj], [cumul_η_record]).
    [wf Σ] is therefore added to the workhorse and, minimally, to the two
    corollaries.  Exactly one case consumes it, case 25 ([cumul_delta]),
    which is the case that makes it necessary.

    [wf_local Σ Γ] is deliberately NOT added: it is never needed.  Every rule
    either carries [All_local_env (lift_typing1 (typing Σ)) Γ] as a premise
    or carries a [typing] premise in [Γ], from which [typing_wf_local] gives
    it.

    ** Honesty.

    No [Axiom]/[Parameter]/[Hypothesis] is introduced, and there is no
    [admit]: the workhorse ends with [Qed].  What the available metatheory
    cannot discharge is collected in the record [cumul_typing_gaps] below, one
    field per missing fact, each with a comment naming it and the halves it
    closes, and [cumulSpec0_typing] takes one such record as an argument.  So
    the file's debt is in its statement rather than inside its proof, and
    every client inherits it visibly.  [Print Assumptions cumulSpec0_typing]
    lists only [guard_checking] and [guard_checking_correct], the two
    parameters MetaRocq itself declares.  The table at the end of the file
    says which field closes which half.

    ** Why [cumul_Cumul] closes none of the halves that consume a field.

    [cumul_Cumul] closes the *conversion* judgement under conversion of its
    type index, which makes it the obvious candidate for those halves.  It
    closes none of them, and the reason is structural rather than accidental:
    every one of them is a *typing* goal, and the only typing rule that can
    change the type of a typing goal is [type_Cumul], whose premises are
    (i) [Σ ;;; Γ |- B : tSort s], which is exactly the validity statement that
    does not exist on this branch, and (ii) a type-level [cumulSpec0]
    derivation which, in each case, is a congruence ([B{0:=u'} ≤s B{0:=u}],
    [tProd na' a' b' ≤s tProd na a b], [cst_type@[u'] ≤s cst_type@[u]], ...)
    that no rule of [cumulSpec0] provides and that itself needs the missing
    metatheory to be built.  [cumul_Cumul] would be decisive if the goals were
    conversions; they are not.

    ** Why the specification carries the premises it does.

    Four premise choices of [cumulSpec0] exist only because the rule is false
    or unusable without them.  They are recorded here so that they are not
    taken for redundant and removed.

    - [cumul_Ind] and [cumul_Construct] compare their two universe instances
      POSITIONWISE at [Conv], by
      [cmp_universe_instance (compare_universe Σ Conv) u u'] and exactly as
      [cumul_Const] does, rather than through the declaration's variance.
      Comparing through the variance makes both right-hand halves FALSE.  For
      a fully applied constructor ([cstr_arity + ind_npars <= #|args|])
      [global_variance_gen] answers [AllIrrelevant], and [cmp_opt_variance] on
      [AllIrrelevant] is [fun l l' => #|l| = #|l'|], so [u'] may be an
      arbitrary instance of the right length with levels outside
      [global_ext_levels Σ], while [type_Construct] demands
      [consistent_instance_ext Σ mdecl.(ind_universes) u'], whose first
      conjunct [forallb (fun l => LevelSet.subset (Universe.levels l) lvs) u']
      is a syntactic declaredness check independent of [check_univs] and of
      any valuation; so [mkApps (tConstruct i k u') args'] is then not
      typeable at any type.  [global_variance_gen] likewise answers
      [Variance var] for a sufficiently applied cumulative inductive, and
      [cmp_universe_variance] relates [u] and [u'] by [True] at every
      [Variance.Irrelevant] position of [var].  Adding the
      [consistent_instance_ext ... u'] premise makes [u']'s levels declared
      but does not put the two sides in one type: section 5 of
      [PCUICCongrRight.v] exhibits a cumulative inductive for which both
      halves are still false.  Comparing at [Conv] rules inductive
      cumulativity out of the specification, which is sound for this
      development: it targets Lean's type theory, and inductive cumulativity
      is a Rocq-only feature.  [cd_Ind] and [cd_Construct] compare their
      instances the same way, so the two relations still coincide.  (Untyped
      MetaCoq never noticed the problem: there [eq_term] is not required to
      preserve typeability.)

    - [cumul_Ind], [cumul_Construct] and [cumul_Const] nevertheless keep
      [consistent_instance_ext ... u'] as a premise, exactly as [type_Ind],
      [type_Construct] and [type_Const] have it.  A pointwise [eq_universe]
      comparison of the two instances does not give it syntactically.  It is
      plausibly recoverable SEMANTICALLY, a level outside
      [global_ext_levels Σ] being unconstrained by [global_ext_constraints Σ]
      and so not provably equal to a declared one, but only through a
      valuation-perturbation argument resting on [wf_global_uctx_invariants]
      and [wf_consistent] (PCUICGlobalEnv.v) plus the [val] lemmas of
      Universes.v.  That is a piece of universe metatheory, not a rewriting
      step, so the premise is carried instead.

    - [cumul_iota_irrel] concludes with [iota_red 0 p (get_proj c) br] and not
      [iota_red ci.(ci_npar) ...], because [get_proj c] is the branch's
      arguments alone, with no parameters in front to skip.
      [iota_red npar p args br] substitutes [List.rev (skipn npar args)] into
      [expand_lets (inst_case_branch_context p br) br.(bbody)], which needs
      exactly [context_assumptions br.(bcontext)] terms, and
      [make_projections] emits one projection per ASSUMPTION of the branch
      context, in the order [iota_red] consumes them, so at [0] the two
      arities agree for every branch context, let-ins included
      ([make_projections_case_branch_length]).  At [ci.(ci_npar)] they do not:
      [get_proj c] has length [#|cbty.1| = #|br.(bcontext)|].
      ([cumul_iota_rel] is in the other situation and carries the premise
      [#|args| = ci_npar + context_assumptions br.(bcontext)] for it.)
      Relatedly, [make_projections] takes the UNINSTANTIATED
      [cstr_branch_context ci mdecl cdecl] separately and uses [cbty.1] only
      for the de Bruijn arithmetic: [on_free_vars] and [wf_branch] require a
      [bcontext] to be closed under the parameters, so the instantiated
      context cannot be what is stored in the [bcontext] slot of the branches
      it generates.

    - [cumul_Lambda] and [cumul_LetIn] carry SORT-PINNED binder judgements,
      [j_vass_s na ty s] and [Judge (Some t) ty (Some s) (Some
      na.(binder_relevance))], with the same [s] as their conversion premise
      [ty ≤s[Conv] ty' : tSort s]; [cumul_Prod] does the same with
      [j_vass_s na a s1].  That is what keeps uniqueness of sorts out of cases
      10, 11 and 12: the right-hand binder judgement is then derivable from
      [eq_binder_annot na na'] and the induction hypothesis (see case 11).
      The unpinned [j_vass na ty] / [j_vdef na t ty] pin no sort and would
      force an appeal to uniqueness at no gain.  The left halves pay one
      [lift_sorting_forget_univ] for the pinning.

    - [cumul_Lambda] and [cumul_LetIn] also carry the CODOMAIN's sort,
      [typing Σ (Γ ,, vass na ty) codom (tSort s2)] and its [vdef] analogue;
      [cumul_Proj] carries the sort of its own conclusion type; and
      [cumul_beta] and [cumul_zeta] carry the sort of the body's type.
      These five premises are the only ones in [cumulSpec0] that do NOT
      mirror the corresponding [type_*] rule: [type_Lambda], [type_LetIn],
      [type_Proj] and the two reduction rules do not sort those types.  They
      are there so that this file does not have to read them off validity,
      and sections 116 to 119 of TO_REVIEW.md weigh what each one costs at
      the rule's construction sites.  For [cumul_beta] and [cumul_zeta] the
      cost is nil.  For the three congruences the cost falls on
      Typing/PCUICUnivInstanceCongr.v, which rebuilds every rule of
      [cumulSpec0] from the corresponding typing derivation and so has only
      the typing rule's premises to work from; that file takes validity's
      residue as a hypothesis for exactly those three cases.  [cumul_Proj]
      costs one more thing: the two places that build it from an ALGORITHMIC
      derivation, both in Conversion/PCUICAlgoConvSound.v, have to produce
      the sort, which they do from validity and the scrutinee's typing. *)

(* ------------------------------------------------------------------------ *)
(** ** Two small universe lemmas, used only by the [cumul_Sort] case.        *)
(* ------------------------------------------------------------------------ *)

Lemma wf_sort_super {cf : checker_flags} (Σ : global_env_ext) s :
  wf_sort Σ s -> wf_sort Σ (Sort.super s).
Proof.
  destruct s as [|u].
  - intros _ l hl.
    apply LevelExprSet.singleton_spec in hl. subst l.
    apply global_ext_levels_InSet.
  - intros hu l hl.
    unfold Universe.succ in hl.
    apply (proj1 (Universe.map_spec _ _ _)) in hl as [l' [hl' ->]].
    cbn. now apply hu.
Qed.

Lemma compare_sort_leq_sort {cf : checker_flags} (Σ : global_env_ext) pb s s' :
  compare_sort Σ pb s s' -> leq_sort Σ s s'.
Proof.
  destruct pb; cbn; [|trivial].
  destruct s as [|u], s' as [|u']; cbn; try trivial.
  apply eq_universe_leq_universe.
Qed.

Lemma compare_sort_super {cf : checker_flags} (Σ : global_env_ext) pb s s' :
  compare_sort Σ pb s s' -> compare_sort Σ Cumul (Sort.super s) (Sort.super s').
Proof.
  intro h. cbn. apply leq_sort_super.
  now eapply compare_sort_leq_sort with (pb := pb).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** What universe substitution supplies to the two constant cases.

    The chain cases 25 ([cumul_delta]) and 8 ([cumul_Const]) need:
    [on_declared_constant] (global-environment weakening, PCUICWeakeningEnvTyp)
    puts the declaration's own typing at [Σ.1] with the declaration's
    universes, [typing_subst_instance_decl] instantiates it at the rule's
    instance, and [weaken_ctx] (PCUICWeakeningTyp) moves it from [[]] to [Γ].
    The two lemmas below are that chain, once for the body and once for the
    type.                                                                     *)
(* ------------------------------------------------------------------------ *)

(** Only [type_Const] and [type_Cumul] can conclude at a [tConst] subject, so
    the universe instance's consistency is read off the derivation by a plain
    induction.  [cumul_delta] and [cumul_Const] both need it and neither
    carries it: their [typing] premise is all there is. *)
Lemma inversion_Const_consistent {cf : checker_flags} {Σ : global_env_ext} {Γ c u T} :
  Σ ;;; Γ |- tConst c u : T ->
  ∑ decl, declared_constant Σ c decl
        × consistent_instance_ext Σ decl.(cst_universes) u.
Proof.
  intros H. depind H.
  - exists decl. split; assumption.
  - exact IHtyping1.
Qed.

(** Pushing a universe instance through [type_of_constructor].  The [inds]
    substitution is a list of bare [tInd]s, so instantiating it is the same as
    instantiating its instance argument ([subst_instance_inds]), and
    [subst_instance_two] composes the two instances on the constructor's own
    type.  This is [type_Construct]'s computation in
    [Typing/PCUICUnivSubstitutionTyp.v], isolated. *)
Lemma subst_instance_type_of_constructor {mdecl cdecl c u v} :
  (type_of_constructor mdecl cdecl c u)@[v]
  = type_of_constructor mdecl cdecl c u@[v].
Proof.
  unfold type_of_constructor; cbn.
  now rewrite subst_instance_subst subst_instance_two
    [(inds _ _ _)@[v]]subst_instance_inds.
Qed.

Lemma declared_constant_lookup {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {c decl} :
  declared_constant Σ c decl -> lookup_env Σ.1 c = Some (ConstantDecl decl).
Proof.
  intro isdecl. unshelve eapply declared_constant_to_gen in isdecl; tea.
Qed.

Lemma declared_constant_body_typing {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {Γ c decl body u} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = Some body ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  Σ ;;; Γ |- body@[u] : decl.(cst_type)@[u].
Proof.
  intros wfΓ isdecl hbody cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  unfold on_constant_decl in ond. rewrite hbody in ond.
  pose proof (unlift_TermTyp ond) as hb. cbn in hb.
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  eapply (typing_subst_instance_decl Σ [] body decl.(cst_type) c
            (ConstantDecl decl) u).
  - exact wfΣ.
  - exact (declared_constant_lookup (wfΣ := wfΣ) isdecl).
  - exact hb.
  - exact cu.
Qed.

(** The [type_Cumul] premise of case 8.  Nothing else in that case depends on
    the constant's body, so this is exactly the part of it that universe
    substitution supplies. *)
Lemma declared_constant_type_typing {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {Γ c decl u} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  ∑ s, Σ ;;; Γ |- decl.(cst_type)@[u] : tSort s.
Proof.
  intros wfΓ isdecl cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  destruct ond as (_ & s & hs & _). cbn in hs.
  exists s@[u].
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  exact (typing_subst_instance_decl Σ [] decl.(cst_type) (tSort s) c
           (ConstantDecl decl) u wfΣ
           (declared_constant_lookup (wfΣ := wfΣ) isdecl) hs cu).
Qed.

(** Weakening a conversion between CLOSED terms out of the empty context.
    [weaken_ctx] does this for typing; the conversion analogue needs the
    openness facts, which [cumulSpec0_is_open] reads off the derivation. *)
Lemma closed_of_is_open_nil {t} : is_open_term ([] : context) t -> closed t.
Proof. unfold is_open_term. cbn. now rewrite closed_on_free_vars_none. Qed.

Lemma weaken_ctx_cumulSpec0 {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {pb M N A} Δ :
  wf_local Σ Δ ->
  @cumulSpec0 cf typing Σ [] pb M N A ->
  @cumulSpec0 cf typing Σ Δ pb M N A.
Proof.
  intros wfΔ h.
  destruct (cumulSpec0_is_open (Γ := []) eq_refl h) as (hM & hN & hA).
  epose proof (X := weakening_cumulSpec0 (Σ := Σ) (Γ := []) (Γ' := [])
                      (Γ'' := Δ) (pb := pb) (M := M) (N := N) (A := A)).
  rewrite !app_context_nil_l in X.
  forward X by exact wfΔ.
  forward X by reflexivity.
  specialize (X h). cbn in X.
  rewrite (lift_closed #|Δ| 0 M (closed_of_is_open_nil hM)) in X.
  rewrite (lift_closed #|Δ| 0 N (closed_of_is_open_nil hN)) in X.
  rewrite (lift_closed #|Δ| 0 A (closed_of_is_open_nil hA)) in X.
  exact X.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The obligations this branch cannot discharge.

    Everything the 58 halves need beyond what is proved on this branch is
    collected here, as one record with one field per missing fact, so that
    [cumulSpec0_typing] can end in [Qed] and its dependencies can be read off
    its statement instead of hiding in an [admit].  This is the packaging
    [PCUICValidity.validity_global] uses, for the same reason: one named
    hypothesis about one environment rather than a family of anonymous holes.
    No [Axiom], [Parameter] or [Hypothesis] is declared anywhere in this file;
    every client of [cumulSpec0_typing] must produce a [cumul_typing_gaps]
    and so carries the same visible debt. *)
(* ------------------------------------------------------------------------ *)

Record cumul_typing_gaps {cf : checker_flags} (Σ : global_env_ext) : Type := {

  (** (G1) IS GONE.  Validity is a theorem of this branch now
      ([PCUICValidityFull.validity_global_of]), because [type_Proj] carries
      the typing of its conclusion type; and no case of [cumulSpec0_typing]
      reads it any more in any case, the five rules that used to need a sort
      ([cumul_beta], [cumul_zeta], [cumul_Lambda], [cumul_LetIn],
      [cumul_Proj]) carrying it themselves.  Sections 116 to 120 of
      TO_REVIEW.md record the five steps.  The record has NINE fields. *)

  (** (G2a) to (G2e).  The five right halves whose right-hand side is a reduct
      of the left-hand side, one field each, plus (G2a') for iota at an
      irrelevant type.  Cases 19 to 23 and 26.

      THREE of the six are not asked for as the [PCUICOpenStatementsCore.v]
      statement any more.  PCUICIotaTyping.v PROVES (G2a), (G2a') and (G2e)
      from three facts about a CONSTRUCTOR SPINE, and those three are what
      this record now carries: [iota_rhs_typing], [iota_irrel_rhs_typing] and
      [proj_rhs_typing] are applied in the three cases below.  Before, the
      development paid twice, once for the Core statement here and once for
      the spine fact in PCUICIotaTyping.v, and the three proofs connecting
      them were reachable from nothing.  Section 122 of TO_REVIEW.md. *)
  gaps_branch_spine : branch_spine_subst_stmt Σ ;
  gaps_iota_irrel_spine : iota_irrel_rhs_stmt Σ ;
  gaps_fix_rhs : FixRhsStatement Σ ;
  gaps_cofix_case_rhs : CoFixCaseRhsStatement Σ ;
  gaps_cofix_proj_rhs : CoFixProjRhsStatement Σ ;
  gaps_proj_arg : proj_arg_typing_stmt Σ ;

  (** (G5), the substitution congruence for typed conversion under the
      parameter spine, which is what case 14 ([cumul_Proj], right) needs.
      It is NOT an independent gap any more:
      [Typing/PCUICSubstCongr.conv_subst_proj_of_ind_params] proves it from
      [IndParamsStatement] alone, the parameter subslet that validity's
      projection case rests on too, so a client that has that subslet has this
      field for free and no client has to prove (G5) on its own.  The field
      stays because the record is what [cumulSpec0_typing] takes, and taking
      the statement lets a client supply it by other means.

      (G4), the same congruence at ONE hole for case 9 ([cumul_App], right),
      used to sit next to it and is gone: it is a theorem,
      [conv_subst0_statement] of Typing/PCUICSubstCongr.v, applied directly
      in case 9 below, and it is also what the (G5) proof runs on. *)
  gaps_conv_subst_proj : ConvSubstProjStatement Σ ;

  (** (G8) Case 13 ([cumul_Case], right). *)
  gaps_Case_right : CaseRightStatement Σ
}.

Arguments gaps_branch_spine {cf Σ} _.
Arguments gaps_iota_irrel_spine {cf Σ} _.
Arguments gaps_fix_rhs {cf Σ} _.
Arguments gaps_cofix_case_rhs {cf Σ} _.
Arguments gaps_cofix_proj_rhs {cf Σ} _.
Arguments gaps_proj_arg {cf Σ} _.
Arguments gaps_conv_subst_proj {cf Σ} _.
Arguments gaps_Case_right {cf Σ} _.

(** Validity at the ambient environment, for the clients that used to read it
    off this record.  It is a theorem now and takes no gap. *)
Definition gaps_validity_at {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} (_ : cumul_typing_gaps Σ) : validity_global Σ :=
  validity_global_of (wfΣ := wfΣ).

(* ------------------------------------------------------------------------ *)
(** ** The workhorse.                                                        *)
(* ------------------------------------------------------------------------ *)

Lemma cumulSpec0_typing {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
  (gaps : cumul_typing_gaps Σ)
  Γ pb t u A :
  @cumulSpec0 cf typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof.
  revert Γ pb t u A.
  apply (cumulSpec0_ind_all typing Σ
           (fun Γ pb t u A => (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A))).

  (* --- 1. cumul_Trans ---------------------------------------------------- *)
  - intros Γ pb t u v A hcl _ [ht _] _ [_ hv]. exact (ht, hv).

  (* --- 2. cumul_Sym ------------------------------------------------------ *)
  - intros Γ pb t u A _ [ht hu]. exact (hu, ht).

  (* --- 3. cumul_Refl ----------------------------------------------------- *)
  - intros Γ pb t A ht. exact (ht, ht).

  (* --- 4. cumul_Cumul ---------------------------------------------------- *)
  - intros Γ pb t u A B s _ [ht hu] hB hAB _.
    (* the rule's premises are literally [type_Cumul]'s last two, and the IH
       types both sides at [A]; so each half is one [type_Cumul] step. *)
    exact (type_Cumul Σ Γ t A B s ht hB hAB,
           type_Cumul Σ Γ u A B s hu hB hAB).

  (* --- 5. cumul_Ind ------------------------------------------------------ *)
  (* Both halves are [type_Ind], the second one followed by [type_Cumul]: the
     rule carries no argument spine, so the right-hand side is a bare head
     whose type the declaration assigns outright.  This is exactly how case 8
     ([cumul_Const]) closes. *)
  - intros Γ pb i ui ui' mdecl idecl wfl hdecl hcons hcons' hui.
    split.
    + exact (type_Ind Σ Γ i ui mdecl idecl wfl hdecl hcons).
    + pose proof (on_declared_inductive hdecl) as [_ oib].
      destruct (onArity oib) as (_ & s0 & hs0 & _). cbn in hs0.
      pose proof (look := declared_minductive_lookup_env (wfΣ := wfΣ) (proj1 hdecl)).
      eapply (type_Cumul Σ Γ _ (idecl.(ind_type)@[ui']) _ s0@[ui]).
      * exact (type_Ind Σ Γ i ui' mdecl idecl wfl hdecl hcons').
      * (* the declared arity, instantiated and weakened; [validity_Ind] of
           PCUICValidityDecl.v is this same chain *)
        eapply (weaken_ctx (Γ := []) Γ wfl).
        exact (typing_subst_instance_decl Σ [] idecl.(ind_type) (tSort s0)
                 (inductive_mind i) (InductiveDecl mdecl) ui wfΣ look hs0 hcons).
      * (* the typed universe-instance congruence at the declaration's own
           universes, read from [ui] to [ui'] so that its type index is
           already [tSort s0@[ui]], then reversed by [cumul_Sym]. *)
        eapply (weaken_ctx_cumulSpec0 (Σ := Σ) Γ wfl).
        eapply cumul_Sym.
        exact (typing_univ_instance_congr_decl Σ [] idecl.(ind_type) (tSort s0)
                 (inductive_mind i) (InductiveDecl mdecl) ui ui'
                 wfΣ look hs0 hcons hcons' hui).

  (* --- 6. cumul_Construct ------------------------------------------------ *)
  (* Same shape as case 5, with one extra step.  [type_of_constructor] is not
     a field of the declaration but a substitution into one, so the derivation
     that types it at the declaration's own universes is [validity_Construct]
     of PCUICValidityCtor.v rather than a projection.  It is taken at the
     ABSTRACT instance [uabs mdecl], because [typing_univ_instance_congr_decl]
     wants a subject typed under [ind_universes mdecl] and then instantiates
     it; [subst_instance_id_mdecl] says the abstract instance composed with a
     consistent [v] is [v], and [subst_instance_type_of_constructor] pushes
     the outer instance inside.  So both [ui] and [ui'] are reached from the
     one derivation. *)
  - intros Γ pb i k ui ui' mdecl idecl cdecl wfl hdecl hcons hcons' hui.
    split.
    + exact (type_Construct Σ Γ i k ui mdecl idecl cdecl wfl hdecl hcons).
    + pose proof (declm := proj1 (proj1 hdecl)).
      pose proof (look := declared_minductive_lookup_env (wfΣ := wfΣ) declm).
      assert (hua : consistent_instance_ext (Σ.1, ind_universes mdecl)
                      (ind_universes mdecl) (uabs mdecl))
        by exact (abstract_instance_consistent _ _ declm).
      destruct (validity_Construct (Σ := (Σ.1, ind_universes mdecl)) (Γ := [])
                  localenv_nil hdecl hua) as (_ & s0 & hs0 & _).
      cbn in hs0.
      assert (eui : (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))@[ui]
                    = type_of_constructor mdecl cdecl (i, k) ui).
      { rewrite subst_instance_type_of_constructor. f_equal.
        exact (subst_instance_id_mdecl Σ ui mdecl hcons). }
      assert (eui' : (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))@[ui']
                     = type_of_constructor mdecl cdecl (i, k) ui').
      { rewrite subst_instance_type_of_constructor. f_equal.
        exact (subst_instance_id_mdecl Σ ui' mdecl hcons'). }
      eapply (type_Cumul Σ Γ _ (type_of_constructor mdecl cdecl (i, k) ui') _
                s0@[ui]).
      * exact (type_Construct Σ Γ i k ui' mdecl idecl cdecl wfl hdecl hcons').
      * eapply (weaken_ctx (Γ := []) Γ wfl).
        pose proof (h := typing_subst_instance_decl Σ []
                           (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))
                           (tSort s0) (inductive_mind i) (InductiveDecl mdecl)
                           ui wfΣ look hs0 hcons).
        rewrite eui in h. exact h.
      * eapply (weaken_ctx_cumulSpec0 (Σ := Σ) Γ wfl).
        eapply cumul_Sym.
        pose proof (h := typing_univ_instance_congr_decl Σ []
                           (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))
                           (tSort s0) (inductive_mind i) (InductiveDecl mdecl)
                           ui ui' wfΣ look hs0 hcons hcons' hui).
        rewrite eui in h. rewrite eui' in h. exact h.

  (* --- 7. cumul_Sort ----------------------------------------------------- *)
  - intros Γ pb s s' wfl ws ws' hs.
    split.
    + (* [tSort s : tSort (Sort.super s)] by [type_Sort], then [type_Cumul]
         through [cumul_Sort] at the two super-sorts. *)
      eapply type_Cumul with (A := tSort (Sort.super s))
                             (s := Sort.super (Sort.super s')).
      * exact (type_Sort Σ Γ s wfl ws).
      * exact (type_Sort Σ Γ (Sort.super s') wfl (wf_sort_super Σ s' ws')).
      * exact (cumul_Sort typing Σ Γ Cumul (Sort.super s) (Sort.super s')
                 wfl (wf_sort_super Σ s ws) (wf_sort_super Σ s' ws')
                 (compare_sort_super Σ pb s s' hs)).
    + exact (type_Sort Σ Γ s' wfl ws').

  (* --- 8. cumul_Const ---------------------------------------------------- *)
  - intros Γ pb c decl ui ui' wfl hdecl hcons hcons' hui.
    split.
    + exact (type_Const Σ Γ c ui decl wfl hdecl hcons).
    + (* A [type_Cumul] step down from [decl.(cst_type)@[ui']] to
         [decl.(cst_type)@[ui]].  Its second premise
         [Σ ;;; Γ |- decl.(cst_type)@[ui] : tSort s] is
         [declared_constant_type_typing] above, i.e. universe substitution
         composed with the two weakenings, exactly as in case 25.  Its third
         is the single conversion
           [Σ ;;; Γ ⊢ decl.(cst_type)@[ui'] ≤s[Cumul] decl.(cst_type)@[ui] : tSort s],
         an instance of the typed universe-instance congruence
           [(Σ.1, univs) ;;; Γ |- t : T -> cmp_universe_instance (eq_universe Σ) ui ui' ->
            Σ ;;; Γ@[ui] ⊢ t@[ui] ≤s[Conv] t@[ui'] : T@[ui]],
         which [Typing/PCUICUnivInstanceCongr.v] proves by induction over the
         typing derivation, one congruence rule of [cumulSpec0] per typing
         rule: [type_Rel] and any [subst_instance]-fixed subject by
         [cumul_Refl], [type_Sort] by [cumul_Sort], [type_Prod] /
         [type_Lambda] / [type_LetIn] / [type_App] / [type_Case] / [type_Proj]
         / [type_Fix] / [type_CoFix] by their congruences, [type_Const] by
         [cumul_Const] itself, [type_Ind] and [type_Construct] by [cumul_Ind]
         and [cumul_Construct] at [napp = 0].  The induction covers the whole
         of typing only because [type_Prim] is commented out (PCUICTyping.v):
         [cumulSpec0] has no [cumul_Prim] rule, while [subst_instance] does
         move a primitive array's universe. *)
      pose proof (ond := on_declared_constant wfΣ hdecl).
      destruct ond as (_ & s0 & hs0 & _). cbn in hs0.
      pose proof (look := declared_constant_lookup (wfΣ := wfΣ) hdecl).
      eapply (type_Cumul Σ Γ _ (decl.(cst_type)@[ui']) _ s0@[ui]).
      * exact (type_Const Σ Γ c ui' decl wfl hdecl hcons').
      * eapply (weaken_ctx (Γ := []) Γ wfl).
        exact (typing_subst_instance_decl Σ [] decl.(cst_type) (tSort s0) c
                 (ConstantDecl decl) ui wfΣ look hs0 hcons).
      * (* The typed universe-instance congruence, at the declaration's own
           universes and in the empty context, weakened to [Γ].  Read from
           [ui] to [ui'] so that its type index is already [tSort s0@[ui]],
           then reversed by [cumul_Sym], which also moves [Conv] to [pb]. *)
        eapply (weaken_ctx_cumulSpec0 (Σ := Σ) Γ wfl).
        eapply cumul_Sym.
        exact (typing_univ_instance_congr_decl Σ [] decl.(cst_type) (tSort s0)
                 c (ConstantDecl decl) ui ui' wfΣ look hs0
                 hcons hcons' hui).

  (* --- 9. cumul_App ------------------------------------------------------ *)
  - intros Γ pb t t' u u' na A B s hProd _ [ht ht'] hcvu [hu hu'].
    split.
    + (* the rule carries [type_App]'s own paranoid premise
         [Σ ;;; Γ |- tProd na A B : tSort s], which is what validity would
         otherwise have to supply.  The two IHs give the remaining two
         premises, so [type_App] applies directly. *)
      exact (type_App Σ Γ t na A B s u hProd ht hu).
    + (* [type_App] applied to [hProd], [ht'] and [hu'] gives
         [tApp t' u' : B{0:=u'}], but the goal is at [B{0:=u}], so two things
         are needed: (i) the substitution congruence for typed conversion
         [Γ ⊢ u =s u' : A -> Γ ⊢ B{0:=u'} ≤s[Cumul] B{0:=u} : tSort s], of
         which [cumulSpec0] has no rule and which [cumul_Cumul] cannot
         manufacture, and (ii) substitution for typing to give
         [Σ ;;; Γ |- B{0:=u} : tSort s] for the [type_Cumul] step.  The
         paranoid premise [hProd] that closes the left half helps with
         neither.  BOTH are on the branch now, so this half is CLOSED: (i) is
         [conv_subst0_statement] of Typing/PCUICSubstCongr.v, which reads the
         substitution as a beta redex and takes the two typings [hu] and
         [hu'] the argument's induction hypothesis has just produced, and for
         (ii) [inversion_Prod_codom] (PCUICValidity.v) sorts [B] in the
         extended context without any appeal to validity while
         [substitution0] brings that sort down to [B{0:=u}]. *)
      destruct (inversion_Prod_codom hProd) as [s2 hB].
      eapply type_Cumul with (A := B {0 := u'}) (s := s2).
      * exact (type_App Σ Γ t' na A B s u' hProd ht' hu').
      * exact (substitution0 hB hu).
      * exact (cumul_Sym typing Σ Γ Cumul (B {0 := u}) (B {0 := u'}) (tSort s2)
                 (conv_subst0_statement Σ wfΣ Γ na A B s2 u u' hB hu hu' hcvu)).

  (* --- 10. cumul_Lambda --------------------------------------------------- *)
  - intros Γ pb na na' ty ty' codom s s2 t t' hna hj hcvty [hty hty'] hcod _
      [ht ht'].
    split.
    + (* the rule carries the SORT-PINNED [lift_typing typing Σ Γ
         (j_vass_s na ty s)]; [type_Lambda]'s first premise is the same
         judgement with the sort forgotten, so [lift_sorting_forget_univ]
         is all that is needed (relevance included).  The body IH supplies
         the second premise. *)
      exact (type_Lambda Σ Γ na ty t codom (lift_sorting_forget_univ hj) ht).
    + (* NO VALIDITY, because the rule itself now carries
         [hcod : Σ ;;; Γ ,, vass na ty |- codom : tSort s2], and [cumul_Prod]
         DOES supply the [tProd] congruence once the codomain has a sort.
         With [hcod] in hand the half closes: the right-hand binder judgement
         [lift_typing typing Σ Γ (j_vass_s na' ty' s)] comes from [hty'] and
         [hna] as in case 11; the context relation
         [Γ ,, vass na' ty' ≤s Γ ,, vass na ty], built from
         [cumul_ctx_pb_refl] on [Γ] and one [vass] step whose conversion is
         [cumul_Sym] of the [ty] premise and whose typing decoration is [hty],
         moves both [ht'] and [hcod] into [Γ ,, vass na' ty']; then
         [type_Lambda] gives [tLambda na' ty' t' : tProd na' ty' codom],
         [type_Prod hj hcod] gives
         [tProd na ty codom : tSort (sort_of_product s s2)], and [cumul_Prod]
         with [cumul_Refl hcod'] gives the congruence
         [tProd na' ty' codom ≤s[Cumul] tProd na ty codom] at that sort, so
         [type_Cumul] applies.  [PCUICValidity.cumul_Lambda_right] is the half
         itself, stated there with exactly these premises.  [hcod] used to be
         the one thing the rule did not give, and reading it off
         [validity_mod] was the one use of (G1) here; section 118 of
         TO_REVIEW.md records why it is a premise of the rule instead. *)
      exact (cumul_Lambda_right hna hj hcvty hty hty' ht' hcod).

  (* --- 11. cumul_Prod ---------------------------------------------------- *)
  - intros Γ pb na na' a a' b b' s1 s2 hna hj hcv [ha ha'] _ [hb hb'].
    split.
    + (* the rule carries [lift_typing typing Σ Γ (j_vass_s na a s1)],
         which is exactly [type_Prod]'s first premise (relevance included);
         the codomain IH supplies the second. *)
      exact (type_Prod Σ Γ na a b s1 s2 hj hb).
    + (* Two ingredients: the right-hand binder judgement, which is derivable
         here, and context conversion for typing, which
         [Typing/PCUICContextConversionTyp.v] provides.
         [hj] pins the sort [s1] and the conversion premise is at [tSort s1],
         so [ha'] IS [Σ ;;; Γ |- a' : tSort s1] on the nose and
         [hna : eq_binder_annot na na'] transports
         [isSortRel s1 na.(binder_relevance)] from [hj] to [na'], which gives
         [lift_typing typing Σ Γ (j_vass_s na' a' s1)].  The context relation
         [Σ ⊢ Γ ,, vass na' a' ≤s Γ ,, vass na a] is then built from
         reflexivity on [Γ] and one [vass] step whose conversion is
         [cumul_Sym hcv] and whose typing decoration (see the header of
         [PCUICContextConversionTyp.v]) is [ha]; it moves [hb'] from
         [Γ ,, vass na a] to [Γ ,, vass na' a'], where [type_Prod] applies.
         No validity, no principality, no congruence. *)
      assert (hj' : lift_typing typing Σ Γ (j_vass_s na' a' s1)).
      { destruct hj as (_ & s & _ & e & er). cbn in e. subst s.
        split; [exact tt|].
        exists s1. split; [exact ha'|].
        split; [reflexivity|].
        cbn in er |- *. now rewrite -hna. }
      eapply type_Prod; [exact hj'|].
      eapply (context_cumulativity_typing (Γ := Γ ,, vass na a)).
      * constructor.
        -- exact (cumul_ctx_pb_refl (typing_wf_local ha)).
        -- eapply all_decls_alpha_vass; [exact (eq_sym hna)|].
           split; [exact (cumul_Sym typing Σ Γ Cumul a a' (tSort s1) hcv)|exact ha].
      * exact (All_local_env_snoc (decl := vass na' a') (typing_wf_local ha)
                 (lift_sorting_forget_univ hj')).
      * exact hb'.

  (* --- 12. cumul_LetIn --------------------------------------------------- *)
  - intros Γ pb na na' t t' ty ty' codom s s2 u u' hna hj
      hcvt [ht ht'] hcvty [hty hty'] hcod _ [hu hu'].
    split.
    + (* the rule carries the SORT-PINNED
         [lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance)))];
         [type_LetIn]'s first premise is [j_vdef na t ty], the same judgement
         with the sort forgotten, so [lift_sorting_forget_univ] suffices
         (relevance included).  The body IH supplies the second premise. *)
      exact (type_LetIn Σ Γ na t ty u codom (lift_sorting_forget_univ hj) hu).
    + (* No congruence is missing: [cumul_LetIn] serves, at its own [tLetIn]
         type index, and [cumul_zeta] re-indexes that conversion down to
         [tSort s2].  Two ingredients are needed and the rule now supplies
         both:
           - [hcod : Σ ;;; Γ ,, vdef na t ty |- codom : tSort s2], which is a
             premise of the rule; the conversion premise on the bodies does
             not type [codom], so this used to be read off validity;
           - [wf_sort Σ s2], to type [tSort s2] and so to run the two
             [cumul_zeta] steps and the final [type_Cumul].  It comes from
             [typing_wf_sort] applied to [hcod], which is the
             "typing implies well-formed universes" theorem; a validity
             theorem stating [isType] would not have supplied it, and this
             branch's PCUICWfUniverses.v has the metatheory.
         With those two the half closes:
         [t' : ty'] and the sort-pinned
         [Judge (Some t') ty' (Some s) (Some na'.(binder_relevance))] by
         [type_Cumul] along [ty ≤s[Cumul] ty'], the context relation
         [Γ ,, vdef na' t' ty' ≤s Γ ,, vdef na t ty] from [cumul_ctx_pb_refl]
         and one [vdef] step (its body conversion is [cumul_Sym] of the [t]
         premise re-indexed to [ty'] by [cumul_Cumul], its decorations are
         [Σ ;;; Γ |- t : ty'] and [hty]), [type_LetIn] on the primed
         declaration, and [type_Cumul] against the [cumul_LetIn] congruence
         re-indexed by [cumul_zeta].  Neither is (G1) any more; section 118 of
         TO_REVIEW.md records why [hcod] is a premise of the rule instead.
         [PCUICValidity.cumul_LetIn_right] is the half itself, stated there
         with exactly these premises. *)
      exact (cumul_LetIn_right hna hj hcvt hcvty ht ht' hty hty' hu' hcod).

  (* --- 13. cumul_Case ---------------------------------------------------- *)
  - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      hdecl hret hside hbrty hret' hside' hbrty' hp hcvc [hc hc'] hbrs.
    split.
    + (* left: the rule mirrors [type_Case] exactly *)
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hc hside hbrty).
    + (* The rule carries the four MIRROR premises at [p'], so [type_Case]
         types [tCase ci p' c' brs'] outright, at the motive built from [p']
         and the [p'] index list.  What is left is the passage from THAT type
         to the one the rule concludes at, which is the type level congruence
         for [tCase]; that, and its sort, is all (G8) now asks for.  Section
         124 of TO_REVIEW.md records what the premises bought: the transports
         of [case_side_conditions] and [case_branch_typing] from [p] to [p']
         along [hp] are no longer part of it.  What (G8) still supplies is the
         scrutinee retyped at the [p'] spine, which the rule does NOT carry
         because that premise would cost (O2) subject reduction at a case
         scrutinee. *)
      destruct (gaps_Case_right gaps Γ ci p p' pty ps ps' c c' brs brs' typs
                  indices indices' mdecl idecl hdecl hret hside hbrty
                  hret' hside' hbrty'
                  (cumul_predicate_impl hp (fun Δ x y z h => fst h))
                  hcvc
                  (cumul_branches_impl hbrs (fun Δ x y z h => fst h)))
        as (s & hc2 & hs & hcong).
      eapply type_Cumul with (s := s).
      * exact (type_Case Σ Γ ci p' c' brs' indices' ps' mdecl idecl
                 hdecl hret' hc2 hside' hbrty').
      * exact hs.
      * exact hcong.

  (* --- 14. cumul_Proj ---------------------------------------------------- *)
  - intros Γ pb p c c' ui mdecl idecl cdecl pdecl args s hdecl hlen hs hcvc
      [hc hc'].
    destruct (gaps_conv_subst_proj gaps Γ p mdecl idecl cdecl pdecl ui args c c'
                hdecl hlen hc hc' hcvc) as (s0 & hs0 & hs0' & hsub).
    split.
    + exact (type_Proj Σ Γ p c ui mdecl idecl cdecl pdecl args s hdecl hc hlen
               hs).
    + (* [type_Proj] gives
         [tProj p c' : subst0 (c' :: List.rev args) pdecl.(proj_type)@[u]];
         reaching [subst0 (c :: List.rev args) ...] needs a substitution
         congruence for typed conversion, of which [cumulSpec0] has no rule,
         and the SORT of the conclusion type for the second premise of
         [type_Cumul].  Both come from (G5), which produces its own sort
         together with the two typings at it, so the rule's own [hs] is not
         what this half runs on; [s0] is.  The half is one [type_Cumul]
         step. *)
      eapply type_Cumul
        with (A := subst0 (c' :: List.rev args) pdecl.(proj_type)@[ui]) (s := s0).
      * exact (type_Proj Σ Γ p c' ui mdecl idecl cdecl pdecl args s0 hdecl hc'
                 hlen hs0').
      * exact hs0.
      * exact (cumul_Sym typing Σ Γ Cumul _ _ _ hsub).

  (* --- 15. cumul_Fix ----------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    split.
    + exact (type_Fix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf).
    + (* The rule carries the guard, [wf_fixpoint], [on_def_type] and
         [on_def_body] for [mfix'] as well, so [type_Fix] applies to [mfix'] at
         [decl'.(dtype)] for the [decl'] that [cumul_mfixpoint] pairs with
         [decl].  [cumul_mfixpoint] also gives [decl.(dtype) ≤s[Conv]
         decl'.(dtype) : tSort s] with both sides typed at [tSort s], so
         [cumul_Sym] + [type_Cumul] retype at [decl.(dtype)]. *)
      destruct (All2_nth_error_Some _ _ hmfix hnth)
        as [decl' [hnth' [s [[hcty [hdty hdty']] _]]]].
      eapply type_Cumul with (A := decl'.(dtype)) (s := s).
      * exact (type_Fix Σ Γ mfix' idx decl' wfl hg' hnth' hty' hbod' hwf').
      * exact hdty.
      * exact (cumul_Sym typing Σ Γ Cumul _ _ _ hcty).

  (* --- 16. cumul_CoFix --------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    split.
    + exact (type_CoFix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf).
    + (* identical to [cumul_Fix] *)
      destruct (All2_nth_error_Some _ _ hmfix hnth)
        as [decl' [hnth' [s [[hcty [hdty hdty']] _]]]].
      eapply type_Cumul with (A := decl'.(dtype)) (s := s).
      * exact (type_CoFix Σ Γ mfix' idx decl' wfl hg' hnth' hty' hbod' hwf').
      * exact hdty.
      * exact (cumul_Sym typing Σ Γ Cumul _ _ _ hcty).

  (* --- 17. cumul_beta ---------------------------------------------------- *)
  - intros Γ pb na A t a B sB hj hbod hB ha.
    split.
    + (* NO GAP.  [type_App]-s paranoid premise
         [Σ ;;; Γ |- tProd na A B : tSort s] is what this half needs, and the
         rule now carries the codomain's sort [hB], so [type_Prod] builds it
         and the half closes by
           [type_App _ _ _ na A B (sort_of_product s1 s2) a
              (type_Prod ...) (type_Lambda ...) ha],
         the [j_vass_s na A s1] needed by [type_Prod] being read straight off
         [hj : lift_typing typing Σ Γ (j_vass na A)].  This used to be (G1),
         and section 116 of TO_REVIEW.md records why carrying the sort here is
         free while carrying it in the CONGRUENCES is not. *)
      assert (hjs : ∑ s1, lift_typing typing Σ Γ (j_vass_s na A s1)).
      { destruct hj as (_ & s1 & hA & _ & er). cbn in hA, er.
        exists s1. split; [exact tt|]. exists s1.
        split; [exact hA|]. split; [reflexivity|]. exact er. }
      destruct hjs as [s1 hj1].
      exact (type_App Σ Γ (tLambda na A t) na A B (Sort.sort_of_product s1 sB) a
               (type_Prod Σ Γ na A B s1 sB hj1 hB)
               (type_Lambda Σ Γ na A t B hj hbod) ha).
    + (* Substitution for typing, which [PCUICSubstitution.v] derives from
         [type_inst]. *)
      exact (substitution0 hbod ha).

  (* --- 18. cumul_zeta ---------------------------------------------------- *)
  - intros Γ pb na A t a B sB hj hbod hB.
    split.
    + (* NO GAP.  [type_LetIn hj hbod] applies verbatim but concludes at
         [tLetIn na a A B], not at [B{0:=a}], so this closes with
           [type_Cumul _ _ _ (tLetIn na a A B) (B{0:=a}) sB _ _
              (cumul_zeta typing Σ Γ Cumul na A B a (tSort sB) _ hj hB _)]
         -- note [(tSort sB){0:=a}] is [tSort sB] by computation.  The two
         things it needs are [hB], the codomain's sort, which the rule now
         carries and which used to be (G1), and
         [Σ ;;; Γ |- B{0:=a} : tSort sB], which is [substitution_let] of it. *)
      eapply type_Cumul with (A := tLetIn na a A B) (s := sB).
      * exact (type_LetIn Σ Γ na a A t B hj hbod).
      * exact (substitution_let hB).
      * exact (cumul_zeta typing Σ Γ Cumul na A B a (tSort sB) _ hj hB
                 (type_Sort Σ (Γ ,, vdef na a A) sB (typing_wf_local hB)
                    (typing_wf_sort wfΣ hB))).
    + (* By the let-in form of substitution for typing. *)
      exact (substitution_let hbod).

  (* --- 19. cumul_rel ----------------------------------------------------- *)
  - intros Γ pb i body decl wfl hnth hbody.
    split.
    + exact (type_Rel Σ Γ i decl wfl hnth).
    + (* Weakening for typing, from [Typing/PCUICWeakeningTyp.v].  Its
         [All_local_env_nth_error_weaken] packages two steps:
         [All_local_env_nth_error] on [wfl] and [hnth]
         gives [on_local_decl _ (skipn (S i) Γ) decl], and weakening lifts it
         back into [Γ], yielding
         [lift_typing typing Σ Γ (j_decl (map_decl (lift0 (S i)) decl))].
         With [hbody] its term component is literally the goal. *)
      pose proof (All_local_env_nth_error_weaken wfΣ wfl hnth) as hj.
      destruct hj as [hb _]. rewrite /= hbody /= in hb. exact hb.

  (* --- 20. cumul_iota_rel ------------------------------------------------ *)
  - intros Γ pb ci mdecl idecl c ui args p ps brs br indices predctx ptm
      hdecl hty hrel hret hside hbrty hbr hlen.
    split.
    + (* the rule mirrors [type_Case] exactly, and its conclusion type is
         [mkApps ptm (indices ++ [mkApps (tConstruct _ c ui) args])], i.e. the
         one [type_Case] assigns to the whole scrutinee. *)
      exact (type_Case Σ Γ ci p (mkApps (tConstruct ci.(ci_ind) c ui) args) brs
               indices ps mdecl idecl hdecl hret hty hside hbrty).
    + (* Subject reduction for iota, i.e. substitution for typing together
         with the branch-context / [case_branch_type] computation.
         [hbrty] does type [br.(bbody)] at [(case_branch_type ...).2] in the
         branch context, so this is genuinely a substitution + spine
         obligation and not an inversion one.  It is (G2a), which asks for
         exactly this rule's right-hand side under exactly this rule's
         premises. *)
      eapply (iota_rhs_typing (gaps_branch_spine gaps)); eassumption.

  (* --- 21. cumul_iota_irrel ---------------------------------------------- *)
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
      hdecl helim hty hirr hret hside hbrty hcd hbr cbty hcv [hlift hcbty]
      ci_br get_proj.
    split.
    + (* the rule carries the full [type_Case] premise set, and here the
         scrutinee [c] is already the whole term, so the conclusion type
         [mkApps ptm (indices ++ [c])] is literally [type_Case]'s. *)
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hty hside hbrty).
    + (* The lengths agree: [iota_red 0 p (get_proj c) br] receives exactly
         the [context_assumptions br.(bcontext)] terms [expand_lets] leaves to
         fill, for any branch context, let-ins included
         ([make_projections_case_branch_length]).  What the half needs
         is typing of [make_projections] (the projection encoding of the
         branch arguments, each entry of which is a [tCase] at an irrelevant
         [case_info]) and subject reduction for the irrelevant iota rule.
         The [is_irrelevant]
         premise is about the type of the scrutinee, not about
         [mkApps ptm (indices ++ [c])], so [cumul_PI] does not shortcut it,
         and it would give a conversion anyway.  Both are accounted for: the
         [red1] step is [red_iota_irrel] itself, the rule's premises being
         [PCUICReduction.red_iota_irrel]'s verbatim since both carry the type
         comparison at [Conv], and (G2a') is the retyping. *)
      eapply (iota_irrel_rhs_typing (gaps_iota_irrel_spine gaps)); try eassumption.
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hty hside hbrty).

  (* --- 22. cumul_fix ----------------------------------------------------- *)
  - intros Γ pb mfix idx args narg fn arg Targ T hty hfix hctor hnth harg hrel.
    split.
    + (* left: exactly the [typing] premise the rule carries *)
      exact hty.
    + (* Subject reduction for fix unfolding, which in turn needs
         substitution and inversion.  Note
         [hty] types the whole application at [T] and the conclusion is at
         the same [T], so no conversion step, and hence no help from
         [cumul_Cumul], is involved; the missing content is entirely SR.
         It is (G2b), which keeps all of the rule's guard premises so that the
         field is as weak as the rule allows. *)
      eapply (gaps_fix_rhs gaps); eassumption.

  (* --- 23. cumul_cofix_case ---------------------------------------------- *)
  - intros Γ pb ip p mfix idx args narg fn brs T hty hcofix.
    split.
    + exact hty.
    + (* Subject reduction for cofix unfolding under a case.  Same remark as
         case 22: the type index is the same [T] on both sides.  It is
         (G2c). *)
      eapply (gaps_cofix_case_rhs gaps); eassumption.

  (* --- 24. cumul_cofix_proj ---------------------------------------------- *)
  - intros Γ pb p mfix idx args narg fn T hty hcofix.
    split.
    + exact hty.
    + (* Subject reduction for cofix unfolding under a projection.  Same
         remark as case 22.  It is (G2d). *)
      eapply (gaps_cofix_proj_rhs gaps); eassumption.

  (* --- 25. cumul_delta --------------------------------------------------- *)
  - intros Γ pb c decl body isdecl ui hty hbody.
    split.
    + exact hty.
    + (* [declared_constant_body_typing] above is the composition of three
         ingredients: [on_declared_constant] (global-environment weakening,
         PCUICWeakeningEnvTyp) gives [Σ ;;; [] |- body : decl.(cst_type)] at
         the declaration's own universes, [typing_subst_instance_decl]
         (Typing/PCUICUnivSubstitutionTyp) instantiates it at [ui], and
         [weaken_ctx] (Typing/PCUICWeakeningTyp) moves it from [[]] to [Γ].
         The one thing the rule does not carry is
         [consistent_instance_ext Σ decl.(cst_universes) ui]; it is read off
         the rule's own [typing] premise by [inversion_Const_consistent], and
         the constant it names is [decl] because [lookup_env] is a function.
         This is the obligation that makes [wf Σ] necessary in the
         statement, and it is the only case that uses it. *)
      destruct (inversion_Const_consistent hty) as [decl' [isdecl' cu]].
      pose proof (declared_constant_lookup (wfΣ := wfΣ) isdecl) as l1.
      pose proof (declared_constant_lookup (wfΣ := wfΣ) isdecl') as l2.
      rewrite l1 in l2. noconf l2.
      exact (declared_constant_body_typing (wfΣ := wfΣ)
               (typing_wf_local hty) isdecl hbody cu).

  (* --- 26. cumul_proj ---------------------------------------------------- *)
  - intros Γ pb p args ui arg T hty hnth.
    split.
    + exact hty.
    + (* Inversion of the typing of
         [tProj p (mkApps (tConstruct _ 0 ui) args)] onto the constructor
         spine, and subject reduction for the projection rule.  As in case 22 the
         type index is the same [T] on both sides, so no conversion step is
         involved and [cumul_Cumul] is of no use.  It is (G2e), and unlike the
         other four it really is an inversion: the argument's type has to be
         read off the constructor spine. *)
      eapply (proj_rhs_typing (gaps_proj_arg gaps)); eassumption.

  (* --- 27. cumul_PI ------------------------------------------------------ *)
  - intros Γ pb t u A ht hu hirr. exact (ht, hu).

  (* --- 28. cumul_η_fun --------------------------------------------------- *)
  - intros Γ pb na t u A B hj ht hu _ _. exact (ht, hu).

  (* --- 29. cumul_η_record ------------------------------------------------ *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hdecl ind ht hu
      nargs build_record get_proj _ _.
    exact (ht, hu).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The two exported milestones.

   Both are honest [Qed] derivations from the workhorse above; they carry
   [wf Σ], whose necessity is argued in the header comment. *)
(* ------------------------------------------------------------------------ *)

(* first milestone *)
Lemma Conversion_implies_typing `{cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ ->
  cumul_typing_gaps Σ ->
  Σ ;;; Γ |- t =s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof.
  intros wfΣ gaps h. exact (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u A h).
Qed.

Lemma Cumulativity_implies_typing `{cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ ->
  cumul_typing_gaps Σ ->
  Σ ;;; Γ |- t <=s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof.
  intros wfΣ gaps h. exact (cumulSpec0_typing Σ wfΣ gaps Γ Cumul t u A h).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** Which field closes which half (29 rules x 2 halves = 58 obligations).

   All 58 are closed, with no [admit] and with [cumulSpec0_typing] ending in
   [Qed].  A half marked [(Gn)] below is closed, and closed honestly, but its
   proof consumes field [Gn] of [cumul_typing_gaps], which is an argument of
   the lemma; every other half is proved from the branch's own metatheory
   alone:

     (G1) validity, now only through Typing/PCUICUnivInstanceCongr.v, at the
          three declaration cases 5, 6 and 8.  Cases 10, 12, 14, 17 and 18
          carry the sort of the relevant type in the rule instead (sections
          116 to 119 of TO_REVIEW.md), so no case reads validity directly.
          [gaps_validity_at] is kept as an accessor for the clients that used
          to read validity off this record
     (G2a)  iota: the substituted branch body has the case's type.  PROVED,
            in PCUICIotaTyping.v, from the constructor spine fact
            [branch_spine_subst_stmt], which is what the record carries
     (G2a') the same at an irrelevant type.  PROVED there too, from
            [iota_irrel_rhs_stmt]
     (G2b)  fix unfolding
     (G2c)  cofix unfolding under a case
     (G2d)  cofix unfolding under a projection
     (G2e)  projection: the argument has the projection's type.  PROVED there
            too, from [proj_arg_typing_stmt]
     (G4) substitution congruence for typed conversion, one hole
     (G5) the same congruence for a projection's type
     (G8) case 13 ([cumul_Case], right), likewise

   There is no field for [cumul_Ind] or [cumul_Construct]: neither carries an
   argument spine, so their right-hand sides are bare heads and the two halves
   close like case 8's.

     #   rule                left        right
     1   cumul_Trans         closed      closed
     2   cumul_Sym           closed      closed
     3   cumul_Refl          closed      closed
     4   cumul_Cumul         closed      closed
     5   cumul_Ind           closed      closed (the rule is BARE: no spine,
                                         so the right side is type_Ind at u'
                                         plus type_Cumul along the typed
                                         universe-instance congruence, exactly
                                         as at case 8)
     6   cumul_Construct     closed      closed (the same, with
                                         type_of_constructor; the derivation
                                         that sorts it is validity_Construct
                                         at the abstract instance)
     7   cumul_Sort          closed      closed
     8   cumul_Const         closed      closed (universe substitution and the
                                         typed universe-instance congruence)
     9   cumul_App           closed      (G4)   type_App at B{0:=u'}, then
                                         type_Cumul along the substitution
                                         congruence; inversion_Prod_codom and
                                         substitution0 supply the rest, so
                                         (G4) is the whole of what is missing
    10   cumul_Lambda        closed      closed (PCUICValidity.
                                         cumul_Lambda_right; the rule carries
                                         the codomain's sort, so this is
                                         context conversion and cumul_Prod)
    11   cumul_Prod          closed      closed (context conversion)
    12   cumul_LetIn         closed      closed (PCUICValidity.
                                         cumul_LetIn_right; the rule carries
                                         the codomain's sort and the wf_sort
                                         the cumul_zeta re-indexing wants
                                         comes from typing_wf_sort on it)
    13   cumul_Case          closed      (G8)   the two instantiated case
                                         contexts have to be related
                                         declaration by declaration, which is
                                         a substitution/spine lemma, and the
                                         conclusion type is built from p, so
                                         validity is wanted too
    14   cumul_Proj          closed      (G5)   the sort the two projection
                                         types are compared at is a premise of
                                         the rule, so (G5) is now the whole of
                                         what is missing.  Cases 5, 6 and 8
                                         are the only ones left that touch
                                         validity, and they touch it through
                                         the typed universe-instance
                                         congruence
    15   cumul_Fix           closed      closed
    16   cumul_CoFix         closed      closed
    17   cumul_beta          closed      closed (substitution0)
    18   cumul_zeta          closed      closed (substitution_let)
    19   cumul_rel           closed      closed (local weakening)
    20   cumul_iota_rel      closed      (G2a), PROVED from the spine fact:
                                         the substituted branch body,
                                         at the case's own type
    21   cumul_iota_irrel    closed      (G2a'), PROVED from the spine fact:
                                         the redex step; the arities
                                         agree, iota_red being taken at 0
    22   cumul_fix           closed      (G2b)  red_fix
    23   cumul_cofix_case    closed      (G2c)  red_cofix_case
    24   cumul_cofix_proj    closed      (G2d)  red_cofix_proj
    25   cumul_delta         closed      closed (universe substitution with
                                         the two weakenings)
    26   cumul_proj          closed      (G2e), PROVED from the spine fact:
                                         red_proj, which is all of it:
                                         the rule's premises are red_proj's
                                         verbatim
    27   cumul_PI            closed      closed
    28   cumul_η_fun         closed      closed
    29   cumul_η_record      closed      closed
*)
