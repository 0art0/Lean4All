(* Distributed under the terms of the MIT license. *)

(** * Validity at [type_Proj].

    [PCUICValidity.v] parks five of the sixteen typing rules behind
    [validity_global], the rules whose conclusion type is read off a global
    declaration.  This file closes one of them, [type_Proj]:

      [isType Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])]

    from the premises of the rule.  Upstream gets it from [PCUICInductives.v]
    ([declared_projection_type], [isType_mkApps_Ind_inv],
    [projection_subslet]), a file this branch does not have and whose
    dependencies ([PCUICArities.v], [PCUICSpine.v]) do not compile here.

    ** What is proved and what is assumed

    The argument has three layers, and only the innermost one needs the
    machinery this branch lost.

    1. The stored [pdecl.(proj_type)] is a type in the ABSTRACT instance, in
       the context [projection_context_gen] of the smashed parameters extended
       by the record value.  This is exactly the content of the [on_projections]
       / [on_proj_type] invariant of a record declaration, and reaching it from
       that invariant is the long induction [PCUICInductives.declared_projections],
       which rests on the spine machinery.  It is assumed here, verbatim in
       upstream's shape, as [hProjType].

    2. The arguments of the record type are, reversed, a substitution for the
       smashed parameter context at the instance [u], and [u] is consistent.
       This is upstream's [isType_mkApps_Ind_inv], the inversion of a typing at
       an applied inductive type, which goes through the arity spine of the
       inductive's type.  It is assumed here as [hIndParams], and it mentions
       no projection: it is a statement about an arbitrary inductive.  Note
       that upstream's version takes [isType Σ Γ (mkApps (tInd ind u) args)] as
       a premise, which at the [type_Proj] case of validity is supplied by
       validity's own induction hypothesis on [c]; since the statement below
       takes only the typing of [c], the assumption is phrased over that typing
       instead.

       Upstream's [projection_subslet], which extends that parameter
       substitution by the scrutinee into a substitution for the whole
       projection context, is NOT assumed: it is proved here under the same
       name, from the observation that a smashed context has no let-in, so its
       [to_extended_list] is the reversed sequence of de Bruijn indices and
       substituting [List.rev args] into it returns [args].  This is the only
       place the premise [#|args| = ind_npars mdecl] of [type_Proj] is used.

    3. Everything that turns 1 and 2 into the conclusion: instantiating the
       universes of the declaration, transporting the context along that
       instantiation, weakening to [Γ], and substituting.  That layer is
       PROVED here, from [typing_subst_instance_decl], [weaken_ctx] and
       [isType_subst].

    So the residue is the two [Context] hypotheses [hProjType] and
    [hIndParams].  Nothing is admitted and this file declares no axiom; through
    weakening and substitution it inherits the usual [guard_checking]
    axioms. *)

From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICSubslet PCUICSubstitution
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWeakeningTyp
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** ** The context in which a projection type is stored.

    Both definitions are upstream's ([PCUICInductives.v]), repeated here
    because that file is not in the build.  [projection_context_gen] is the
    context at the abstract instance of the declaration, which is where the
    [on_proj_type] invariant places [pdecl.(proj_type)];
    [projection_context] is its instantiation at a concrete [u]. *)

Definition projection_context_gen (ind : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : context :=
  let u := Instance.of_level_instance (abstract_instance mdecl.(ind_universes)) in
  smash_context [] mdecl.(ind_params) ,,
  vass {| binder_name := nNamed idecl.(ind_name);
          binder_relevance := idecl.(ind_relevance) |}
       (mkApps (tInd ind u) (to_extended_list (smash_context [] mdecl.(ind_params)))).

Definition projection_context (ind : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) : context :=
  smash_context [] mdecl.(ind_params)@[u] ,,
  vass {| binder_name := nNamed idecl.(ind_name);
          binder_relevance := idecl.(ind_relevance) |}
       (mkApps (tInd ind u) (to_extended_list (smash_context [] mdecl.(ind_params)@[u]))).

(** [subst_instance] on a context is a plain map, so it commutes with [,,]. *)
Lemma subst_instance_snoc_vass u (G : context) na T :
  (G ,, vass na T)@[u] = G@[u] ,, vass na T@[u].
Proof. reflexivity. Qed.

(** ** Two syntactic lemmas about assumption contexts.

    They are what lets the record value be added to the parameter substitution
    below without any spine machinery: the parameter context, once smashed,
    holds no let-in, so its [to_extended_list] is just the reversed sequence of
    de Bruijn indices, and substituting a list of the right length into it
    returns that list. *)

Lemma assumption_context_subst_context s k G :
  assumption_context G -> assumption_context (subst_context s k G).
Proof.
  induction 1 as [|na t G ass IH].
  - constructor.
  - rewrite subst_context_snoc. cbn. now constructor.
Qed.

Lemma assumption_context_app_assum G na t :
  assumption_context G -> assumption_context (G ++ [vass na t]).
Proof.
  induction 1; cbn; now repeat constructor.
Qed.

Lemma assumption_context_smash G D :
  assumption_context G -> assumption_context (smash_context G D).
Proof.
  induction D as [|[na [b|] ty] D IH] in G |- *; cbn; auto.
  - intros ass. apply IH. now apply assumption_context_subst_context.
  - intros ass. apply IH. now apply assumption_context_app_assum.
Qed.

Lemma app_cons_assoc_loc {A} (l : list A) (a : A) (l' : list A) :
  l ++ a :: l' = (l ++ [a]) ++ l'.
Proof. induction l; cbn; congruence. Qed.

Lemma map_subst_reln_alt (G : context) (s0 s : list term) k :
  assumption_context G -> #|s0| = k -> #|s| = #|G| ->
  map (subst (s0 ++ s) 0) (reln_alt k G) = s.
Proof.
  induction G as [|d G IH] in s0, s, k |- *.
  - intros _ _ hs. destruct s; [reflexivity|cbn in hs; discriminate].
  - intros ass h0 hs. depelim ass.
    destruct s as [|a s]; [cbn in hs; discriminate|].
    cbn [reln_alt decl_body vass]. cbn [map].
    f_equal.
    + cbn [subst]. rewrite Nat.sub_0_r nth_error_app_ge; [lia|].
      rewrite h0 Nat.sub_diag /=. apply lift0_id.
    + rewrite (app_cons_assoc_loc s0 a s).
      apply IH.
      * exact ass.
      * rewrite length_app h0 /=. lia.
      * cbn in hs. lia.
Qed.

Lemma map_subst_to_extended_list (G : context) (s : list term) :
  assumption_context G -> #|s| = #|G| ->
  map (subst s 0) (to_extended_list G) = List.rev s.
Proof.
  intros ass hs.
  rewrite /to_extended_list /to_extended_list_k reln_alt_eq app_nil_r map_rev.
  f_equal. exact (map_subst_reln_alt G [] s 0 ass eq_refl hs).
Qed.

Section ValidityProj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** The two assumed ingredients.

    Both are statements of [PCUICInductives.v], which is not in this build. *)

(** [PCUICInductives.declared_projection_type].  The stored projection type is
    a type in the abstract instance, in the context of the smashed parameters
    extended by the record value.  Upstream proves it by
    [declared_projections], an [Alli] induction over [ind_projs] that rebuilds
    the argument context of the single constructor one projection at a time;
    every step there goes through [PCUICSpine.v].

    It is not a gap: PCUICProjTypeValid.v PROVES it, unconditionally, as
    [projection_type_valid].  It cannot be discharged here, since that file
    reuses [projection_context_gen] and so has to sit after this one;
    PCUICValidityFull.v applies [projection_type_valid] directly. *)
(** [DISCHARGED].  PROVED as [projection_type_valid] of
    PCUICProjTypeValid.v, which cannot be imported here.  Named so that
    PCUICValidityFull.v takes the same statement rather than restate it; it
    stays in this file because it is phrased over [projection_context_gen]
    just above.  Consumed by PCUICValidityProj (hProjType) and
    PCUICValidityFull (hProjType). *)
Definition ProjTypeStatement : Type :=
  forall (p : projection) mdecl idecl cdecl pdecl,
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  isType (Σ.1, ind_universes mdecl)
    (projection_context_gen p.(proj_ind) mdecl idecl) pdecl.(proj_type).

(** [REDUCTION].  Validity's one remaining residue.  Consumed by
    PCUICValidityProj (hIndParams) and PCUICValidityFull (hIndParams); its
    environment-quantified form is [IndParamsEnvStatement] at the end of this
    file, which is DEFINED as the lift of this. *)
Definition IndParamsStatement : Type :=
  forall Γ (ind : inductive) mdecl idecl u c args,
  declared_inductive Σ ind mdecl idecl ->
  Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
  #|args| = ind_npars mdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u
  × subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u]).

Context (hProjType : ProjTypeStatement).

(** [PCUICInductives.isType_mkApps_Ind_inv], the inversion of a typing at an
    applied inductive type, in the one form this proof uses: the instance is
    consistent, and when the arguments are exactly the parameters they form,
    reversed, a substitution for the smashed parameter context.  Upstream
    reaches it through the arity spine of the inductive's type, hence
    [PCUICArities.v] and [PCUICSpine.v].  Note that upstream's version takes
    [isType Σ Γ (mkApps (tInd ind u) args)] as a premise, which at the
    [type_Proj] case of validity is supplied by validity's own induction
    hypothesis on the scrutinee; since the statement below takes only the
    typing of the scrutinee, the assumption is phrased over that typing
    instead.

    Nothing about projections is assumed here.  The step from this parameter
    substitution to a substitution for the whole [projection_context], which is
    where the record value and [#|args| = ind_npars mdecl] come in, is
    [projection_subslet] below, and it is proved. *)
Context (hIndParams : IndParamsStatement).

(** ** Layer 3, proved. *)

(** Instantiating the abstract instance of the declaration turns
    [projection_context_gen] into [projection_context]: the only occurrence of
    the abstract instance is the head of the record type, and
    [subst_instance_id_mdecl] says a consistent [u] sends it to [u]. *)
Lemma subst_instance_projection_context_gen {ind mdecl idecl u} :
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  (projection_context_gen ind mdecl idecl)@[u] = projection_context ind mdecl idecl u.
Proof.
  intros cu.
  rewrite /projection_context_gen /projection_context.
  rewrite subst_instance_snoc_vass.
  f_equal.
  - now rewrite (subst_instance_smash u mdecl.(ind_params) []).
  - f_equal.
    rewrite subst_instance_mkApps.
    cbn [subst_instance subst_instance_constr].
    (* [subst_instance_id_mdecl] is stated with the class projection, which the
       [cbn] above has already unfolded, so it is folded back by hand. *)
    assert (huid : subst_instance_instance u
              (Instance.of_level_instance (abstract_instance (ind_universes mdecl))) = u)
      by exact (subst_instance_id_mdecl Σ u mdecl cu).
    rewrite huid.
    f_equal.
    rewrite subst_instance_to_extended_list.
    now rewrite (subst_instance_smash u mdecl.(ind_params) []).
Qed.

(** The declaration a projection is read off is in the environment, in the form
    [typing_subst_instance_decl] wants. *)
Lemma declared_projection_lookup {p mdecl idecl cdecl pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  lookup_env Σ.1 (inductive_mind p.(proj_ind)) = Some (InductiveDecl mdecl).
Proof.
  intros isdecl.
  pose proof (declared_projection_to_gen (wfΣ := wfΣ) isdecl) as isdecl'.
  exact (proj1 (proj1 (proj1 isdecl'))).
Qed.

(** The scrutinee completes the parameter substitution into a substitution for
    the whole projection context.  This is where the premise
    [#|args| = ind_npars mdecl] of [type_Proj] is used: it makes the arguments
    exactly as many as the smashed parameters, so substituting them into the
    [to_extended_list] that the record type is applied to gives the arguments
    back, and the scrutinee is already typed at that. *)
Lemma projection_subslet {Γ ind mdecl idecl u c args} :
  declared_inductive Σ ind mdecl idecl ->
  Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
  #|args| = ind_npars mdecl ->
  subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u]) ->
  subslet Σ Γ (c :: List.rev args) (projection_context ind mdecl idecl u).
Proof.
  intros decli hc hlen subsp.
  pose proof (onNpars (on_declared_minductive wfΣ (proj1 decli))) as npars.
  assert (hass : assumption_context (smash_context [] mdecl.(ind_params)@[u]))
    by (apply assumption_context_smash; constructor).
  assert (hlens : #|List.rev args| = #|smash_context [] mdecl.(ind_params)@[u]|).
  { rewrite List.length_rev smash_context_length /= context_assumptions_subst_instance.
    rewrite npars. exact hlen. }
  rewrite /projection_context.
  constructor; [exact subsp|].
  rewrite subst_mkApps /=.
  rewrite (map_subst_to_extended_list _ _ hass hlens) List.rev_involutive.
  exact hc.
Qed.

(** [validity_Proj] below uses [hIndParams] at ONE instance, with the [Γ], [u],
    [c] and [args] of its own premises and no others.  It is stated that way
    here so that the fact is checked rather than read off the proof script: a
    client that has the parameter substitution only at this instance, which is
    what the [type_Proj] case of [typing_ind_env] can supply from its induction
    hypothesis at [c], can use this form. *)
Lemma validity_Proj_at {Γ p c u mdecl idecl cdecl pdecl args} :
  wf_local Σ Γ ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u
  × subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u]) ->
  isType Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
Proof using wfΣ hProjType.
  intros wfΓ isdecl hc hlen [cu subsp].
  pose proof (proj1 (proj1 isdecl)) as decli.
  pose proof (projection_subslet decli hc hlen subsp) as subs.
  (* 1: the stored type is a type at the abstract instance *)
  destruct (hProjType p mdecl idecl cdecl pdecl isdecl) as (_ & s & hs & _).
  cbn in hs.
  (* 3a: instantiate the universes of the declaration *)
  eapply (typing_subst_instance_decl Σ _ _ _ (inductive_mind p.(proj_ind))
            (InductiveDecl mdecl) u) in hs; tea.
  2: exact (declared_projection_lookup isdecl).
  rewrite (subst_instance_projection_context_gen cu) in hs.
  (* 3b: weaken to Γ *)
  eapply (weaken_ctx Γ) in hs; tea.
  (* 3c: substitute the scrutinee and the parameters *)
  eapply isType_subst; [exact subs|].
  now eapply has_sort_isType.
Qed.

(** The form the assembly uses, from the universally quantified statement. *)
Lemma validity_Proj {Γ p c u mdecl idecl cdecl pdecl args} :
  wf_local Σ Γ ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  isType Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
Proof using wfΣ hProjType hIndParams.
  intros wfΓ isdecl hc hlen.
  exact (validity_Proj_at wfΓ isdecl hc hlen
           (hIndParams Γ p.(proj_ind) mdecl idecl u c args
              (proj1 (proj1 isdecl)) hc hlen)).
Qed.

(** The same construction stopped ONE substitution short: the parameters go in,
    the record value does not, so the stored projection type becomes a type
    under the record binder.

    This is what symmetry of the record eta rule needs.  [eta_record_sym_usable]
    of Conversion/PCUICSubstAudit.v has to move a projection comparison from the
    index [subst0 (t :: List.rev args) pdecl.(proj_type)@[u]] to the same with
    [u] in the head slot, and it does so by exhibiting both as instances of ONE
    term under a binder, which is exactly the term below.  [validity_Proj] is
    this lemma followed by [substitution0] at the scrutinee, and nothing here is
    new: the ingredients are the same [hProjType], [hIndParams] and
    [subst_instance_projection_context_gen]. *)
Lemma proj_type_under_record_binder {Γ p c u mdecl idecl cdecl pdecl args} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  ∑ s, Σ ;;; Γ ,, vass {| binder_name := nNamed idecl.(ind_name) ;
                          binder_relevance := idecl.(ind_relevance) |}
                       (mkApps (tInd p.(proj_ind) u) args)
         |- subst (List.rev args) 1 pdecl.(proj_type)@[u] : tSort s.
Proof.
  intros isdecl hc hlen.
  pose proof (proj1 (proj1 isdecl)) as decli.
  pose proof (wfΓ := typing_wf_local hc).
  destruct (hIndParams Γ p.(proj_ind) mdecl idecl u c args decli hc hlen)
    as [cu subsp].
  pose proof (onNpars (on_declared_minductive wfΣ (proj1 decli))) as npars.
  assert (hass : assumption_context (smash_context [] mdecl.(ind_params)@[u]))
    by (apply assumption_context_smash; constructor).
  assert (hlens : #|List.rev args| = #|smash_context [] mdecl.(ind_params)@[u]|).
  { rewrite List.length_rev smash_context_length /= context_assumptions_subst_instance.
    rewrite npars. exact hlen. }
  (* the stored type, at the abstract instance *)
  destruct (hProjType p mdecl idecl cdecl pdecl isdecl) as (_ & s & hs & _).
  cbn in hs.
  eapply (typing_subst_instance_decl Σ _ _ _ (inductive_mind p.(proj_ind))
            (InductiveDecl mdecl) u) in hs; tea.
  2: exact (declared_projection_lookup isdecl).
  rewrite (subst_instance_projection_context_gen cu) in hs.
  eapply (weaken_ctx Γ) in hs; tea.
  eexists.
  (* [projection_context] is the smashed parameters with ONE declaration on
     top, so the parameters can be substituted with that declaration left
     standing as the [Δ] of [substitution] *)
  unfold projection_context in hs.
  eapply (substitution (Δ := [_]) subsp) in hs.
  rewrite subst_context_snoc /subst_decl /map_decl /= in hs.
  rewrite subst_mkApps /= in hs.
  rewrite (map_subst_to_extended_list _ _ hass hlens) List.rev_involutive in hs.
  exact hs.
Qed.

End ValidityProj.

(** The environment-quantified form, written as the LIFT so that the two never
    drift apart.  It lives beside the statement it lifts rather than in
    Conversion/PCUICOpenStatements.v, because PCUICValidityFull.v needs it and
    sits upstream of that file. *)
Definition IndParamsEnvStatement {cf : checker_flags} : Type :=
  forall Σ : global_env_ext, wf Σ -> @IndParamsStatement cf Σ.
