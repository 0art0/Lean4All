(* Distributed under the terms of the MIT license. *)
(* Formerly Conversion/PCUICNormalLegacy.v. *)
(** Weak-head normal forms and reduction used by the legacy conversion proofs.
   Relevance selectors choose the operational cases; irrelevant singleton
   matches use the deep comparison from [PCUICNormal]. The active algorithmic
   judgments are in [PCUICAlgoConv]. Longer notes:
   [proof-commentary-legacy.md#pcuicnormallegacy]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICReduction PCUICGlobalEnv PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(** [PCUICWcbvEval.v], where these two live upstream, is not in this build. *)
Definition isFix (t : term) :=
  match t with tFix _ _ => true | _ => false end.

Definition isFixApp (t : term) := isFix (head t).

(* ========================================================================== *)
(** * Neutral and normal terms                                                *)
(* ========================================================================== *)

Section Normal.
Context {cf : checker_flags} (Σ : global_env_ext).

(** A NEUTRAL term: one whose evaluation is blocked on a variable, an opaque
    constant, or a stuck fixpoint.  Indexed by the local context, because
    whether a [tRel] is blocked depends on whether it has a body there. *)
Inductive whne (Γ : context) : term -> Type :=
| whne_tRel i :
    option_map decl_body (nth_error Γ i) = Some None -> whne Γ (tRel i)
| whne_tConst c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None -> whne Γ (tConst c u)
| whne_tApp f a :
    whne Γ f -> isFixApp f = false -> whne Γ (tApp f a)

(** A stuck fixpoint, in the four ways it can be stuck: no unfolding, too few
    arguments, a recursive argument that is itself neutral, or an IRRELEVANT
    recursive declaration.  The fourth reads its relevance where
    [PCUICNormal.dn_whne_fix_irrel] reads it, off the inductive of the
    recursive argument in the fixpoint's declared telescope, so it is a
    function of [mfix] and [idx] alone.  It needs no normal form premise on
    the argument: [wh_fix] and [wh_fix_arg] both select on the SAME selector
    at [Some Relevant], so neither fires here whatever the argument does. *)
| whne_tFix_undef mfix idx args :
    unfold_fix mfix idx = None -> whne Γ (mkApps (tFix mfix idx) args)
| whne_tFix_short mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = None ->
    whne Γ (mkApps (tFix mfix idx) args)
| whne_tFix_stuck mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a -> whne Γ a ->
    whne Γ (mkApps (tFix mfix idx) args)
| whne_tFix_irrel mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    fix_relevance Σ mfix idx = Some Irrelevant ->
    whne Γ (mkApps (tFix mfix idx) args)

(** A match is blocked on its scrutinee only when it is RELEVANT; the
    irrelevant ones are covered by the two rules below, which mirror
    [PCUICNormal.dn_whne_case_irrel] and [dn_whne_case_empty]. *)
| whne_tCase ci p c brs T :
    typing Σ Γ c T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    whne Γ c -> whne Γ (tCase ci p c brs)

(** An irrelevant singleton match whose deep test REJECTS: it does not fire,
    and no congruence applies to it, so it is stuck.  Note that the scrutinee
    need not be neutral; what blocks the match is the failed comparison of the
    two types, not the shape of the proof. *)
| whne_tCase_irrel ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    normal_form_eqb Σ nl nr = false ->
    whne Γ (tCase ci p c brs)

(** An irrelevant match on an EMPTY inductive: there is no branch to project
    out of, so [wh_iota_irrel] has no reduct to offer and the match is
    stuck. *)
| whne_tCase_empty ci p c mdecl idecl indices :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    whne Γ (tCase ci p c [])
| whne_tProj p c : whne Γ c -> whne Γ (tProj p c)

(** A WEAK HEAD NORMAL FORM: a neutral term, or a value, i.e. a term whose head
    former is a canonical one.  A [tCoFix] application is a value: it is only
    unfolded when a [tCase] or a [tProj] demands it, and those are the
    [wh_cofix_*] rules, not a step of the cofix itself. *)
with whnf (Γ : context) : term -> Type :=
| whnf_ne t : whne Γ t -> whnf Γ t
| whnf_tSort s : whnf Γ (tSort s)
| whnf_tProd na A B : whnf Γ (tProd na A B)
| whnf_tLambda na A t : whnf Γ (tLambda na A t)
| whnf_tInd i u args : whnf Γ (mkApps (tInd i u) args)
| whnf_tConstruct i k u args : whnf Γ (mkApps (tConstruct i k u) args)
| whnf_tCoFix mfix idx args : whnf Γ (mkApps (tCoFix mfix idx) args).

Derive Signature for whne.
Derive Signature for whnf.

Scheme whne_rect' := Induction for whne Sort Type
  with whnf_rect' := Induction for whnf Sort Type.
Combined Scheme whne_whnf_mutrect from whne_rect', whnf_rect'.

End Normal.

(* ========================================================================== *)
(** * The two presentations of weak-head normal forms coincide               *)
(*                                                                            *)
(*  Every rule above mirrors the [dn_whne_*] or [dn_whnf_*] rule of the same   *)
(*  name in [PCUICNormal.normal_derivation], and [deep_type] is the [nj_type]  *)
(*  judgment, so the two notions are interderivable rule by rule.             *)
(* ========================================================================== *)

Section Bridge.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma whne_whnf_to_deep Γ :
  (forall t, whne Σ Γ t -> PCUICNormal.whne Σ Γ t)
  × (forall t, whnf Σ Γ t -> PCUICNormal.whnf Σ Γ t).
Proof.
  apply (whne_whnf_mutrect Σ Γ (fun t _ => PCUICNormal.whne Σ Γ t)
           (fun t _ => PCUICNormal.whnf Σ Γ t));
    unfold PCUICNormal.whne, PCUICNormal.whnf; intros.
  all: try solve
    [ eapply dn_whne_rel; eassumption | eapply dn_whne_const; eassumption
    | eapply dn_whne_app; eassumption | eapply dn_whne_fix_undef; eassumption
    | eapply dn_whne_fix_short; eassumption | eapply dn_whne_fix_stuck; eassumption
    | eapply dn_whne_fix_irrel; eassumption | eapply dn_whne_case; eassumption
    | eapply dn_whne_case_irrel; eassumption | eapply dn_whne_case_empty; eassumption
    | eapply dn_whne_proj; eassumption | eapply dn_whnf_ne; eassumption
    | eapply dn_whnf_sort | eapply dn_whnf_prod | eapply dn_whnf_lambda
    | eapply dn_whnf_ind | eapply dn_whnf_construct | eapply dn_whnf_cofix ].
Qed.

Lemma deep_to_whne_whnf j :
  normal_derivation Σ j ->
  match j return Type with
  | nj_whne Γ t => whne Σ Γ t
  | nj_whnf Γ t => whnf Σ Γ t
  | _ => unit
  end.
Proof.
  intro h. induction h; cbn; try exact tt.
  all: try solve
    [ eapply whne_tRel; eassumption | eapply whne_tConst; eassumption
    | eapply whne_tApp; eassumption | eapply whne_tFix_undef; eassumption
    | eapply whne_tFix_short; eassumption | eapply whne_tFix_stuck; eassumption
    | eapply whne_tFix_irrel; eassumption | eapply whne_tCase; eassumption
    | eapply whne_tCase_irrel; eassumption | eapply whne_tCase_empty; eassumption
    | eapply whne_tProj; eassumption | eapply whnf_ne; eassumption
    | eapply whnf_tSort | eapply whnf_tProd | eapply whnf_tLambda
    | eapply whnf_tInd | eapply whnf_tConstruct | eapply whnf_tCoFix ].
Qed.

Lemma whne_to_deep {Γ t} : whne Σ Γ t -> PCUICNormal.whne Σ Γ t.
Proof. exact ((whne_whnf_to_deep Γ).1 t). Qed.

Lemma whnf_to_deep {Γ t} : whnf Σ Γ t -> PCUICNormal.whnf Σ Γ t.
Proof. exact ((whne_whnf_to_deep Γ).2 t). Qed.

Lemma deep_to_whne {Γ t} : PCUICNormal.whne Σ Γ t -> whne Σ Γ t.
Proof. exact (deep_to_whne_whnf (nj_whne Γ t)). Qed.

Lemma deep_to_whnf {Γ t} : PCUICNormal.whnf Σ Γ t -> whnf Σ Γ t.
Proof. exact (deep_to_whne_whnf (nj_whnf Γ t)). Qed.

End Bridge.

(** Relevance uniqueness connects semantic typing certificates to operational
   selectors. [PCUICRelevanceUnique] derives it from type agreement and
   constructor injectivity; determinism of the selectors themselves does not
   require it. *)
Definition relevance_exclusive `{checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ a T T', typing Σ Γ a T -> typing Σ Γ a T' ->
    is_relevant typing Σ Γ T -> is_irrelevant typing Σ Γ T' -> False.

(** Read a declaration's relevance as a semantic certificate for an applied
   inductive. [whred1_red1] needs this bridge; typed case proofs obtain it
   from their parameter and index spines. *)
Definition ind_relevance_certificate `{checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ind u args w,
    typing Σ Γ w (mkApps (tInd ind u) args) ->
    inductive_relevance Σ ind = Some Relevant ->
    is_relevant typing Σ Γ (mkApps (tInd ind u) args).

(** Connect the recursive argument's semantic relevance to the selector
   computed from the fixpoint's declared telescope.
   [PCUICInjectivity.fix_relevance_certificate_closed] derives this using
   relevance uniqueness. *)
Definition fix_relevance_certificate `{checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ mfix idx args narg fn arg Targ T,
    typing Σ Γ (mkApps (tFix mfix idx) args) T ->
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some arg ->
    typing Σ Γ arg Targ -> is_relevant typing Σ Γ Targ ->
    fix_relevance Σ mfix idx = Some Relevant.

(* Weak-head reduction follows eliminations and leaves binder bodies and
   fixpoint definitions untouched. Irrelevant cases use the deep
   type-comparison guard. *)

Reserved Notation " Σ ;;; Γ |- t ⇝w u " (at level 50, Γ, t, u at next level).

Inductive whred1 `{checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> term -> Type :=

(* --- redexes whose head is a value -------------------------------------- *)

| wh_beta na A b a :
    Σ ;;; Γ |- tApp (tLambda na A b) a ⇝w b {0 := a}

| wh_zeta na b B t :
    Σ ;;; Γ |- tLetIn na b B t ⇝w t {0 := b}

| wh_rel i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    Σ ;;; Γ |- tRel i ⇝w lift0 (S i) body

| wh_delta c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    Σ ;;; Γ |- tConst c u ⇝w subst_instance u body

(* Pin the scrutinee typing to the inductive application determined by the
   predicate. Read relevance from the declaration; typed consumers recover
   its semantic certificate using the case's parameter and index spine. *)
| wh_iota ci c u args p brs br indices T :
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args)
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    (* as [dn_iota]: the match itself is typed *)
    typing Σ Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs) T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs
           ⇝w iota_red ci.(ci_npar) p args br

(* Irrelevant singleton elimination is guarded by deep comparison of the
   return and branch types. [irrelevant_case_data] packages the typing
   conditions; generated projections supply the branch arguments for any
   scrutinee. *)
| wh_iota_irrel ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    normal_form_eqb Σ nl nr = true ->
    Σ ;;; Γ |- tCase ci p c brs ⇝w ic_reduct d

| wh_cofix_case ci p mfix idx args narg fn brs T :
    typing Σ Γ (mkApps (tCoFix mfix idx) args) T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix idx) args) brs
           ⇝w tCase ci p (mkApps fn args) brs

| wh_cofix_proj p mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) ⇝w tProj p (mkApps fn args)

| wh_proj p args u arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ⇝w arg

(** The fixpoint fires at the SMALLEST spine that can fire it, the one whose
    last argument is the recursive one.  Stated at a larger spine the rule
    would overlap with [wh_app], since [mkApps f (args ++ [a])] is
    [tApp (mkApps f args) a]. *)
| wh_fix mfix idx args a narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg ->
    (* The OPERATIONAL selector, as in [PCUICNormal.dn_fix]: the relevance of
       the inductive of the recursive argument in the DECLARED telescope.  It
       is what makes this rule disjoint from [whne_tFix_irrel], and unlike the
       certificate below it does not depend on which type the argument was
       assigned. *)
    fix_relevance Σ mfix idx = Some Relevant ->
    isConstruct_app a = true ->
    (* the structural argument is the last one, and its type is what has to be
       relevant, as in [cumul_fix] *)
    typing Σ Γ a Targ ->
    is_relevant typing Σ Γ Targ ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a ⇝w mkApps fn (args ++ [a])

(* --- congruences, on the spine of an elimination ------------------------- *)

(** Reducing the recursive argument of a fixpoint that is waiting for it.  This
    is the one step that is not leftmost, and it is what makes the strategy
    complete for fixpoints: [red_fix] demands [is_constructor narg args]
    syntactically, so the recursive argument has to be exposed first. *)
| wh_fix_arg mfix idx args a a' narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg ->
    typing Σ Γ a Targ ->
    fix_relevance Σ mfix idx = Some Relevant ->
    Σ ;;; Γ |- a ⇝w a' ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a
           ⇝w tApp (mkApps (tFix mfix idx) args) a'

| wh_app f f' a :
    Σ ;;; Γ |- f ⇝w f' -> Σ ;;; Γ |- tApp f a ⇝w tApp f' a

(** The scrutinee congruence is likewise restricted to a RELEVANT match.  At
    an irrelevant one the match itself either fires by [wh_iota_irrel] or is
    neutral by [whne_tCase_irrel], whatever the scrutinee does; walking into
    the scrutinee there would reintroduce the overlap. *)
| wh_case ci p c c' brs T :
    typing Σ Γ c T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    Σ ;;; Γ |- c ⇝w c' -> Σ ;;; Γ |- tCase ci p c brs ⇝w tCase ci p c' brs

| wh_proj_c p c c' :
    Σ ;;; Γ |- c ⇝w c' -> Σ ;;; Γ |- tProj p c ⇝w tProj p c'

where " Σ ;;; Γ |- t ⇝w u " := (whred1 Σ Γ t u).

Derive Signature for whred1.

(* ========================================================================== *)
(** * Soundness: every strategy step is a reduction step                      *)
(* ========================================================================== *)

Section Sound.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [wh_iota_irrel] now guards on the DEEP TEST, while [red_iota_irrel] still
    guards on a declarative conversion between the two types.  Mapping one
    onto the other is exactly [PCUICNormal.DeepTypeComparisonSound], the
    soundness half of the equi-normalization bridge; it is an open statement,
    so it is a hypothesis here.  Every other rule embeds unconditionally, as
    it did before. *)
Context (hDeepSound : DeepTypeComparisonSound Σ).

(** [wh_iota] does not carry the [is_relevant] certificate [red_iota_rel] asks
    for, so it is rebuilt here from the operational selector. *)
Context (hIndRel : ind_relevance_certificate Σ).

(** [red1]'s congruence for an application reduces the head, so a step inside
    the last argument of a spine has to be rebuilt as [app_red_r]. *)
Lemma whred1_red1 {Γ t v} : Σ ;;; Γ |- t ⇝w v -> red1 Σ Γ t v.
Proof using hDeepSound hIndRel.
  induction 1.
  - (* wh_beta *) apply red_beta.
  - (* wh_zeta *) apply red_zeta.
  - (* wh_rel *) now apply red_rel.
  - (* wh_delta *) now eapply red_delta.
  - (* wh_iota: the certificate comes from the selector *)
    eapply red_iota_rel; tea. now eapply hIndRel.
  - (* wh_iota_irrel.  The data supplies every premise of [red_iota_irrel]
       with [params] instantiated to [p.(pparams)]; the conversion premise is
       what the deep test buys through [hDeepSound]. *)
    eapply (red_iota_irrel _ _ ci d.(ic_mdecl) d.(ic_idecl) d.(ic_cdecl)
              p.(pparams) d.(ic_indices) c p brs d.(ic_branch) d.(ic_sort)).
    + exact d.(ic_scrutinee).
    + exact d.(ic_irrelevant).
    + rw d.(ic_one_constructor). reflexivity.
    + exact (f_equal (fun bs => nth_error bs 0) d.(ic_one_branch)).
    + exact (hDeepSound _ _ _ _ _ _ d0 d1 e).
  - (* wh_cofix_case *) now eapply red_cofix_case.
  - (* wh_cofix_proj *) now eapply red_cofix_proj.
  - (* wh_proj *) now eapply red_proj.
  - (* wh_fix *)
    assert (espine : tApp (mkApps (tFix mfix idx) args) a
                     = mkApps (tFix mfix idx) (args ++ [a]))
      by (rw mkApps_app //).
    rw espine.
    assert (hn : narg = #|args|) by (symmetry; assumption).
    assert (hnth : nth_error (args ++ [a]) narg = Some a)
      by (rw nth_error_app2; [lia|]; rw hn Nat.sub_diag //).
    eapply red_fix; tea.
    unfold is_constructor. rw hnth //.
  - (* wh_fix_arg *) now apply app_red_r.
  - (* wh_app *) now apply app_red_l.
  - (* wh_case *) now apply case_red_discr.
  - (* wh_proj_c *) now apply proj_red.
Qed.

End Sound.

(* ========================================================================== *)
(** * Values do not step                                                      *)
(*                                                                            *)
(*  Every redex rule of [whred1] requires a value in head position, so these   *)
(*  are what make the redex rules and the congruences disjoint.  They are      *)
(*  stated on a spine, and proved by induction on it from the right, since     *)
(*  [mkApps f (args ++ [a])] is [tApp (mkApps f args) a] and the congruence     *)
(*  rules are stated on [tApp].                                                *)
(* ========================================================================== *)

Section NoStep.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Inversion of a step at an application: the head is a lambda, or a fixpoint
    waiting for its last argument, or the head itself steps. *)
Lemma whred1_tApp_inv {Γ f a v} :
  Σ ;;; Γ |- tApp f a ⇝w v ->
  (∑ na A b, f = tLambda na A b)
  + (∑ mfix idx args narg fn,
       (f = mkApps (tFix mfix idx) args)
       × (unfold_fix mfix idx = Some (narg, fn)) × (#|args| = narg))
  + (∑ f', Σ ;;; Γ |- f ⇝w f').
Proof using Type.
  intro h. depelim h.
  - left; left. now do 3 eexists.
  - left; right. now do 5 eexists.
  - left; right. now do 5 eexists.
  - right. now eexists.
Qed.

(** The head former of a term that steps is never a canonical one.  Proved once,
    by induction on the derivation, and every "this spine does not step" fact
    below is an instance: [head] is stable under application
    ([head_mkApps]), which is exactly what the congruence cases need. *)
Definition value_former (t : term) : bool :=
  match t with
  | tConstruct _ _ _ | tCoFix _ _ | tInd _ _
  | tSort _ | tProd _ _ _ => true
  | _ => false
  end.

Definition value_head (t : term) : bool := value_former (head t).

Lemma whred1_not_value_head {Γ t v} : Σ ;;; Γ |- t ⇝w v -> value_head t = false.
Proof using Type.
  induction 1; unfold value_head in *;
    rw ?head_tapp ?head_mkApps //=.
Qed.

Lemma value_head_mkApps {f args} : ~~ isApp f -> head (mkApps f args) = f.
Proof using Type.
  intro hf. rw head_mkApps /head /decompose_app atom_decompose_app //.
Qed.

Lemma whred1_mkApps_nostep {Γ f args v} :
  ~~ isApp f -> value_former f = true ->
  Σ ;;; Γ |- mkApps f args ⇝w v -> False.
Proof using Type.
  intros hf hv h.
  pose proof (e := whred1_not_value_head h).
  unfold value_head in e. rw (value_head_mkApps hf) in e.
  congruence.
Qed.

(** The four canonical heads the strategy has to rule out. *)
Lemma whred1_tConstruct {Γ i k u args v} :
  Σ ;;; Γ |- mkApps (tConstruct i k u) args ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tConstruct i k u) (args := args) eq_refl eq_refl).
Qed.

Lemma whred1_tCoFix {Γ mfix idx args v} :
  Σ ;;; Γ |- mkApps (tCoFix mfix idx) args ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tCoFix mfix idx) (args := args) eq_refl eq_refl).
Qed.

Lemma whred1_tInd {Γ i u args v} :
  Σ ;;; Γ |- mkApps (tInd i u) args ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tInd i u) (args := args) eq_refl eq_refl).
Qed.

Lemma whred1_tSort {Γ s v} : Σ ;;; Γ |- tSort s ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tSort s) (args := []) eq_refl eq_refl).
Qed.

Lemma whred1_tProd {Γ na A B v} : Σ ;;; Γ |- tProd na A B ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tProd na A B) (args := []) eq_refl eq_refl).
Qed.

(** [tPrim] is not a value in head position, not being a weak head normal form
    at all; it simply matches no rule. *)
Lemma whred1_tPrim {Γ p v} : Σ ;;; Γ |- tPrim p ⇝w v -> False.
Proof using Type. intro h. depelim h. Qed.

(** A bare lambda and a bare fixpoint do not step either; unlike the above they
    are not values in head position, they simply match no rule. *)
Lemma whred1_tLambda {Γ na A b v} : Σ ;;; Γ |- tLambda na A b ⇝w v -> False.
Proof using Type. intro h. depelim h. Qed.

Lemma whred1_tFix_bare {Γ mfix idx v} : Σ ;;; Γ |- tFix mfix idx ⇝w v -> False.
Proof using Type. intro h. depelim h. Qed.

(** A fixpoint that has not yet been given its recursive argument is stuck. *)
Lemma whred1_tFix_short {Γ mfix idx args narg fn v} :
  unfold_fix mfix idx = Some (narg, fn) -> #|args| <= narg ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intros hu. revert v. induction args using rev_ind; intros v hlen h.
  - cbn in h. exact (whred1_tFix_bare h).
  - rw length_app /= in hlen.
    rw mkApps_app /= in h.
    destruct (whred1_tApp_inv h)
      as [[(na & A & bd & e)|(mfix2 & idx2 & args2 & narg2 & fn2 & e & hu2 & hlen2)]|(f' & hf')].
    + exfalso. pose proof (e' := f_equal head e).
      rw (value_head_mkApps (f := tFix mfix idx) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
      noconf hhd. rw hu in hu2. noconf hu2. subst args2. lia.
    + eapply IHargs; [|exact hf']. lia.
Qed.

End NoStep.

(* ========================================================================== *)
(** * Determinism                                                             *)
(*                                                                            *)
(*  From any term at most one step is possible.  This is the whole point of    *)
(*  the strategy: it replaces confluence of [red1], and it is what makes the   *)
(*  weak head normal form of a term unique.                                    *)
(* ========================================================================== *)

(** [wf Σ] is needed only for [wh_delta]: [declared_constant] is membership in
    the declaration list, so two declarations for the same name coincide only
    because a well formed environment has no duplicate names.

    Nothing else is needed, and in particular not [relevance_exclusive]:
    [wh_iota] and [wh_iota_irrel] are separated by the OPERATIONAL selector
    [inductive_relevance], a function of the case info alone that needs no
    typing argument, rather than by the relevance of the scrutinee's TYPE.
    This is the same trade
    [PCUICNormalReduction.normal_derivation_step_deterministic] makes. *)
Section Determinism.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma whred1_det {Γ t v v'} :
  Σ ;;; Γ |- t ⇝w v -> Σ ;;; Γ |- t ⇝w v' -> v = v'.
Proof using wfΣ.
  intro h. revert v'. induction h; intros v' h'.

  - (* wh_beta *)
    depelim h'.
    + reflexivity.
    + (* wh_fix: the head would be both a lambda and a fixpoint spine *)
      exfalso. pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + (* wh_fix_arg: same clash *)
      exfalso. pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + exfalso. eapply whred1_tLambda; eassumption.

  - (* wh_zeta *) now depelim h'.
  - (* wh_rel *) depelim h'. congruence.
  - (* wh_delta *)
    depelim h'.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.

  - (* wh_iota *)
    depelim h'.
    + (* another iota: the spine, hence the branch, is determined *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. congruence.
    + (* wh_iota_irrel on the same match: the two selectors disagree *)
      exfalso. pose proof (ic_relevance d). congruence.
    + (* cofix in a case: the scrutinee cannot be both *)
      exfalso. pose proof (e' := f_equal head H).
      rw !(value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rw (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* the scrutinee steps *) exfalso. eapply whred1_tConstruct; eassumption.

  - (* wh_iota_irrel.  Every competing rule is a RELEVANT match, so the
       selector settles all three; against another [wh_iota_irrel] the reduct
       is a function of the case syntax alone, whatever typing data and
       normalization witnesses the two derivations carry. *)
    depelim h'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + apply irrelevant_case_reduct_unique.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (ic_relevance d). congruence.

  - (* wh_cofix_case *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rw (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + (* another cofix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. eapply whred1_tCoFix; eassumption.

  - (* wh_cofix_proj *)
    depelim h'.
    + (* another cofix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'.
      rw (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'. discriminate e'.
    + exfalso. eapply whred1_tCoFix; eassumption.

  - (* wh_proj *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rw (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* another projection at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. eapply whred1_tConstruct; eassumption.

  - (* wh_fix *)
    depelim h'.
    + (* beta: impossible, see the [wh_beta] case *)
      exfalso. pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + (* another fix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. congruence.
    + (* the recursive argument steps, but it is a constructor *)
      exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with hc : isConstruct_app _ = true |- _ =>
        unfold isConstruct_app in hc;
        destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc;
        destruct hd; try discriminate hc end.
      pose proof (ha := decompose_app_inv eda). subst a.
      eapply whred1_tConstruct; eassumption.
    + (* the head steps, but a fixpoint waiting for its argument does not *)
      exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.

  - (* wh_fix_arg *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with hc : isConstruct_app _ = true |- _ =>
        unfold isConstruct_app in hc;
        destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc;
        destruct hd; try discriminate hc end.
      pose proof (ha := decompose_app_inv eda). subst a.
      eapply whred1_tConstruct; eassumption.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. f_equal. now apply IHh.
    + exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.

  - (* wh_app *)
    depelim h'.
    + exfalso. eapply whred1_tLambda; eassumption.
    + exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.
    + exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.
    + f_equal. now apply IHh.

  - (* wh_case: the match is relevant, so [wh_iota_irrel] cannot fire on it *)
    depelim h'.
    + exfalso. eapply whred1_tConstruct; eassumption.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. eapply whred1_tCoFix; eassumption.
    + f_equal. now apply IHh.

  - (* wh_proj_c *)
    depelim h'.
    + exfalso. eapply whred1_tCoFix; eassumption.
    + exfalso. eapply whred1_tConstruct; eassumption.
    + f_equal. now apply IHh.
Qed.

End Determinism.

(* ========================================================================== *)
(** * A weak head normal form does not step                                   *)
(*                                                                            *)
(*  With [whred1_det] this is what makes the weak head normal form of a term   *)
(*  unique, which is the property [cc_red] needs and the reason this file      *)
(*  exists.                                                                    *)
(* ========================================================================== *)

Section NoStepWhnf.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [IrrelevantCaseTestConsistent] (PCUICNormal.v) is what separates
    [whne_tCase_irrel] from [wh_iota_irrel].  The two fire on the SAME match
    and differ only in the outcome of the deep test, so they are disjoint
    exactly when repeated tests of one match agree, whatever typing data and
    normalization witnesses each side happens to carry.  This is the same
    premise [PCUICNormalReduction.normal_derivation_nostep] takes, for the
    same reason. *)
Context {hTest : IrrelevantCaseTestConsistent Σ}.

(** A neutral term has no canonical head former.  Same shape as
    [whred1_not_value_head], and it is what rules out a constructor or a cofix
    spine as the scrutinee of a neutral [tCase] or [tProj]. *)
Lemma whne_not_value_head {Γ t} : whne Σ Γ t -> value_former (head t) = false.
Proof using Type.
  induction 1; try (rw ?head_tapp //=).
  all: rw (value_head_mkApps (f := tFix _ _) eq_refl) //.
Qed.

Lemma whne_mkApps_value {Γ f args} :
  ~~ isApp f -> value_former f = true -> whne Σ Γ (mkApps f args) -> False.
Proof using Type.
  intros hf hv h.
  pose proof (e := whne_not_value_head h).
  rw (value_head_mkApps hf) in e. congruence.
Qed.

Lemma whne_tConstruct_False {Γ i k u args} :
  whne Σ Γ (mkApps (tConstruct i k u) args) -> False.
Proof using Type.
  exact (whne_mkApps_value (f := tConstruct i k u) (args := args) eq_refl eq_refl).
Qed.

Lemma whne_tCoFix_False {Γ mfix idx args} :
  whne Σ Γ (mkApps (tCoFix mfix idx) args) -> False.
Proof using Type.
  exact (whne_mkApps_value (f := tCoFix mfix idx) (args := args) eq_refl eq_refl).
Qed.

Lemma whne_not_isConstruct_app {Γ a} : whne Σ Γ a -> isConstruct_app a = false.
Proof using Type.
  intro h. pose proof (e := whne_not_value_head h).
  unfold isConstruct_app, head in *.
  destruct (decompose_app a).1; cbn in *; congruence.
Qed.

(** A fixpoint with no unfolding is stuck at any spine. *)
Lemma whred1_tFix_undef {Γ mfix idx args v} :
  unfold_fix mfix idx = None ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intro hu. revert v. induction args using rev_ind; intros v h.
  - cbn in h. exact (whred1_tFix_bare h).
  - rw mkApps_app /= in h. depelim h.
    + pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + now eapply IHargs.
Qed.

(** A fixpoint whose recursive declaration is IRRELEVANT is stuck at any
    spine, and for a purely operational reason: [wh_fix] and [wh_fix_arg] both
    select on [fix_relevance] at [Some Relevant], so neither applies, whatever
    the arguments look like.  This is why [whne_tFix_irrel] needs no normal
    form premise on the recursive argument, and why the no step theorem below
    does not need [relevance_exclusive]. *)
Lemma whred1_tFix_irrel {Γ mfix idx args v} :
  fix_relevance Σ mfix idx = Some Irrelevant ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intro hfr. revert v. induction args using rev_ind; intros v h.
  - cbn in h. exact (whred1_tFix_bare h).
  - rw mkApps_app /= in h. depelim h.
    + pose proof (e' := f_equal head H).
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + now eapply IHargs.
Qed.

(** A fixpoint whose recursive argument is present but stuck is itself stuck.
    The two hypotheses on that argument are what the [whne_tFix_stuck] case of
    the induction below supplies from its own induction hypothesis. *)
Lemma whred1_tFix_stuck {Γ mfix idx narg fn a} :
  unfold_fix mfix idx = Some (narg, fn) ->
  (forall w, Σ ;;; Γ |- a ⇝w w -> False) ->
  (* [wh_fix] cannot fire at this argument.  A NEUTRAL argument closes this
     because it is not constructor headed; an argument of IRRELEVANT type
     closes it because relevance and irrelevance are exclusive. *)
  (forall Targ, typing Σ Γ a Targ -> is_relevant typing Σ Γ Targ ->
     isConstruct_app a = true -> False) ->
  forall args v, nth_error args narg = Some a ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intros hu hns hnc args. induction args using rev_ind; intros v hnth h.
  - now rw nth_error_nil in hnth.
  - rw mkApps_app /= in h.
    (* where the recursive argument sits in [args ++ [x]] *)
    destruct (Nat.lt_total narg #|args|) as [hlt|[heq|hgt]].
    + (* strictly inside [args]: the head is already stuck, by induction *)
      rw nth_error_app1 in hnth; [assumption|].
      depelim h.
      * pose proof (e' := f_equal head H).
        rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
        cbn in e'. discriminate e'.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with hu2 : unfold_fix _ _ = Some _ |- _ =>
          rw hu in hu2; noconf hu2 end. lia.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with hu2 : unfold_fix _ _ = Some _ |- _ =>
          rw hu in hu2; noconf hu2 end. lia.
      * now eapply IHargs.
    + (* it is the last argument: the fixpoint would fire here *)
      subst narg. rw nth_error_app2 in hnth; [lia|].
      rw Nat.sub_diag /= in hnth. noconf hnth.
      depelim h.
      * pose proof (e' := f_equal head H).
        rw (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
        cbn in e'. discriminate e'.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with
        | ht : typing Σ Γ ?y _, hr : is_relevant _ _ Γ _,
          hc : isConstruct_app ?y = true |- _ => exact (hnc _ ht hr hc)
        end.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0. now eapply hns.
      * eapply whred1_tFix_short; [exact hu| |eassumption]. lia.
    + (* beyond the spine: there is no such argument *)
      exfalso. rw nth_error_app2 in hnth; [lia|].
      destruct (narg - #|args|) as [|k] eqn:ek; [lia|].
      cbn in hnth. destruct k; cbn in hnth; discriminate.
Qed.

(** Three small inversions.  Each is a [depelim] whose fixpoint cases are
    discharged by the head clash, which is why they are worth stating once. *)
Ltac whne_fix_head_clash :=
  exfalso;
  match goal with
  | H : mkApps (tFix _ _) _ = _ |- _ =>
      pose proof (f_equal head H) as e';
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e';
      cbn in e'; discriminate e'
  | H : _ = mkApps (tFix _ _) _ |- _ =>
      pose proof (f_equal head (eq_sym H)) as e';
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e';
      cbn in e'; discriminate e'
  end.

Lemma whne_tConst_instance {Γ c u u'} :
  whne Σ Γ (tConst c u) -> whne Σ Γ (tConst c u').
Proof using Type.
  intro h. depelim h.
  1: eapply whne_tConst; eassumption.
  all: whne_fix_head_clash.
Qed.

(** Only a RELEVANT match is blocked on its scrutinee.  The two irrelevant
    rules say nothing about [c], so the hypothesis is not incidental: without
    it the statement is false. *)
Lemma whne_tCase_inv {Γ ci p c brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  whne Σ Γ (tCase ci p c brs) -> whne Σ Γ c.
Proof using Type.
  intros hr h. depelim h; try whne_fix_head_clash.
  - assumption.
  - exfalso. pose proof (ic_relevance d). congruence.
  - exfalso. congruence.
Qed.

Lemma whne_tProj_inv {Γ p c} : whne Σ Γ (tProj p c) -> whne Σ Γ c.
Proof using Type.
  intro h. depelim h; try whne_fix_head_clash; assumption.
Qed.

Lemma whne_tFix_bare {Γ mfix idx} : whne Σ Γ (tFix mfix idx).
Proof using Type.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:hu.
  - eapply (whne_tFix_short _ _ _ _ [] narg fn); [exact hu|].
    now rw nth_error_nil.
  - eapply (whne_tFix_undef _ _ _ _ []). exact hu.
Qed.

(** A lambda is not neutral.  Only the three fixpoint constructors survive
    [depelim], and each of them puts a [tFix] in head position. *)
Lemma whne_tLambda_False {Γ na A b} : whne Σ Γ (tLambda na A b) -> False.
Proof using Type.
  intro h. depelim h.
  all: pose proof (e' := f_equal head H);
       rw (value_head_mkApps (f := tFix _ _) eq_refl) in e';
       cbn in e'; discriminate e'.
Qed.

(** The head formers a weak head normal form can have, [value_former] plus
    [tLambda].  A lambda is a normal form but it is not a value in head
    position: [tApp (tLambda ..) a] steps, which is why [value_former], the
    predicate behind "does not step", leaves it out. *)
Definition whnf_former (t : term) : bool :=
  match t with
  | tSort _ | tProd _ _ _ | tLambda _ _ _
  | tInd _ _ | tConstruct _ _ _ | tCoFix _ _ => true
  | _ => false
  end.

Lemma whne_not_whnf_former {Γ t} : whne Σ Γ t -> whnf_former (head t) = false.
Proof using Type.
  induction 1; try (rw ?head_tapp //=).
  all: rw (value_head_mkApps (f := tFix _ _) eq_refl) //.
Qed.

Lemma whne_tInd_False {Γ i u args} :
  whne Σ Γ (mkApps (tInd i u) args) -> False.
Proof using Type.
  exact (whne_mkApps_value (f := tInd i u) (args := args) eq_refl eq_refl).
Qed.

(** The canonical heads that are not spines: a sort, a product and a primitive
    are not neutral either. *)
Lemma whne_tSort_False {Γ s} : whne Σ Γ (tSort s) -> False.
Proof using Type.
  intro h. pose proof (e := whne_not_whnf_former h). cbn in e. discriminate e.
Qed.

Lemma whne_tProd_False {Γ na A B} : whne Σ Γ (tProd na A B) -> False.
Proof using Type.
  intro h. pose proof (e := whne_not_whnf_former h). cbn in e. discriminate e.
Qed.

(** The converse, and the shape the progress proof reads off a normal form:
    a normal form whose head is not canonical is neutral. *)
Lemma whnf_whne {Γ t} : whnf Σ Γ t -> whnf_former (head t) = false -> whne Σ Γ t.
Proof using Type.
  destruct 1 as [t hn|s|na A B|na A b|i u args|i k u args|mfix idx args];
    intro hv; [assumption|..].
  all: exfalso; revert hv.
  1-3: cbn; congruence.
  1: rw (value_head_mkApps (f := tInd _ _) eq_refl) //.
  1: rw (value_head_mkApps (f := tConstruct _ _ _) eq_refl) //.
  rw (value_head_mkApps (f := tCoFix _ _) eq_refl) //.
Qed.

(** A normal form with a lambda head IS a lambda: an application whose head is
    a lambda is a beta redex, hence not normal. *)
Lemma whnf_tLambda_inv {Γ f na A b} :
  whnf Σ Γ f -> head f = tLambda na A b -> f = tLambda na A b.
Proof using Type.
  intros h e. destruct h as [t hn|s|na' A' B'|na' A' b'|i u args|i k u args|mfix idx args].
  - exfalso. pose proof (e' := whne_not_whnf_former hn).
    rw e in e'. discriminate e'.
  - cbn in e; discriminate e.
  - cbn in e; discriminate e.
  - cbn in e. congruence.
  - rw (value_head_mkApps (f := tInd _ _) eq_refl) in e. discriminate e.
  - rw (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e. discriminate e.
  - rw (value_head_mkApps (f := tCoFix _ _) eq_refl) in e. discriminate e.
Qed.

(** The two halves are one mutual induction: the fourth stuck-fixpoint case
    of [whne] carries a [whnf] premise, and what it needs of that argument is
    exactly that a normal form does not step. *)
Lemma whne_whnf_whred1 Γ :
  (forall t, whne Σ Γ t -> forall v, Σ ;;; Γ |- t ⇝w v -> False)
  × (forall t, whnf Σ Γ t -> forall v, Σ ;;; Γ |- t ⇝w v -> False).
Proof using wfΣ hTest.
  apply (whne_whnf_mutrect Σ Γ
    (fun t _ => forall v, Σ ;;; Γ |- t ⇝w v -> False)
    (fun t _ => forall v, Σ ;;; Γ |- t ⇝w v -> False)); cbn.

  - (* whne_tRel: the variable has no body *)
    intros i e v h. depelim h. rw e in e0. discriminate e0.
  - (* whne_tConst: the constant has no body *)
    intros c u decl d e v h. depelim h.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.

  - (* whne_tApp: the head is neutral and not a fixpoint spine *)
    intros f a hn IH e v h. depelim h.
    + (* beta: a lambda is not neutral *) exfalso. now eapply whne_tLambda_False.
    + exfalso. unfold isFixApp in e.
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e. discriminate e.
    + exfalso. unfold isFixApp in e.
      rw (value_head_mkApps (f := tFix _ _) eq_refl) in e. discriminate e.
    + now eapply IH.

  - (* whne_tFix_undef *) intros mfix idx args hu v h.
    now eapply whred1_tFix_undef.
  - (* whne_tFix_short *) intros mfix idx args narg fn hu hn v h.
    eapply whred1_tFix_short; [exact hu| |exact h]. now apply nth_error_None.
  - (* whne_tFix_stuck: the argument is neutral, hence not constructor headed *)
    intros mfix idx args narg fn a hu hn hna IH v h.
    eapply whred1_tFix_stuck; [exact hu|exact IH| |exact hn|exact h].
    intros Targ _ _ hc.
    pose proof (e := whne_not_isConstruct_app hna). congruence.
  - (* whne_tFix_irrel: the recursive declaration is irrelevant, so neither
       [wh_fix] nor [wh_fix_arg] selects this fixpoint at all *)
    intros mfix idx args narg fn a hu hn hfr v h.
    exact (whred1_tFix_irrel hfr h).

  - (* whne_tCase, at a RELEVANT match.  The scrutinee is neutral, so neither
       iota nor cofix unfolding fires, and [wh_iota_irrel] is excluded by the
       relevance selector rather than by the shape of the scrutinee. *)
    intros ci p c brs T ht hr hn IH v h. depelim h.
    + exfalso. now eapply whne_tConstruct_False.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. now eapply whne_tCoFix_False.
    + now eapply IH.

  - (* whne_tCase_irrel: the deep test REJECTED here.  The only rule that
       applies to an irrelevant match is [wh_iota_irrel], and it needs the
       test to ACCEPT; consistency of the test is exactly what says the two
       outcomes cannot both be reached, with whatever data each side carries. *)
    intros ci p c brs d nl nr hl hr he v h. depelim h.
    all: exfalso.
    2: { pose proof (hTest _ _ _ _ _ d d0 nl nr _ _ hl hr d1 d2) as eq.
         rw he e in eq. discriminate eq. }
    all: pose proof (ic_relevance d); congruence.

  - (* whne_tCase_empty: an irrelevant match on an empty inductive.  Again
       only [wh_iota_irrel] applies, and its [ic_one_branch] says the branch
       list is a singleton, which the empty one is not. *)
    intros ci p c mdecl idecl indices hd hc ht hirr v h. depelim h.
    all: exfalso.
    2: { pose proof (ic_one_branch d) as h1. discriminate h1. }
    all: congruence.

  - (* whne_tProj *)
    intros p c hn IH v h. depelim h.
    + exfalso. now eapply whne_tCoFix_False.
    + exfalso. now eapply whne_tConstruct_False.
    + now eapply IH.

  (* --- the [whnf] half ------------------------------------------------- *)
  - intros t hn IH v h. now eapply IH.
  - intros s v h. exact (whred1_tSort h).
  - intros na A B v h. exact (whred1_tProd h).
  - intros na A t v h. exact (whred1_tLambda h).
  - intros i u args v h. exact (whred1_tInd h).
  - intros i k u args v h. exact (whred1_tConstruct h).
  - intros mfix idx args v h. exact (whred1_tCoFix h).
Qed.

Lemma whne_whred1 {Γ t v} : whne Σ Γ t -> Σ ;;; Γ |- t ⇝w v -> False.
Proof using wfΣ hTest. intro hn. exact (fst (whne_whnf_whred1 Γ) t hn v). Qed.

(** The theorem this file is for: a weak head normal form does not step, so with
    [whred1_det] a term has at most one weak head normal form. *)
Lemma whnf_whred1 {Γ t v} : whnf Σ Γ t -> Σ ;;; Γ |- t ⇝w v -> False.
Proof using wfΣ hTest. intro hf. exact (snd (whne_whnf_whred1 Γ) t hf v). Qed.

End NoStepWhnf.

(* ========================================================================== *)
(** * A term has at most one weak head normal form                            *)
(*                                                                            *)
(*  The theorem this file exists for.  It is what [cd_ne] of (O4) needs, and  *)
(*  it replaces confluence of [red1] there.                                   *)
(* ========================================================================== *)

Section Unique.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hTest : IrrelevantCaseTestConsistent Σ}.

Inductive whred (Γ : context) : term -> term -> Type :=
| whred_refl t : whred Γ t t
| whred_step t v u : Σ ;;; Γ |- t ⇝w v -> whred Γ v u -> whred Γ t u.

Lemma whnf_unique {Γ t u v} :
  whred Γ t u -> whnf Σ Γ u -> whred Γ t v -> whnf Σ Γ v -> u = v.
Proof using wfΣ hTest.
  intros h. revert v. induction h as [t|t w u r _ ih]; intros v hu h' hv.
  - (* [t] is already normal, so the other sequence is empty too *)
    depelim h'; [reflexivity|].
    exfalso. exact (whnf_whred1 (hTest := hTest) hu w).
  - depelim h'.
    + exfalso. exact (whnf_whred1 (hTest := hTest) hv r).
    + (* both sequences take a step, and the step is the same one *)
      pose proof (e := whred1_det r w0). subst.
      exact (ih _ hu h' hv).
Qed.

End Unique.

(* ========================================================================== *)
(** * Moving a normal form, and a strategy step, to another context           *)
(*                                                                            *)
(*  Weak head reduction is context sensitive in exactly one place, [wh_rel],   *)
(*  which unfolds the body stored at a variable, and [whne_tRel] is blocked    *)
(*  in exactly one place, when there is no such body.  So the condition a      *)
(*  context change has to satisfy is that it store the SAME BODIES; the types  *)
(*  may move, which is what the conversion clients need.                        *)
(* ========================================================================== *)

(** [ctx_bodies_eq] and its three lemmas live in Conversion/PCUICNormal.v,
    since the deep relation reads bodies at [dn_rel] and [dn_whne_rel] for
    exactly the same reason and its own context-change theorem needs them. *)

Section ContextChange.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The test of an irrelevant match moves along the context change up to
    equality of the compared booleans. Its proof needs soundness and
    completeness of the deep comparison, which come later in the
    development ([PCUICAlgoConvInversion.irrelevant_test_move]), so
    the legacy context change takes it as a parameter. *)
Context (hTestMove : IrrelevantTestMoveStatement Σ).

(** Transport the deep-test witnesses with [hTestMove]. Prove neutrality
   and weak-head normality together because stuck fixpoints contain normality
   premises; their typing premises require decorated context conversion. *)
Lemma whne_whnf_ctx {Γ Δ} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  (forall t, whne Σ Γ t -> whne Σ Δ t) × (forall t, whnf Σ Γ t -> whnf Σ Δ t).
Proof using wfΣ hTestMove.
  intros hc hw hb.
  apply (whne_whnf_mutrect Σ Γ (fun t _ => whne Σ Δ t) (fun t _ => whnf Σ Δ t));
    cbn.
  - intros i e. apply whne_tRel. now rw (hb i).
  - intros c u decl d e. now eapply whne_tConst.
  - intros f a _ IH e. now apply whne_tApp.
  - intros mfix idx args hu. now eapply whne_tFix_undef.
  - intros mfix idx args narg fn hu hn. now eapply whne_tFix_short.
  - intros mfix idx args narg fn a hu hn _ IH. now eapply whne_tFix_stuck.
  - (* the selector is a function of the fixpoint's declaration alone, so the
       context move does not touch it *)
    intros mfix idx args narg fn a hu hn hfr. now eapply whne_tFix_irrel.
  - (* only the scrutinee's typing moves *)
    intros ci p c brs T ht hr _ IH.
    eapply whne_tCase; [|exact hr|exact IH].
    exact (context_cumulativity_typing hc hw ht).
  - (* whne_tCase_irrel: move the case data, then the two deep witnesses.
       Every projection the rule reads is unchanged by the move, so the
       boolean compared is literally the same one, by computation. *)
    intros ci p c brs d nl nr hl hr he.
    destruct (hTestMove _ _ _ _ _ _ hc hw hb d nl nr hl hr) as [nl' [nr' [hl' [hr' ee]]]].
    rw he in ee.
    exact (whne_tCase_irrel _ _ _ _ _ _ (irrelevant_case_data_ctx hc hw d) nl' nr' hl' hr' ee).
  - (* whne_tCase_empty: only the scrutinee's typing has to move *)
    intros ci p c mdecl idecl indices hd hce ht hirr.
    eapply whne_tCase_empty; tea.
    exact (context_cumulativity_typing hc hw ht).
  - intros p c _ IH. now apply whne_tProj.
  - intros t _ IH. now apply whnf_ne.
  - intros s. apply whnf_tSort.
  - intros na A B. apply whnf_tProd.
  - intros na A t. apply whnf_tLambda.
  - intros i u args. apply whnf_tInd.
  - intros i k u args. apply whnf_tConstruct.
  - intros mfix idx args. apply whnf_tCoFix.
Qed.

Lemma whne_ctx {Γ Δ t} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  whne Σ Γ t -> whne Σ Δ t.
Proof using wfΣ hTestMove. intros hc hw hb. exact (fst (whne_whnf_ctx hc hw hb) t). Qed.

Lemma whnf_ctx {Γ Δ t} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  whnf Σ Γ t -> whnf Σ Δ t.
Proof using wfΣ hTestMove. intros hc hw hb. exact (snd (whne_whnf_ctx hc hw hb) t). Qed.

(** The strategy itself.  Beyond the bodies this needs the decorated context
    relation, because [wh_iota] and [wh_fix] carry typing premises and
    [context_cumulativity_typing] is what moves those. *)
Lemma whred1_ctx {Γ Δ t v} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  Σ ;;; Γ |- t ⇝w v -> Σ ;;; Δ |- t ⇝w v.
Proof using wfΣ hTestMove.
  intros hc hw hb h. induction h.
  - apply wh_beta.
  - apply wh_zeta.
  - apply wh_rel. now rw (hb i).
  - now eapply wh_delta.
  - (* only the scrutinee's typing moves: the relevance is read off the
       declaration and so is context independent *)
    eapply wh_iota; tea.
    + match goal with ht : typing Σ Γ (mkApps _ _) _ |- _ =>
        exact (context_cumulativity_typing hc hw ht) end.
    + match goal with ht : typing Σ Γ (tCase _ _ _ _) _ |- _ =>
        exact (context_cumulativity_typing hc hw ht) end.
  - (* wh_iota_irrel: move the case data, then the two deep witnesses.  The
       reduct is a function of the declarations and the case syntax alone, so
       it is unchanged by the move, by computation. *)
    destruct (hTestMove _ _ _ _ _ _ hc hw hb d nl nr d0 d1) as [nl' [nr' [hl' [hr' ee]]]].
    match goal with he : normal_form_eqb _ nl nr = true |- _ => rw he in ee end.
    exact (wh_iota_irrel _ _ _ _ _ _ (irrelevant_case_data_ctx hc hw d) nl' nr' hl' hr' ee).
  - eapply wh_cofix_case; tea.
    match goal with ht : typing Σ Γ _ _ |- _ =>
      exact (context_cumulativity_typing hc hw ht) end.
  - now eapply wh_cofix_proj.
  - now eapply wh_proj.
  - eapply wh_fix; tea.
    + match goal with ht : typing Σ Γ _ _ |- _ =>
        exact (context_cumulativity_typing hc hw ht) end.
    + match goal with hi : is_relevant _ _ Γ _ |- _ =>
        destruct hi as (s & hs & hr) end.
      exists s. split; [|exact hr].
      exact (context_cumulativity_typing hc hw hs).
  - eapply wh_fix_arg; tea.
    match goal with ht : typing Σ Γ ?x _, hs : whred1 _ Γ ?x _ |- _ =>
      exact (context_cumulativity_typing hc hw ht) end.
  - now apply wh_app.
  - eapply wh_case; tea.
    match goal with ht : typing Σ Γ _ _ |- _ =>
      exact (context_cumulativity_typing hc hw ht) end.
  - now apply wh_proj_c.
Qed.

End ContextChange.
