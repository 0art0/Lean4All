(* Distributed under the terms of the MIT license. *)
(* Stage 0 port of upstream Conversion/PCUICWeakeningEnvConv.v, restricted to the parts
   that do not depend on reduction / conversion theory.  Dropped: weakening_env_red1,
   weakening_env_conv_gen, weakening_env_{conv,conv_relation}, weakening_env_convSpec0,
   weakening_env_{conv,conv_relation}Spec, weakening_env_{conv,conv_relation}_decls,
   weakening_env_{conv,conv_relation}_ctx.  *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
  PCUICWeakeningEnv PCUICEquality
  PCUICTyping.
From Equations Require Import Equations.

From Stdlib Require Import ssreflect.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".
Implicit Types (cf : checker_flags).

Lemma eq_term_subset {cf}  Σ φ φ' t t'
  : UnivConstraintSet.Subset φ φ'
    -> eq_term Σ φ  t t' -> eq_term Σ φ'  t t'.
Proof.
  intro H. apply eq_term_upto_univ_impl; auto.
  1,2: intros ??; now eapply eq_universe_subset.
  1,2: intros ??; now eapply eq_sort_subset.
Qed.

Lemma eq_decl_subset {cf}  Σ φ φ' d d'
  : UnivConstraintSet.Subset φ φ'
    -> eq_decl Σ φ  d d' -> eq_decl Σ φ'  d d'.
Proof.
  intros Hφ []; constructor; eauto using eq_term_subset.
Qed.

Section ExtendsWf.
  Context {cf : checker_flags}.
  Context {P: global_env_ext -> context -> judgment -> Type}.

  Let wf := on_global_env P.

Lemma global_variance_sigma_mon {Σ Σ'} gr napp :
  wf Σ' -> extends Σ Σ' ->
  match global_variance Σ gr napp with
  | Variance v => global_variance Σ' gr napp = Variance v
  | AllEqual => True
  | AllIrrelevant => global_variance Σ' gr napp = AllIrrelevant
  end.
Proof using P cf.
  intros wfΣ' ext.
  rw /global_variance_gen /lookup_constructor /lookup_constructor_gen
    /lookup_inductive /lookup_inductive_gen /lookup_minductive /lookup_minductive_gen.
  destruct gr as [|ind|[ind i]|] => //=.
  - destruct (lookup_env Σ ind) eqn:look => //.
    eapply extends_lookup in look; eauto. rw look //.
    destruct g => //=; destruct nth_error => //=.
    destruct destArity as [[ctx s]|] => //=.
    destruct Nat.leb => //=.
    destruct ind_variance => //=.
  - destruct (lookup_env Σ (inductive_mind i)) eqn:look => //.
    eapply extends_lookup in look; eauto. rw look //.
    destruct g => //=; destruct nth_error => //=; destruct nth_error => //=.
    destruct Nat.leb => //=.
Qed.

(** The definition of [cmp_global_instance] is defined so that it is weakenable. *)
(** The same two facts along LOOKUP AGREEMENT.  Both read the environment only
    through [lookup_env], so the agreement component is all they need, and they
    ask nothing of the target's well-formedness; that is what lets the ARITIES
    environments be the target. *)
Lemma global_variance_sigma_mon_lookup {Σ Σ'} gr napp :
  lookup_agree Σ Σ' ->
  match global_variance Σ gr napp with
  | Variance v => global_variance Σ' gr napp = Variance v
  | AllEqual => True
  | AllIrrelevant => global_variance Σ' gr napp = AllIrrelevant
  end.
Proof.
  intros [_ hl _ _].
  rw /global_variance_gen /lookup_constructor /lookup_constructor_gen
    /lookup_inductive /lookup_inductive_gen /lookup_minductive /lookup_minductive_gen.
  destruct gr as [|ind|[ind i]|] => //=.
  - destruct (lookup_env Σ ind) eqn:look => //.
    specialize (hl _ _ look). rw hl //.
    destruct g => //=; destruct nth_error => //=.
    destruct destArity as [[ctx s]|] => //=.
    destruct Nat.leb => //=.
    destruct ind_variance => //=.
  - destruct (lookup_env Σ (inductive_mind i)) eqn:look => //.
    specialize (hl _ _ look). rw hl //.
    destruct g => //=; destruct nth_error => //=; destruct nth_error => //=.
    destruct Nat.leb => //=.
Qed.

Lemma cmp_global_instance_weaken_env_lookup Σ Σ' cmp_universe cmp_universe'   gr napp :
  lookup_agree Σ Σ' ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  subrelation (cmp_global_instance Σ cmp_universe  gr napp)
    (cmp_global_instance Σ' cmp_universe'  gr napp).
Proof.
  intros agr sub_conv subrel_term t t'.
  unfold cmp_global_instance_gen.
  move: (global_variance_sigma_mon_lookup gr napp agr).
  destruct global_variance_gen as [| |v] => //.
  all: [> intros _ | intros ->; cbn ..]; auto.
  1: intro H; apply: cmp_instance_opt_variance; move: H => /=.
  - now apply cmp_universe_instance_impl.
  - intros [H | H]; [left | right].
    1: eapply cmp_universe_instance_impl; tea.
    eapply cmp_universe_instance_variance_impl; eassumption.
Qed.

Lemma cmp_global_instance_weaken_env Σ Σ' cmp_universe cmp_universe'   gr napp :
  wf Σ' -> extends Σ Σ' ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  subrelation (cmp_global_instance Σ cmp_universe  gr napp) (cmp_global_instance Σ' cmp_universe'  gr napp).
Proof using P cf.
  intros wfΣ ext sub_conv subrel_term t t'.
  unfold cmp_global_instance_gen.
  move: (global_variance_sigma_mon gr napp wfΣ ext).
  destruct global_variance_gen as [| |v] => //.
  all: [> intros _ | intros ->; cbn ..]; auto.
  1: intro H; apply: cmp_instance_opt_variance; move: H => /=.
  - now apply cmp_universe_instance_impl.
  - intros [H | H]; [left | right].
    1: eapply cmp_universe_instance_impl; tea.
    eapply cmp_universe_instance_variance_impl; eassumption.
Qed.

#[global]
Instance eq_term_upto_univ_weaken_env Σ Σ' cmp_universe cmp_universe' cmp_sort cmp_sort'   napp :
  wf Σ' -> extends Σ Σ' ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_sort ) (cmp_sort' ) ->
  RelationClasses.subrelation (cmp_sort ) (cmp_sort' ) ->
  CRelationClasses.subrelation (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  napp)
    (eq_term_upto_univ_napp Σ' cmp_universe' cmp_sort'  napp).
Proof using P cf.
  intros wfΣ ext univ_sub_conv universe_subrel sort_sub_conv sort_subrel t t'.
  induction t in napp, t', universe_subrel, sort_subrel, t' |- * using PCUICInduction.term_forall_list_ind;
    try (inversion 1; subst; constructor;
         eauto using cmp_universe_instance_impl'; fail).
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
  (* A saturated node's variance is compared at the length of ITS OWN
     arguments, and the arguments are plain terms, so the second premise is an
     [All2] that the induction hypotheses close directly. *)
  - inversion 1; subst; constructor.
    + eapply cmp_global_instance_weaken_env. 5:eauto. all:eauto.
    + eapply All2_impl'; tea. eapply All_impl; eauto.
  - inversion 1; subst; constructor.
    + eapply cmp_global_instance_weaken_env. 5:eauto. all:eauto.
    + eapply All2_impl'; tea. eapply All_impl; eauto.
  (* The predicate's two blocks are lists of plain terms, since the scrutinee's
     type is a saturated node, so each is an [All2] carried over by the
     induction hypotheses [tCasePredProp] hands out. *)
  - inversion 1; subst; destruct X as [Xpar [Xind [Xctx Xret]]].
    destruct X2 as [Hpar [Hind [[Hs] [[Hu] [Hctx Hret]]]]].
    apply eq_Case.
    * repeat split; eauto using cmp_universe_instance_impl'.
      + eapply (All2_All_mix_left Xpar) in Hpar.
        eapply All2_impl; [exact Hpar|]. intros ? ? [hd ha]. eauto.
      + eapply (All2_All_mix_left Xind) in Hind.
        eapply All2_impl; [exact Hind|]. intros ? ? [hd ha]. eauto.
    * eauto.
    * eapply All2_impl'; tea.
      eapply All_impl; eauto.
      cbn. intros x [? ?] y [? ?]. split; eauto.
  (* A projection carries the parameters of the scrutinee's type, as plain
     terms for the same reason. *)
  - inversion 1; subst; apply eq_Proj; eauto using cmp_universe_instance_impl'.
    match goal with H : All2 _ pars _ |- _ =>
      eapply (All2_All_mix_left X) in H;
      eapply All2_impl; [exact H|];
      intros ? ? [hd ha]; eauto end.
  (* A definition of a mutual block records the sort of its type. *)
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
    cbn. intros x [? ?] y (?&?&[?]&[?]&[?]). repeat split; eauto.
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
    cbn. intros x [? ?] y (?&?&[?]&[?]&[?]). repeat split; eauto.
  - inversion 1; subst; constructor.
    depelim X1; constructor; cbn in X; intuition eauto. solve_all.
Qed.

(* [weakening_env_red1] dropped: in this fork [red1] takes a [global_env_ext]
   and [red1_ind_all] does not exist (the reduction theory is not part of this
   branch), so the upstream statement and proof do not typecheck. *)

End ExtendsWf.

End AbstractPositivity.

Set Default Goal Selector "!".
