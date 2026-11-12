(* Distributed under the terms of the MIT license. *)
(** Comparison completeness for certified deep normal forms.

    [deep_normal_comparison_complete] assumes [wf Σ], [DeepNormalizationIn],
    [DeepTypeCtorInjStatement], and [CertifiedNeutralAppComparison]. Convertible terms normalized at a common
    type have equal forms under [normal_form_eqb].

    The proof compares applications of a fresh neutral function to the two
    terms. Their argument forms are compared by [CertifiedNeutralAppComparison], and injective
    renaming reflects that comparison into the original context. The observer
    also handles distinct convertible types.

    The file proves normalization uniqueness, reduction invariance, context
    transport, substitution, case comparison, and annotation invariance.
    The normalization judgments are those of [TypingCertificates]. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICConversionChain
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICClosedTyp PCUICIrrelevantFields PCUICOnFreeVars PCUICLiftSubst
  PCUICSigmaCalculus PCUICAlphaAdmissible PCUICCtxInst PCUICEquality
  PCUICContextSubst PCUICConversionBoundary PCUICAnnotatedSmash PCUICSubstitution.
From MetaRocq.PCUIC Require PCUICAnnotatedProjection.

From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.

From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalStructuralComplete PCUICChainCollapse.
From Stdlib Require Import ssreflect ssrbool.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalRenaming PCUICNormalCertificateRename.

From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.

Import TypingCertificates.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Values do not step

    Contraction and congruence rules are separated by showing that a value
    cannot take the subterm step required by the congruence. *)
Section StepValues.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

(** A cofixpoint application cannot step before an eliminating case or
    projection exposes it. The application case uses the induction hypothesis
    for its head. *)
Definition step_head_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step _ t _ => head_cofix t = false
  | _ => unit
  end.

Lemma normal_derivation_step_head_not_cofix j (h : certified_derivation Σ j) :
  step_head_property j.
Proof.
  induction h; cbn [step_head_property] in *; try exact tt.
  all: unfold head_cofix in *.
  all: rw ?head_tapp ?head_mkApps; try reflexivity.
  (* the application congruence is the one case that recurses *)
  rw (head_tapp (mk_app_annot na sA sB A B a) f). exact IHh.
Qed.

Lemma step_not_mkApps_cofix Γ mfix idx args u :
  whred1 Σ Γ (mkApps (tCoFix mfix idx) args) u -> False.
Proof.
  intro h.
  pose proof (normal_derivation_step_head_not_cofix _ h) as hh.
  cbn [step_head_property] in hh. unfold head_cofix in hh.
  rw head_mkApps in hh. cbn in hh. discriminate hh.
Qed.

(** Weak-head neutrals are separated from value formers and cofixpoint
    applications to distinguish stuck terms from contraction redexes. *)
Definition whne_value_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne _ t => (value_former t = false) * (head_cofix t = false)
  | _ => unit
  end.

Lemma normal_derivation_whne_value j (h : certified_derivation Σ j) :
  whne_value_property j.
Proof.
  induction h; cbn [whne_value_property] in *; try exact tt.
  all: unfold head_cofix in *.
  all: split; [try reflexivity|].
  all: rw ?head_tapp ?head_mkApps; try reflexivity.
  all: try apply value_former_mkApps_fix.
  (* the application is the one case that recurses *)
  rw (head_tapp (mk_app_annot na sA sB A B a) f). exact (snd IHh).
Qed.

Lemma whne_not_value_former Γ t :
  whne Σ Γ t -> value_former t = false.
Proof. intro h. exact (fst (normal_derivation_whne_value _ h)). Qed.

Lemma whne_not_mkApps_cofix Γ mfix idx args :
  whne Σ Γ (mkApps (tCoFix mfix idx) args) -> False.
Proof.
  intro h.
  pose proof (snd (normal_derivation_whne_value _ h)) as hh.
  unfold head_cofix in hh. rw head_mkApps in hh. cbn in hh. discriminate hh.
Qed.

(** A lift is never weak head neutral: no neutral rule concludes on it. *)
Lemma whne_not_up Γ s s' A : whne Σ Γ (tUp s s' A) -> False.
Proof.
  intros h. inversion h.
  all: match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end.
Qed.

(** * Determinism of fixpoint application

    A fixpoint application can contract directly or through its shorter
    function spine. Both reductions agree by the [mkApps] decomposition at
    the last argument. A contraction requires the recursive argument to be
    present, so the spine length exceeds [narg]. *)
Definition fix_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step _ t v =>
      forall mfix idx args narg fn,
        t = mkApps (tFix mfix idx) args ->
        unfold_fix mfix idx = Some (narg, fn) ->
        (narg < #|args|) *
        (is_constructor narg (map aa_arg args) = true -> v = mkApps fn args)
  | _ => unit
  end.

Lemma normal_derivation_step_fix j (h : certified_derivation Σ j) :
  fix_step_property j.
Proof.
  induction h; cbn [fix_step_property] in *; try exact tt.
  all: intros mfix' idx' args' narg' fn' hargs hunf.
  all: try head_absurd.
  - (* the contraction itself: the two spines are the same one *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e.
    split; [|reflexivity].
    apply nth_error_Some_length in e1. exact e1.
  - (* stepping the recursive argument: it is a constructor, and so a value *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    split; [len; lia|].
    intro hc. exfalso.
    unfold is_constructor in hc.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg')
      with (Some a.(aa_arg)) in hc.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg' - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    pose proof (step_not_value_former _ _ _ h) as hv.
    destruct a.(aa_arg); try discriminate hc; discriminate hv.
  - (* the congruence: the shorter spine carries the same contraction *)
    destruct args' as [|x args'] using rev_ind; [discriminate hargs|clear IHargs'].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHh _ _ _ _ _ eq_refl hunf) as [hlt heq].
    split; [len; lia|].
    intro hc.
    assert (hc' : is_constructor narg' (map aa_arg args') = true).
    { unfold is_constructor in *.
      rw map_app nth_error_app_lt in hc; [len; lia|]. exact hc. }
    rw (heq hc') mkApps_app. reflexivity.
Qed.

(** Stepping a fixpoint's recursive argument agrees with application
    congruence on a shorter spine. Uniqueness of the argument step is supplied
    by the induction hypothesis. *)
Definition fix_arg_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t v =>
      forall mfix idx pre a suffix narg fn a',
        t = mkApps (tFix mfix idx) (pre ++ a :: suffix) ->
        unfold_fix mfix idx = Some (narg, fn) ->
        #|pre| = narg ->
        whred1 Σ Γ a.(aa_arg) a' ->
        (forall w, whred1 Σ Γ a.(aa_arg) w -> w = a') ->
        v = mkApps (tFix mfix idx)
              (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
                 a.(aa_dom) a.(aa_cod) a' :: suffix)
  | _ => unit
  end.

Lemma normal_derivation_step_fix_arg j (h : certified_derivation Σ j) :
  fix_arg_step_property j.
Proof.
  induction h; cbn [fix_arg_step_property] in *; try exact tt.
  all: intros mfix' idx' pre' a'' suffix' narg' fn' a3 hargs hunf hpre hstep huniq.
  all: try head_absurd.
  - (* the contraction: the recursive argument is a constructor, so a value *)
    exfalso.
    apply mkApps_notApp_inj in hargs as [he ->]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    unfold is_constructor in e0.
    replace (nth_error (map aa_arg (pre' ++ a'' :: suffix')) narg')
      with (Some a''.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg' - #|map aa_arg pre'|) with 0 by (len; lia).
        reflexivity. }
    pose proof (step_not_value_former _ _ _ hstep) as hv.
    destruct a''.(aa_arg); try discriminate e0; discriminate hv.
  - (* two argument steps: equal spine lengths align the two splittings *)
    apply mkApps_notApp_inj in hargs as [he hl]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    apply app_inj_length_l in hl as [-> hl]; [|lia].
    noconf hl. now rw (huniq _ h).
  - (* the congruence: the same redex seen at a shorter spine *)
    destruct suffix' as [|yy suf] using rev_ind; [|clear IHsuf].
    + (* nothing left of the recursive argument: the function cannot step *)
      exfalso.
      rw mkApps_app in hargs. cbn in hargs.
      unfold mkApp in hargs. noconf hargs.
      destruct (normal_derivation_step_fix _ h _ _ _ _ _ eq_refl hunf) as [hlt _].
      lia.
    + rw app_comm_cons app_assoc mkApps_app in hargs. cbn in hargs.
      unfold mkApp in hargs. noconf hargs.
      rw (IHh _ _ _ _ _ _ _ _ eq_refl hunf hpre hstep huniq).
      rw app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

(** Propagate the fixpoint contraction or recursive-argument step through
    application congruence. This distinguishes reducible and stuck fixpoints. *)
Definition fix_cases_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t _ =>
      forall mfix idx args narg fn,
        t = mkApps (tFix mfix idx) args ->
        unfold_fix mfix idx = Some (narg, fn) ->
        ∑ a, (nth_error args narg = Some a) *
          ((∑ Targ, (typing Σ Γ a.(aa_arg) Targ)
                    * is_relevant typing Σ Γ Targ) *
           ((is_constructor narg (map aa_arg args) = true)
            + (∑ a', whred1 Σ Γ a.(aa_arg) a')))
  | _ => unit
  end.

Lemma normal_derivation_step_fix_cases j (h : certified_derivation Σ j) :
  fix_cases_property j.
Proof.
  induction h; cbn [fix_cases_property] in *; try exact tt.
  all: intros mfix' idx' args' narg' fn' hargs hunf.
  all: try head_absurd.
  - (* the contraction names the argument and its relevance itself *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    exists a. split; [exact e1|]. split.
    + exists Targ. split; [exact t0|exact i].
    + left. exact e0.
  - (* the argument congruence names the step *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    exists a. split.
    + rw nth_error_app_ge; [lia|].
      replace (narg' - #|pre|) with 0 by lia. reflexivity.
    + split; [exists Targ; split; [exact t|exact i]|].
      right. exists a'. exact h.
  - (* the shorter spine already reaches the recursive argument *)
    destruct args' as [|x args'] using rev_ind; [discriminate hargs|clear IHargs'].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (normal_derivation_step_fix _ h _ _ _ _ _ eq_refl hunf) as [hlt _].
    destruct (IHh _ _ _ _ _ eq_refl hunf) as [a [hnth [hrel hcase]]].
    exists a. split; [rw nth_error_app_lt; [lia|exact hnth]|].
    split; [exact hrel|].
    destruct hcase as [hc|hstep]; [left|right; exact hstep].
    unfold is_constructor in *.
    rw map_app nth_error_app_lt; [len; lia|]. exact hc.
Qed.

(** * A bodyless constant applied to a spine steps only by a quotient rule

    The counterpart of the three fixpoint lemmas for the two quotient
    eliminators, in one statement: a step of a spine on a constant without a
    body happens at a [Quot.lift] spine of six nodes or a [Quot.ind] spine of
    five, and either the matched node is a [Quot.mk] spine, so the contraction
    fired, or that node steps; the matched node's relevance is the typed one
    of the certified rules.  The declaration is identified through the
    uniqueness hypothesis, which [wf] discharges in the determinism section;
    here everything stays syntactic.  A constant with a body never reaches the
    conclusion, which is what rules [dn_delta] out below. *)
Definition quot_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t _ =>
      forall c u args decl,
        t = mkApps (tConst c u) args ->
        declared_constant Σ c decl ->
        (forall decl', declared_constant Σ c decl' -> decl' = decl) ->
        decl.(cst_body) = None ->
        ∑ m, (((decl.(cst_quot) = Some QuotLift) * (m = 5))
              + ((decl.(cst_quot) = Some QuotInd) * (m = 4)))
          * ∑ a, (nth_error args m = Some a)
            * (∑ Tq, typing Σ Γ a.(aa_arg) Tq × is_relevant typing Σ Γ Tq)
            * ((∑ mk u' decl' m1 m2 m3,
                  declared_constant Σ mk decl' * (decl'.(cst_quot) = Some QuotMk)
                  * (a.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3])
                  * (m = 4 -> principal_annotsb decl'.(cst_type)@[u'] [m1; m2; m3] = true))
               + (∑ a', whred1 Σ Γ a.(aa_arg) a'))
  | _ => unit
  end.

Lemma normal_derivation_step_quot j (h : certified_derivation Σ j) :
  quot_step_property j.
Proof.
  induction h; cbn [quot_step_property] in *; try exact tt.
  all: intros cq uq argsq declq hargs hdecl huniq hbody.
  all: try (apply (f_equal head) in hargs; rw ?head_mkApps in hargs;
            cbn in hargs; discriminate hargs).
  all: try (apply mkApps_notApp_inj in hargs as [he <-];
            [| reflexivity | reflexivity]; noconf he).
  - (* a constant with a body never satisfies the hypotheses *)
    exfalso.
    change (mkApps (tConst c u) [] = mkApps (tConst cq uq) argsq) in hargs.
    apply mkApps_notApp_inj in hargs as [he _]; [| reflexivity | reflexivity].
    noconf he. rw (huniq _ d) in e. rw hbody in e. discriminate e.
  - (* the lift contraction *)
    exists 5. split; [left; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n6. split; [split; [reflexivity|eexists; split; eassumption]|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; try eassumption. discriminate.
  - (* the lift argument step *)
    exists 5. split; [left; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n6. split; [split; [reflexivity|eexists; split; eassumption]|].
    right. exists q'. exact h.
  - (* the ind contraction *)
    exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [split; [reflexivity|eexists; split; eassumption]|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; try eassumption. intros _; assumption.
  - (* the ind argument step *)
    exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [split; [reflexivity|eexists; split; eassumption]|].
    right. exists q'. exact h.
  - (* the congruence: the shorter spine already carries the matched node *)
    destruct argsq as [|x argsq] using rev_ind; [discriminate hargs|clear IHargsq].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHh _ _ _ _ eq_refl hdecl huniq hbody) as [m [hm [a [[hnth hrel] hcase]]]].
    exists m. split; [exact hm|].
    exists a. split; [split; [|exact hrel]|exact hcase].
    rw nth_error_app_lt; [|exact hnth].
    apply nth_error_Some_length in hnth. exact hnth.
Qed.
End StepValues.

(** A contraction and the congruence below it never both apply: the
    congruence asks the very subterm the contraction matched on to step, and
    that subterm is a value, or a cofixpoint applied to a spine. *)
Ltac step_absurd :=
  exfalso;
  match goal with
  | H : certified_derivation _ (nj_step _ (mkApps (tCoFix _ _) _) _) |- _ =>
      exact (step_not_mkApps_cofix _ _ _ _ _ H)
  | H : certified_derivation _ (nj_step _ _ _) |- _ =>
      pose proof (step_not_value_former _ _ _ H) as hvf; discriminate hvf
  end.

Section NormalizationUniqueness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Normalization and type-constructor injectivity provide sort coherence
    and distinguish weak-head type shapes in the uniqueness proof. *)
Context (hNorm : DeepNormalizationIn Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).

(** Convertible terms normalized at the same assigned type have equal
    normal forms. Both normalization derivations are supplied by the caller. *)
Definition DeepNormalComparisonComplete : Type :=
  forall Γ t u A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    convSpec0 typing Σ Γ  t u A ->
    normal_form_eqb Σ n m = true.

(** * Weak-head determinism and normalization uniqueness *)

(** The two case contractions fix opposite relevances for the inductive they
    eliminate, so identifying the two declarations rules one of them out. *)
Lemma relevance_absurd {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' ->
  id.(ind_relevance) = Relevant -> id'.(ind_relevance) = Irrelevant -> False.
Proof.
  intros hd hd' hr hr'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [_ ->].
  rw hr in hr'. discriminate hr'.
Qed.

(** An irrelevant case node determines its inductive declaration,
    constructor, and branch by lookup and the singleton conditions. Its sort
    is handled separately by typing uniqueness. *)
Lemma ic_components_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  (ic_mdecl d' = ic_mdecl d) * (ic_idecl d' = ic_idecl d)
  * (ic_cdecl d' = ic_cdecl d) * (ic_branch d' = ic_branch d).
Proof.
  pose proof (ic_declared d) as hd. pose proof (ic_declared d') as hd'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [eMd eId].
  pose proof (ic_one_constructor d) as ec. pose proof (ic_one_constructor d') as ec'.
  rw eId ec in ec'. injection ec' as eCd.
  pose proof (ic_one_branch d) as eb. pose proof (ic_one_branch d') as eb'.
  (* [brs] occurs in the type of both records, so the two equations are
     composed rather than rewritten with *)
  assert (eBr : ic_branch d = ic_branch d')
    by (pose proof (eq_trans (eq_sym eb) eb') as ee; now injection ee).
  now repeat split.
Qed.

(** Hence everything the two contractions of an irrelevant case compare or
    produce agrees. *)
Lemma ic_reduct_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_reduct d = ic_reduct d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_reduct. rw eMd eCd eBr. reflexivity.
Qed.

Lemma ic_context_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_context d = ic_context d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_context. rw eMd eId eCd eBr. reflexivity.
Qed.

Lemma ic_left_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_left d = ic_left d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_left. rw eMd eId eCd eBr. reflexivity.
Qed.

Lemma ic_right_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_right d = ic_right d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_right. rw eMd eId eCd eBr. reflexivity.
Qed.

(** Step determinism follows by induction. Lookups determine constant and
    constructor reducts, fixpoint spines determine their unfoldings, and the
    inductive relevance separates the two case contractions. *)
(** The two case contractions never both apply: [dn_iota] and [dn_step_case]
    fix the eliminated inductive to [Relevant] and [irrelevant_case_data] to
    [Irrelevant], so identifying the two declarations rules one of them out. *)
Ltac relevance_clash :=
  exfalso;
  match goal with
  | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
    D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      exact (relevance_absurd Hd (ic_declared D) Hr (ic_relevance D))
  end.

(** Two declarations of one constant are the same, and a quotient constant has
    no body: this is what turns the syntactic quotient analysis above into
    statements about the constants a derivation names. *)
Lemma declared_constant_unique {c decl decl'} :
  declared_constant Σ c decl -> declared_constant Σ c decl' -> decl' = decl.
Proof.
  intros d d'. pose proof d as dg. pose proof d' as dg'.
  unshelve eapply declared_constant_to_gen in dg, dg'; tea.
  exact (declared_constant_inj _ _ dg' dg).
Qed.

Lemma quot_constant_body {c decl k} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k -> decl.(cst_body) = None.
Proof.
  intros d hk.
  unshelve eapply declared_constant_to_gen in d; tea.
  destruct (lookup_on_global_env wfΣ d) as [Σ' [_ [_ [_ hq]]]].
  destruct hq as [hq]. unfold on_quot_decl in hq. rw hk in hq. exact (proj1 hq).
Qed.

(** The boolean tests of the neutral rules agree with the declarations the
    step rules name. *)
Lemma quot_kind_of_declared {c u decl} :
  declared_constant Σ c decl -> quot_kind_of Σ (tConst c u) = decl.(cst_quot).
Proof.
  intro d. unshelve eapply declared_constant_to_gen in d; tea.
  unfold quot_kind_of, lookup_constant, lookup_constant_gen.
  unfold declared_constant_gen in d. rw d. reflexivity.
Qed.

Lemma quot_eliminator_headb_lift {lift u decl n1 n2 n3 n4 n5} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  quot_eliminator_headb Σ (mkApps (tConst lift u) [n1; n2; n3; n4; n5]) = true.
Proof.
  intros d hk. unfold quot_eliminator_headb.
  rw decompose_app_mkApps; [reflexivity|].
  rw (quot_kind_of_declared d) hk. reflexivity.
Qed.

Lemma quot_eliminator_headb_ind {ind u decl n1 n2 n3 n4} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  quot_eliminator_headb Σ (mkApps (tConst ind u) [n1; n2; n3; n4]) = true.
Proof.
  intros d hk. unfold quot_eliminator_headb.
  rw decompose_app_mkApps; [reflexivity|].
  rw (quot_kind_of_declared d) hk. reflexivity.
Qed.

Lemma quot_mk_principal_spineb_eq {mk u decl m1 m2 m3} :
  declared_constant Σ mk decl -> decl.(cst_quot) = Some QuotMk ->
  quot_mk_principal_spineb Σ (mkApps (tConst mk u) [m1; m2; m3])
  = principal_annotsb decl.(cst_type)@[u] [m1; m2; m3].
Proof.
  intros d hk. unfold quot_mk_principal_spineb.
  rw decompose_app_mkApps; [reflexivity|].
  unshelve eapply declared_constant_to_gen in d; tea.
  unfold lookup_constant, lookup_constant_gen.
  unfold declared_constant_gen in d. rw d. cbn. rw hk. reflexivity.
Qed.

Lemma quot_mk_spineb_true {mk u decl m1 m2 m3} :
  declared_constant Σ mk decl -> decl.(cst_quot) = Some QuotMk ->
  quot_mk_spineb Σ (mkApps (tConst mk u) [m1; m2; m3]) = true.
Proof.
  intros d hk. unfold quot_mk_spineb.
  rw decompose_app_mkApps; [reflexivity|].
  rw (quot_kind_of_declared d) hk. reflexivity.
Qed.

(** The application congruence for neutrals stops at an eliminator waiting
    for its node: the side condition clashes with the declaration. *)
Ltac quot_eliminator_absurd :=
  exfalso;
  match goal with
  | E : quot_eliminator_headb _ _ = false,
    D : declared_constant _ _ ?decl, K : cst_quot ?decl = Some QuotLift |- _ =>
      rw (quot_eliminator_headb_lift D K) in E; discriminate E
  | E : quot_eliminator_headb _ _ = false,
    D : declared_constant _ _ ?decl, K : cst_quot ?decl = Some QuotInd |- _ =>
      rw (quot_eliminator_headb_ind D K) in E; discriminate E
  end.

(** A quotient constant applied to fewer nodes than its reductions match on
    is neutral: the eliminator waiting for its node included. *)
Lemma quot_spine_whne Γ c u decl k args :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  match k with QuotLift => #|args| <= 5 | QuotInd => #|args| <= 4 | _ => True end ->
  whne Σ Γ (mkApps (tConst c u) args).
Proof.
  intros d hk hlen.
  induction args as [|x args IH] using rev_ind.
  - exact (dn_whne_const Σ Γ c u decl d (quot_constant_body d hk)).
  - rw mkApps_app. cbn. unfold mkApp. apply dn_whne_app.
    + apply IH. destruct k; cbn in *; rw ?length_app in hlen; cbn in hlen; lia.
    + unfold isFixApp. rw head_mkApps. reflexivity.
    + unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
      rw (quot_kind_of_declared d) hk.
      destruct k; [reflexivity| reflexivity| |]; rw length_app in hlen; cbn in hlen;
        apply Nat.eqb_neq; lia.
Qed.

(** Identify every pair of declarations of one constant in the context. *)
Ltac quot_decls_unique :=
  repeat match goal with
  | d : declared_constant _ ?c ?decl, d' : declared_constant _ ?c ?decl' |- _ =>
      tryif constr_eq decl decl' then fail
      else (pose proof (declared_constant_unique d d'); subst decl')
  end.

(** [depelim] splits two quotient spines on one constant into equalities of
    the six fields of each pair of nodes; this puts the nodes back together.
    Two [Quot.mk] spines read off one node are the same spine. *)
Ltac annot_eta :=
  repeat match goal with
  | Hn : aa_name ?x = aa_name ?y, Hs : aa_sdom ?x = aa_sdom ?y,
    Hc : aa_scod ?x = aa_scod ?y, Hd : aa_dom ?x = aa_dom ?y,
    Hco : aa_cod ?x = aa_cod ?y, Ha : aa_arg ?x = aa_arg ?y |- _ =>
      tryif constr_eq x y then fail
      else (assert (y = x) by (destruct x, y; cbn in *; congruence); subst y)
  end.

Ltac quot_mk_spine_inj :=
  match goal with
  | E : ?t = mkApps (tConst _ _) _, E' : ?t = mkApps (tConst _ _) _ |- _ =>
      tryif constr_eq E E' then fail
      else (rw E in E'; apply mkApps_notApp_inj in E' as [he hl];
            [| reflexivity | reflexivity]; noconf he; noconf hl)
  end.

(** Read a constant spine off the nested applications [depelim] leaves. *)
Ltac spine_of t :=
  lazymatch t with
  | mkApps (tConst ?c ?u) ?l => constr:((c, u, l))
  | mkApp ?a ?f =>
      let r := spine_of f in
      lazymatch r with (?c, ?u, ?l) => constr:((c, u, l ++ [a])) end
  | tApp ?na ?sA ?sB ?A ?B ?f ?a =>
      let r := spine_of f in
      lazymatch r with
      | (?c, ?u, ?l) => constr:((c, u, l ++ [mk_app_annot na sA sB A B a]))
      end
  | tConst ?c ?u => constr:((c, u, @nil app_annot))
  end.

Ltac quot_spine_in H :=
  lazymatch type of H with
  | certified_derivation ?S (nj_step ?G ?t ?v) =>
      let r := spine_of t in
      lazymatch r with
      | (?c, ?u, ?l) =>
          let l' := eval cbv [app] in l in
          change (certified_derivation S (nj_step G (mkApps (tConst c u) l') v)) in H
      end
  end.

(** A step of an under-applied eliminator spine, or of a [Quot.mk] spine, is
    impossible: [normal_derivation_step_quot] places the matched node where
    the spine has none, or asks [Quot.mk] to be an eliminator. *)
(** Put the goal's spine in [mkApps] form and close it as an under-applied
    quotient constant. *)
Ltac quot_spine_whnf :=
  apply dn_whnf_ne;
  match goal with
  | D : declared_constant _ ?c ?decl, K : cst_quot ?decl = Some _
    |- certified_derivation ?S (nj_whne ?G ?t) =>
      let r := spine_of t in
      lazymatch r with
      | (c, ?u, ?l) =>
          let l' := eval cbv [app] in l in
          change (certified_derivation S (nj_whne G (mkApps (tConst c u) l')));
          exact (quot_spine_whne G c u decl _ l' D K ltac:(cbn; lia))
      end
  end.

Ltac quot_stuck_absurd :=
  exfalso;
  repeat match goal with
  | H : certified_derivation _ (nj_step _ ?t _), E : ?t = mkApps (tConst _ _) _ |- _ =>
      rw E in H
  end;
  match goal with
  | H : certified_derivation _ (nj_step _ _ _),
    d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some _ |- _ =>
      quot_spine_in H;
      lazymatch type of H with
      | certified_derivation _ (nj_step _ (mkApps (tConst c ?u) ?l) _) =>
          destruct (normal_derivation_step_quot _ H c u l decl eq_refl d
                      (fun d' hd' => declared_constant_unique d hd')
                      (quot_constant_body d e))
            as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]];
          subst m; cbn in hnth; first [discriminate hnth | congruence]
      end
  end.
(** Nor is it weak head neutral (note 89). *)
Lemma certified_whne_not_upA {Γ T s' f} :
  certified_derivation Σ (nj_whne Γ (tUpA T s' f)) -> False.
Proof.
  enough (H : forall j, certified_derivation Σ j ->
    match j with nj_whne _ t => match t with tUpA _ _ _ => False | _ => True end
    | _ => True end) by exact (H _).
  intros j h0. destruct h0; cbn; try exact I.
  all: match goal with |- context [mkApps ?hd ?l] =>
    let l' := fresh "l" in generalize l; intros l';
    destruct l' as [|x l' _] using rev_ind; [cbn; exact I|rw mkApps_app; cbn; exact I] end.
Qed.

(** The head of a weak head neutral is never an arity lift, nor is the head
    of an applied weak head normal form: an applied arity lift steps. *)
Definition isUpA_c (t : term) : bool :=
  match t with tUpA _ _ _ => true | _ => false end.

Lemma certified_whnf_head_not_upA_all j : certified_derivation Σ j ->
  match j with
  | nj_whne _ t => isUpA_c (head t) = false
  | nj_whnf _ t => isApp t = true -> isUpA_c (head t) = false
  | _ => True end.
Proof.
  intros h0. induction h0; cbn [isApp]; try exact I; try (intros; reflexivity).
  all: try (intros _; exact IHh0).
  all: try (match goal with |- isUpA_c (head (tApp ?na ?sA ?sB ?A ?B ?f ?a)) = _ =>
    change (tApp na sA sB A B f a) with (mkApp (mk_app_annot na sA sB A B a) f);
    rw head_tapp; assumption end).
  all: try (intros; rw head_mkApps; reflexivity).
  all: try (rw head_mkApps; reflexivity).
  all: intro hf; discriminate hf.
Qed.

Lemma certified_upA_app_not_whnf {Γ na sA sB A B T s' f a} :
  certified_derivation Σ (nj_whnf Γ (tApp na sA sB A B (tUpA T s' f) a)) -> False.
Proof.
  intro h. pose proof (certified_whnf_head_not_upA_all _ h eq_refl) as e.
  change (tApp na sA sB A B (tUpA T s' f) a) with
    (mkApp (mk_app_annot na sA sB A B a) (tUpA T s' f)) in e.
  rw head_tapp in e. discriminate e.
Qed.

(** * A weak head step is deterministic

    An applied arity lift pushes only once the lifted function is weak head
    normal, and steps in that function otherwise (TO_REVIEW note 94).  That
    the two exclude each other is the statement that a weak head normal form
    takes no step, so uniqueness of the weak head step is a component of the
    determinism theorem below, [weak_head_step_unique].  The conditional
    lemmas of this section that align two reductions take it as a hypothesis,
    as they take [whnf_no_step]; the determinism theorem uses none of them. *)
Definition step_unique : Type :=
  forall Γ t u v, whred1 Σ Γ t u -> whred1 Σ Γ t v -> u = v.

Context (step_is_unique : forall Γ t u v,
  whred1 Σ Γ t u -> whred1 Σ Γ t v -> u = v).

(** * Determinism of reduction to weak-head normal form

    Step determinism aligns the reductions. The no-step hypotheses on their
    endpoints rule out a nonempty reduction after either endpoint is reached. *)
Definition whne_no_step : Type :=
  forall Γ t u, whne Σ Γ t -> whred1 Σ Γ t u -> False.

Definition whnf_no_step : Type :=
  forall Γ t u, whnf Σ Γ t -> whred1 Σ Γ t u -> False.

Lemma whnf_no_step_of_whne : whne_no_step -> whnf_no_step.
Proof.
  intros hne Γ t. induction t; intros u0 h hs.
  (* an arity lift is weak head normal when its function is, and it steps
     only under the lift *)
  18:{ depelim h; try solve [exfalso; eapply certified_whne_not_upA; eassumption];
       try solve [exfalso; match goal with
         | H : mkApps _ ?l = _ |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         | H : _ = mkApps _ ?l |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         end].
       depelim hs; try (match goal with
         | H : mkApps _ ?l = _ |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         | H : _ = mkApps _ ?l |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         end).
       eapply IHt2; eassumption. }
  all: repeat match goal with H : forall _ : term, whnf _ _ _ -> _ |- _ =>
    clear H end.
  all: depelim h; [now eapply hne|..].
  (* the induction fixed the shape of the term: put the spine shapes back *)
  all: try (match goal with H : tApp _ _ _ _ _ _ _ = mkApps _ _ |- _ =>
    rewrite H in hs; clear H end).
  all: try (pose proof (step_not_value_former _ _ _ hs) as hv; discriminate hv).
  (* a cofixpoint applied to a spine is weak head normal without being a value
     former, and it is the head that rules a step out there *)
  all: try solve [exact (step_not_mkApps_cofix _ _ _ _ _ hs)].
  (* a stuck lift: its sorts differ and its body is a neutral, an inductive
     or a sort, none of which steps or is itself a lift or a product *)
  all: depelim hs; try congruence;
    try (match goal with h : whne _ _ (tUp _ _ _) |- _ => depelim h end);
    try (match goal with h : whne _ _ (tProd _ _ _ _ _) |- _ => depelim h end);
    try (now eapply hne);
    try (match goal with h : whred1 _ _ _ _ |- _ =>
           pose proof (step_not_value_former _ _ _ h) as hv; discriminate hv end).
  all: try (match goal with
    | H : tUp _ _ _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : mkApps _ ?l = tUp _ _ _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: try (match goal with h : certified_derivation _ (nj_whne _ (tUp _ _ _)) |- _ => inversion h end).
  all: try (match goal with h : certified_derivation _ (nj_whne _ (tProd _ _ _ _ _)) |- _ => inversion h end).
  all: try (match goal with
    | H : tUp _ _ _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : mkApps _ ?l = tUp _ _ _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: try (match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: try (match goal with
    | hs : certified_derivation _ (nj_step _ (tInd _ _ _) _) |- _ => inversion hs
    | hs : certified_derivation _ (nj_step _ (tSort _) _) |- _ => inversion hs
    end).
  all: try (match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
Qed.

Definition red_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u =>
      whnf Σ Γ u ->
      forall v, whred Σ Γ t v ->
        whnf Σ Γ v -> u = v
  | _ => unit
  end.

Lemma normal_derivation_red_whnf (hnf : whnf_no_step) j
    (h : certified_derivation Σ j) : red_whnf_property j.
Proof.
  induction h; cbn [red_whnf_property] in *; try exact tt.
  - (* the empty reduction: the other one cannot have taken a step *)
    intros hw x hx hwx. depelim hx; [reflexivity|].
    exfalso. exact (hnf _ _ _ hw hx1).
  - (* a step: determinism aligns the two, and the tails agree *)
    intros hw x hx hwx. depelim hx.
    + exfalso. exact (hnf _ _ _ hwx h1).
    + rw (step_is_unique _ _ _ _ h1 hx1) in IHh2.
      exact (IHh2 hw _ hx2 hwx).
Qed.

Lemma red_whnf_unique (hnf : whnf_no_step) Γ t u v :
  whred Σ Γ t u -> whnf Σ Γ u ->
  whred Σ Γ t v -> whnf Σ Γ v ->
  u = v.
Proof.
  intros h hw h' hw'.
  exact (normal_derivation_red_whnf hnf _ h hw v h' hw').
Qed.

(** The simultaneous uniqueness induction uses no-step hypotheses for its
    particular endpoints. *)
Definition red_unique_local_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u =>
      (forall w, whred1 Σ Γ u w -> False) ->
      forall v, whred Σ Γ t v ->
      (forall w, whred1 Σ Γ v w -> False) -> u = v
  | _ => unit
  end.

Lemma normal_derivation_red_unique_local j
    (h : certified_derivation Σ j) : red_unique_local_property j.
Proof.
  induction h; cbn [red_unique_local_property] in *; try exact tt.
  - intros hu v hv hnv. depelim hv; [reflexivity|].
    exfalso. exact (hu _ hv1).
  - intros hu x hv hnv. depelim hv.
    + exfalso. exact (hnv _ h1).
    + rw (step_is_unique _ _ _ _ h1 hv1) in IHh2.
      exact (IHh2 hu x hv2 hnv).
Qed.

Lemma red_whnf_unique_local Γ t u v :
  whred Σ Γ t u ->
  (forall w, whred1 Σ Γ u w -> False) ->
  whred Σ Γ t v ->
  (forall w, whred1 Σ Γ v w -> False) ->
  u = v.
Proof.
  intros h hu hv hnv.
  exact (normal_derivation_red_unique_local _ h hu v hv hnv).
Qed.

Lemma red_type_representative_unique_local Γ A X Y s s' :
  deep_red_type Σ Γ A X s ->
  (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_type Σ Γ A Y s' ->
  (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_term_representative_unique_local Γ t X Y A B s s' :
  deep_red_term Σ Γ t X A s ->
  (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_term Σ Γ t Y B s' ->
  (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_type_representative_unique_of_no_step (hnf : whnf_no_step)
    Γ A X Y s s' :
  deep_red_type Σ Γ A X s ->
  deep_red_type Σ Γ A Y s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique; eassumption.
Qed.

(** * Sort coherence

    Typing uniqueness connects the sorts of a type by a conversion chain.
    Normalization exposes intermediate weak-head forms, and [DeepTypeCtorInjStatement]
    identifies forms convertible to sorts. Typing uniqueness also aligns the
    sort indices used by successive steps of the chain. *)
Lemma retype_conv_at_sorts {Γ X r s} :
  typing Σ Γ X (tSort r) -> typing Σ Γ X (tSort s) ->
  forall  t u, convSpec0 typing Σ Γ  t u (tSort r) ->
    convSpec0 typing Σ Γ  t u (tSort s).
Proof.
  intros h h'  t u hc.
  exact (conversion_along_conv_path Γ  t u _ _
    (typing_unique_path wfΣ Γ X _ _ h h') hc).
Qed.

(** A sort does not reduce, so a reduction out of one is the empty one. *)
Lemma red_from_value_former Γ t u :
  value_former t = true -> whred Σ Γ t u -> u = t.
Proof.
  intros hv h. depelim h; [reflexivity|].
  exfalso. pose proof (step_not_value_former _ _ _ h1) as hs.
  congruence.
Qed.

Lemma red_from_sort {Γ s X} :
  whred Σ Γ (tSort s) X -> X = tSort s.
Proof.
  intro h. exact (red_from_value_former Γ (tSort s) X eq_refl h).
Qed.

(** Normalize a type at its assigned sort and retain the conversion to its
    weak-head form. The sort of a sort is relevant, so this normalization
    follows the type structure. *)
Lemma type_whnf_at {Γ A s} (hA : typing Σ Γ A (tSort s)) :
  ∑ A', whnf Σ Γ A' *
        convSpec0 typing Σ Γ  A A' (tSort s).
Proof.
  assert (hS : typing Σ Γ (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort _ hA)]. }
  destruct (deep_type_normalization_in hA hS) as [nA [n hd]].
  destruct s; depelim hd.
  all: match goal with
       | H : certified_derivation Σ (nj_red_type _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red _ (tSort _) _) |- _ =>
           pose proof (red_from_sort H) as ->
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red_term _ _ _ _ _) |- _ => depelim H
       end.
  all: (exists t'; split; eassumption).
Qed.

(** Property 1 at a sort: a weak-head normal type convertible to a sort is
    one, and the two sorts are comparable. *)
Lemma whnf_conv_sort {Γ X s0 r} :
  whnf Σ Γ X ->
  convSpec0 typing Σ Γ  (tSort s0) X (tSort r) ->
  ∑ sx, (X = tSort sx) * eq_sort Σ  s0 sx.
Proof.
  intros hw hc.
  destruct (conv_typing wfΣ Γ  _ _ _ hc) as [h0 hX].
  pose proof (hInj Γ  (tSort s0) X r r r
    (dn_whnf_sort Σ Γ s0) hw h0 hX hc) as ag.
  depelim ag.
  - (* the sort case is the only one a sort on the left allows *)
    exists s'. split; [reflexivity|assumption].
  - exfalso. pose proof (whne_not_value_former _ _ w) as hv. discriminate hv.
  - match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
Qed.

(** The sorts assigned to one type compare by typing uniqueness and sort
    coherence along the resulting conversion chain. *)
Theorem sort_of_type_unique {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
  eq_sort Σ  s s'.
Proof.
  exact (sort_of_type_compare wfΣ hNorm hInj).
Qed.

(** Sort and relevance coherence separate competing normalization rules. *)
Lemma compare_sort_relevance  s s' :
  eq_sort Σ  s s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. destruct s, s'; cbn; intro h; try contradiction; reflexivity. Qed.

Lemma compare_sort_is_prop  s s' :
  eq_sort Σ  s s' -> Sort.is_sprop s = Sort.is_sprop s'.
Proof. destruct s, s'; cbn; intro h; try contradiction; reflexivity. Qed.

Lemma relevance_is_sprop (s s' : sort) :
  relevance_of_sort s = relevance_of_sort s' -> Sort.is_sprop s = Sort.is_sprop s'.
Proof. destruct s, s'; cbn; intro e; try reflexivity; discriminate e. Qed.

(** A term whose type lives in [sSProp] is read as a proof and one whose type
    does not is read through its head, so [dn_normal_proof] and
    [dn_normal_red] never both apply. *)
Lemma sort_is_prop_unique {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
  Sort.is_sprop s = Sort.is_sprop s'.
Proof.
  intros h h'. exact (compare_sort_is_prop  _ _ (sort_of_type_unique h h')).
Qed.

(** Along a chain the sorts of the two ends need not compare (a lift moves the
    sort), but they agree on relevance. *)
Lemma chain_sort_indices {Γ A B s s'} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  relevance_of_sort s = relevance_of_sort s'.
Proof. exact (chain_sort_relevance wfΣ hNorm hInj). Qed.

(** Relevance agrees across the types assigned to a term. This separates
    fixpoint contraction at a relevant recursive argument from a stuck
    fixpoint at an irrelevant argument. *)
Lemma term_relevance_unique {Γ t A B} :
  typing Σ Γ t A -> typing Σ Γ t B ->
  is_relevant typing Σ Γ A -> is_irrelevant typing Σ Γ B -> False.
Proof.
  intros ht ht' [s [hs [hr]]] [s' [hs' [hr']]].
  pose proof (chain_sort_indices (typing_unique wfΣ Γ t A B ht ht') hs hs') as e.
  congruence.
Qed.

(** * A weak-head neutral does not step

    The only overlap needing a uniqueness argument is the irrelevant case:
    [dn_whne_case_irrel] records unequal branch type forms, while
    [dn_iota_irrel] contracts when those forms compare equal.  The no-step
    proof below assumes only consistency of this guard.  Type uniqueness
    implies guard consistency, and the simultaneous induction can prove
    it locally from the two type-normalization premises. *)
Definition TypeNormalUnique : Type :=
  forall Γ A nA mA s s',
    deep_type Σ Γ A nA s ->
    deep_type Σ Γ A mA s' ->
    normal_form_eqb Σ nA mA = true.

Lemma irrelevant_case_guard_unique_local
    {Γ ci p c brs} (d d' : irrelevant_case_data Σ Γ ci p c brs)
    nl nr nl' nr' :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  deep_type Σ (ic_context d') (ic_left d') nl' d'.(ic_sort) ->
  deep_type Σ (ic_context d') (ic_right d') nr' d'.(ic_sort) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = normal_case_guard Σ (ic_cdecl d') nl' nr'.
Proof.
  intros luniq runiq hl' hr'.
  rw (ic_context_unique d' d) (ic_left_unique d' d) in hl'.
  rw (ic_context_unique d' d) (ic_right_unique d' d) in hr'.
  apply normal_case_guard_compat.
  - destruct (ic_components_unique d d') as [[[emd eid] ecd] ebr]. now rw ecd.
  - exact (normal_form_eqb_compat _ _ _ _ _
    (luniq _ _ hl') (runiq _ _ hr')).
Qed.

Definition IrrelevantCaseGuardConsistent : Type :=
  forall Γ ci p c brs
    (d d' : irrelevant_case_data Σ Γ ci p c brs) nl nr nl' nr',
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    deep_type Σ (ic_context d') (ic_left d') nl' d'.(ic_sort) ->
    deep_type Σ (ic_context d') (ic_right d') nr' d'.(ic_sort) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = normal_case_guard Σ (ic_cdecl d') nl' nr'.

Lemma irrelevant_case_guard_unique (huniq : TypeNormalUnique) :
    IrrelevantCaseGuardConsistent.
Proof.
  intros Γ ci p c brs d d' nl nr nl' nr' hl hr hl' hr'.
  eapply irrelevant_case_guard_unique_local; [| |exact hl'|exact hr'];
    intros m s' hm;
    eapply huniq; eassumption.
Qed.

Lemma irrelevant_iota_not_whne_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = true ->
  whne Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros luniq runiq eguard hw.
  depelim hw.
  all: try (exact (relevance_absurd d0 (ic_declared d) e
    (ic_relevance d))).
  all: try (pose proof (ic_one_branch d) as eb; congruence).
  all: try head_absurd.
  pose proof (irrelevant_case_guard_unique_local d d0
    nl nr nl0 nr0 luniq runiq hw1 hw2) as eg.
  congruence.
Qed.

Lemma irrelevant_iota_not_whnf_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = true ->
  whnf Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros luniq runiq eguard hw. depelim hw.
  all: try head_absurd.
  - exact (irrelevant_iota_not_whne_local d nl nr
      luniq runiq eguard hw).
Qed.

Lemma irrelevant_case_stuck_no_step_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = false ->
  forall u, whred1 Σ Γ (tCase ci p c brs) u -> False.
Proof.
  intros luniq runiq eguard u hs. depelim hs.
  all: try relevance_clash.
  all: try head_absurd.
  pose proof (irrelevant_case_guard_unique_local d d0
    nl nr nl0 nr0 luniq runiq hs1 hs2) as eg.
  congruence.
Qed.

Lemma relevant_iota_not_whnf
    Γ ci p k u args brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  whnf Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) ->
  False.
Proof.
  intros hd hr hw. depelim hw; try head_absurd.
  depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try (exact (relevance_absurd hd (ic_declared d) hr
    (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try head_absurd.
Qed.

Lemma constructor_projection_not_whnf Γ p u pars s u' args :
  whnf Σ Γ (tProj p u pars s
    (tConstruct p.(proj_ind) 0 u' args)) -> False.
Proof.
  intro hw. depelim hw; try head_absurd. depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try head_absurd.
Qed.

Lemma cofix_projection_not_whnf Γ p u pars s mfix idx args :
  whnf Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) -> False.
Proof.
  intro hw. depelim hw; try head_absurd. depelim hw.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try head_absurd.
Qed.

Lemma relevant_cofix_case_not_whnf
    Γ ci p mfix idx args brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  whnf Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) -> False.
Proof.
  intros hd hr hw. depelim hw; try head_absurd. depelim hw.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try (exact (relevance_absurd hd (ic_declared d) hr
    (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try head_absurd.
Qed.

Lemma relevant_case_not_whnf_of_scrutinee
    Γ ci p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  (whnf Σ Γ c -> False) ->
  whnf Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros hd hr hc hw. depelim hw; try head_absurd. depelim hw.
  all: try (exact (relevance_absurd hd (ic_declared d) hr
    (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try (exact (hc (dn_whnf_ne Σ Γ c hw))).
  all: try head_absurd.
Qed.

Lemma projection_not_whnf_of_scrutinee Γ p u pars s c :
  (whnf Σ Γ c -> False) ->
  whnf Σ Γ (tProj p u pars s c) -> False.
Proof.
  intros hc hw. depelim hw; try head_absurd. depelim hw.
  all: try (exact (hc (dn_whnf_ne Σ Γ c hw))).
  all: try head_absurd.
Qed.

Lemma beta_not_whnf Γ na sa sb A B na' sa' sb' A' B' b a :
  whnf Σ Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a) -> False.
Proof.
  intro hw. depelim hw; try head_absurd. depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try head_absurd.
Qed.

Lemma zeta_not_whnf Γ na sb b B t T :
  whnf Σ Γ (tLetIn na sb b B t T) -> False.
Proof.
  intro hw. depelim hw; try head_absurd. depelim hw.
  all: try head_absurd.
Qed.

Lemma application_whnf_function Γ na sa sb A B f a :
  whnf Σ Γ (tApp na sa sb A B f a) -> whnf Σ Γ f.
Proof.
  intro hw. depelim hw.
  2:{ pose proof (mkApps_tApp_inj (tCoFix mfix idx) args
        (mk_app_annot na sa sb A B a) f eq_refl (eq_sym H)) as [-> _].
      apply dn_whnf_cofix_app. }
  depelim hw.
  all: try quot_spine_whnf.
  - exact (dn_whnf_ne Σ Γ f hw).
  - pose proof (mkApps_tApp_inj (tFix mfix idx) args
      (mk_app_annot na sa sb A B a) f eq_refl (eq_sym H)) as [-> _].
    apply dn_whnf_ne. eapply dn_whne_fix_short; [exact e|].
    apply nth_error_None. apply nth_error_None in e0.
    rw length_map in e0. rw length_map removelast_length. lia.
  - pose proof (mkApps_tApp_inj (tFix mfix idx) args
      (mk_app_annot na sa sb A B a) f eq_refl (eq_sym H)) as [-> _].
    destruct (nth_error (removelast args) narg) as [a1|] eqn:ea1.
    + pose proof (nth_error_removelast ea1) as ea.
      rw nth_error_map ea in e0. cbn in e0. noconf e0.
      apply dn_whnf_ne. eapply dn_whne_fix_stuck; [exact e| |exact hw].
      rw nth_error_map ea1. reflexivity.
    + apply dn_whnf_ne. eapply dn_whne_fix_short; [exact e|].
      rw nth_error_map ea1. reflexivity.
  - pose proof (mkApps_tApp_inj (tFix mfix idx) args
      (mk_app_annot na sa sb A B a) f eq_refl (eq_sym H)) as [-> _].
    destruct (nth_error (removelast args) narg) as [a1|] eqn:ea1.
    + pose proof (nth_error_removelast ea1) as ea.
      rw ea in e0. noconf e0.
      apply dn_whnf_ne. eapply dn_whne_fix_irrel; eassumption.
    + apply dn_whnf_ne. eapply dn_whne_fix_short; [exact e|].
      rw nth_error_map ea1. reflexivity.
Qed.

Lemma application_not_whnf_of_function Γ na sa sb A B f a :
  (whnf Σ Γ f -> False) ->
  whnf Σ Γ (tApp na sa sb A B f a) -> False.
Proof.
  intros hf hw. exact (hf (application_whnf_function _ _ _ _ _ _ _ _ hw)).
Qed.

Lemma delta_not_whnf Γ c u decl body :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  whnf Σ Γ (tConst c u) -> False.
Proof.
  intros hd hb hw. depelim hw; try head_absurd. depelim hw.
  all: try head_absurd.
  pose proof hd as dg. pose proof d as dg0.
  unshelve eapply declared_constant_to_gen in dg, dg0; tea.
  rw (declared_constant_inj _ _ dg dg0) in hb. congruence.
Qed.

Lemma fix_contraction_not_whnf Γ mfix idx args narg fn a Targ :
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some a ->
  typing Σ Γ a.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  whnf Σ Γ (mkApps (tFix mfix idx) args) -> False.
Proof.
  intros hunf hcon hnth harg hrel hw. depelim hw.
  all: try (depelim hw).
  all: try head_absurd.
  all: try discriminate.
  - apply (f_equal head) in H.
    rw head_mkApps (head_tapp (mk_app_annot na sA sB A B a0) f) in H.
    unfold isFixApp in e. rw -H in e. discriminate e.
  - replace (tFix mfix0 idx0) with (mkApps (tFix mfix0 idx0) []) in H
      by reflexivity.
    apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. subst args. rw nth_error_nil in hnth. discriminate hnth.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw nth_error_map hnth in e0. discriminate e0.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw nth_error_map hnth in e0. noconf e0.
    unfold is_constructor in hcon. rw nth_error_map hnth in hcon.
    cbn in hcon.
    pose proof (whne_not_value_former _ _ hw) as hv.
    pose proof (isConstruct_app_value_former _ hcon) as hc.
    congruence.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw hnth in e0. noconf e0.
    exact (term_relevance_unique harg t hrel i).
Qed.

Lemma fix_argument_not_whnf Γ mfix idx pre a suffix narg fn Targ :
  unfold_fix mfix idx = Some (narg, fn) ->
  #|pre| = narg ->
  typing Σ Γ a.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  (whnf Σ Γ a.(aa_arg) -> False) ->
  whnf Σ Γ (mkApps (tFix mfix idx) (pre ++ a :: suffix)) -> False.
Proof.
  intros hunf hpre harg hrel hstep hw. depelim hw.
  all: try (depelim hw).
  all: try head_absurd.
  all: try discriminate.
  - apply (f_equal head) in H.
    rw head_mkApps (head_tapp (mk_app_annot na sA sB A B a0) f) in H.
    unfold isFixApp in e. rw -H in e. discriminate e.
  - replace (tFix mfix0 idx0) with (mkApps (tFix mfix0 idx0) []) in H
      by reflexivity.
    apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    destruct pre; discriminate ha.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg)
      with (Some a.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    discriminate e0.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg)
      with (Some a.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    noconf e0. exact (hstep (dn_whnf_ne Σ Γ _ hw)).
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (pre ++ a :: suffix) narg) with (Some a) in e0.
    2:{ rw nth_error_app_ge; [lia|]. rw hpre Nat.sub_diag.
        reflexivity. }
    noconf e0. exact (term_relevance_unique harg t hrel i).
Qed.

(** The quotient counterparts: a weak head normal form of the redex would be
    a neutral by the application congruence, which the side condition stops,
    or by one of the quotient neutral rules, which hold the matched node stuck
    or irrelevant where the step has it a [Quot.mk] spine, or stepping, and
    relevant. *)
Ltac quot_spine_not_whnf hw :=
  depelim hw; try (depelim hw); try head_absurd; try discriminate;
  annot_eta; try quot_eliminator_absurd; try congruence;
  try (exfalso; match goal with
    | Harg : typing _ _ ?a ?Tq, Hrel : is_relevant _ _ _ ?Tq,
      T : typing _ _ ?a ?Tq', I : is_irrelevant _ _ _ ?Tq' |- _ =>
        exact (term_relevance_unique Harg T Hrel I)
    end).

Lemma quot_lift_contraction_not_whnf Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6
    m1 m2 m3 Tq :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  typing Σ Γ n6.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  whnf Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) -> False.
Proof.
  intros d hk dmk hmk hspine harg hrel hw. quot_spine_not_whnf hw.
  rw hspine (quot_mk_spineb_true dmk hmk) in e0. discriminate e0.
Qed.

Lemma quot_lift_argument_not_whnf Γ lift u decl n1 n2 n3 n4 n5 n6 Tq :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  typing Σ Γ n6.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  (whnf Σ Γ n6.(aa_arg) -> False) ->
  whnf Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) -> False.
Proof.
  intros d hk harg hrel hstep hw. quot_spine_not_whnf hw.
  exact (hstep (dn_whnf_ne _ _ _ hw)).
Qed.

Lemma quot_ind_contraction_not_whnf Γ ind u decl mk u' decl' n1 n2 n3 n4 n5
    m1 m2 m3 Tq :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  principal_annotsb decl'.(cst_type)@[u'] [m1; m2; m3] = true ->
  typing Σ Γ n5.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  whnf Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) -> False.
Proof.
  intros d hk dmk hmk hspine hprin harg hrel hw. quot_spine_not_whnf hw.
  rw hspine (quot_mk_principal_spineb_eq dmk hmk) hprin in e0. discriminate e0.
Qed.

Lemma quot_ind_argument_not_whnf Γ ind u decl n1 n2 n3 n4 n5 Tq :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  typing Σ Γ n5.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  (whnf Σ Γ n5.(aa_arg) -> False) ->
  whnf Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) -> False.
Proof.
  intros d hk harg hrel hstep hw. quot_spine_not_whnf hw.
  exact (hstep (dn_whnf_ne _ _ _ hw)).
Qed.

Definition whne_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall u, whred1 Σ Γ t u -> False
  | _ => unit
  end.

Lemma normal_derivation_whne_no_step
    (hguard : IrrelevantCaseGuardConsistent) j
    (h : certified_derivation Σ j) : whne_step_property j.
Proof.
  induction h; cbn [whne_step_property] in *; try exact tt.
  all: intros w hu.
  (* Handle fixpoint neutrals before inversion exposes the outer application
     congruence. *)
  9:{ exfalso.
      destruct (normal_derivation_step_fix _ hu _ _ _ _ _ eq_refl e) as [hlt _].
      rw nth_error_None in e0. len in e0. lia. }
  9:{ exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [_ hcase]]].
      rw nth_error_map hnth in e0. cbn in e0. noconf e0.
      destruct hcase as [hc|[a' hstep]]; [|exact (IHh _ hstep)].
      unfold is_constructor in hc. rw nth_error_map hnth in hc. cbn in hc.
      pose proof (whne_not_value_former _ _ h) as hv.
      pose proof (isConstruct_app_value_former _ hc) as hvt. congruence. }
  9:{ exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [[Targ' [hT' hrel]] _]]].
      rw e0 in hnth. noconf hnth.
      exact (term_relevance_unique hT' t hrel i). }
  (* the four quotient neutrals likewise: the step names the matched node,
     which is then a [Quot.mk] spine where the neutral has it stuck, steps
     where the neutral has it neutral, or is relevant where it is irrelevant *)
  9:{ exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [noconf hnth|congruence].
      destruct hcase as [[mk [u' [decl' [m1 [m2 [m3 [[[dmk hmk] hspine] hprin]]]]]]]|[a' hstep]];
        [|exact (IHh _ hstep)].
      rw hspine (quot_mk_spineb_true dmk hmk) in e0. discriminate e0. }
  9:{ exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth [Tq' [hT' hrel]]] hcase]]]]; subst m;
        cbn in hnth; [noconf hnth|congruence].
      exact (term_relevance_unique hT' t hrel i). }
  9:{ exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [congruence|noconf hnth].
      destruct hcase as [[mk [u' [decl' [m1 [m2 [m3 [[[dmk hmk] hspine] hprin]]]]]]]|[a' hstep]];
        [|exact (IHh _ hstep)].
      rw hspine (quot_mk_principal_spineb_eq dmk hmk) (hprin eq_refl) in e0. discriminate e0. }
  9:{ exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth [Tq' [hT' hrel]]] hcase]]]]; subst m;
        cbn in hnth; [congruence|noconf hnth].
      exact (term_relevance_unique hT' t hrel i). }
  all: depelim hu.
  all: try solve [exfalso; eapply certified_whne_not_upA; eassumption].
  all: try quot_eliminator_absurd.
  all: try (exfalso; match goal with
    | W : certified_derivation Σ (nj_whne _ _) |- _ =>
        pose proof (whne_not_value_former _ _ W) as hw; discriminate hw
    end).
  all: try relevance_clash.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try congruence.
  all: try (now eapply IHh; eassumption).
  all: try head_absurd.
  all: try (exfalso; apply (f_equal head) in H;
    rw (head_tapp (mk_app_annot na sA sB A B a) f) head_mkApps in H;
    unfold isFixApp in e; rw H in e; discriminate e).
  all: try (exact (relevance_absurd d0 d e2 e)).
  all: try (match goal with
    | D : irrelevant_case_data _ _ _ _ _ ?brs, E : ?brs = [] |- _ =>
        pose proof (ic_one_branch D) as eb; congruence
    end).
  all: try (exfalso; apply (f_equal head) in H; rw head_mkApps in H; cbn in H;
    noconf H; congruence).
  - (* two lookups of one constant *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_constant_to_gen in dg, dg0; tea.
    rw (declared_constant_inj _ _ dg dg0) in e. congruence.
  - (* the irrelevant case is stuck because the two sides of its branch
       comparison differ, and contracts because they agree *)
    pose proof (hguard _ _ _ _ _ d0 d _ _ _ _
      hu1 hu2 h1 h2) as hg.
    congruence.
Qed.

(** So the weak-head reduction of the previous section is deterministic as
    soon as uniqueness of type normal forms is available. *)
Corollary whne_no_step_of_guard
    (hguard : IrrelevantCaseGuardConsistent) : whne_no_step.
Proof.
  intros Γ t u h hs.
  exact (normal_derivation_whne_no_step hguard _ h u hs).
Qed.

Lemma red_from_whnf_of_guard
    (hguard : IrrelevantCaseGuardConsistent) Γ t u :
  whnf Σ Γ t -> whred Σ Γ t u -> u = t.
Proof.
  intros hw hr. depelim hr; [reflexivity|].
  exfalso.
  exact (whnf_no_step_of_whne (whne_no_step_of_guard hguard)
    _ _ _ hw hr1).
Qed.

Corollary whne_no_step_of_unique (huniq : TypeNormalUnique) : whne_no_step.
Proof.
  exact (whne_no_step_of_guard (irrelevant_case_guard_unique huniq)).
Qed.

Corollary red_whnf_unique_of_unique (huniq : TypeNormalUnique) Γ t u v :
  whred Σ Γ t u -> whnf Σ Γ u ->
  whred Σ Γ t v -> whnf Σ Γ v ->
  u = v.
Proof.
  exact (red_whnf_unique (whnf_no_step_of_whne (whne_no_step_of_unique huniq))
    Γ t u v).
Qed.

(** The representatives chosen by the two reduction judgments are fixed by
    their source.  These are the facts used when comparing the recursive
    normalizations after two derivations have exposed their heads. *)
Lemma red_type_representative_unique (huniq : TypeNormalUnique)
    Γ A X Y s s' :
  deep_red_type Σ Γ A X s ->
  deep_red_type Σ Γ A Y s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique_of_unique; eassumption.
Qed.

Lemma red_term_representative_unique (huniq : TypeNormalUnique)
    Γ t X Y A B s s' :
  deep_red_term Σ Γ t X A s ->
  deep_red_term Σ Γ t Y B s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique_of_unique; eassumption.
Qed.

(** Normalizations of the same term at the same assigned type compare equal.
    Step determinism aligns their reductions, and typing uniqueness aligns
    their sorts and type forms. *)
Definition DeepNormalUnique : Type :=
  forall Γ t A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ t m A mA s' ->
    normal_form_eqb Σ n m = true.

Lemma type_whnf_sort_unique Γ s n m S S' :
  deep_type_whnf Σ Γ (tSort s) n S ->
  deep_type_whnf Σ Γ (tSort s) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try apply normal_form_eqb_refl.
  all: try (match goal with
       | H : certified_derivation Σ (nj_whne _ (tSort _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
Qed.

Lemma type_sort_unique Γ s n m S S' :
  deep_type Σ Γ (tSort s) n S ->
  deep_type Σ Γ (tSort s) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'.
  depelim h1. depelim h'1.
  pose proof (red_from_sort h1_1) as ->.
  pose proof (red_from_sort h'1_1) as ->.
  exact (type_whnf_sort_unique _ _ _ _ _ _ h2 h'2).
Qed.

Lemma type_whnf_product_unique (huniq : TypeNormalUnique)
    Γ na sA sB A B n m S S' :
  deep_type_whnf Σ Γ (tProd na sA sB A B) n S ->
  deep_type_whnf Σ Γ (tProd na sA sB A B) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_whne _ (tProd _ _ _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
  rw (normal_form_eqb_el _ _ _ _ _ (huniq _ _ _ _ _ _ h1 h'1)
      (normal_sort_eqb_refl _ _))
    (normal_form_eqb_el _ _ _ _ _ (huniq _ _ _ _ _ _ h2 h'2)
      (normal_sort_eqb_refl _ _)).
  reflexivity.
Qed.

Lemma type_product_unique (huniq : TypeNormalUnique)
    Γ na sA sB A B n m S S' :
  deep_type Σ Γ (tProd na sA sB A B) n S ->
  deep_type Σ Γ (tProd na sA sB A B) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) A'
    eq_refl h1_1) as ->.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) A'0
    eq_refl h'1_1) as ->.
  exact (type_whnf_product_unique huniq _ _ _ _ _ _ _ _ _ _
    h2 h'2).
Qed.

Definition ArgsNormalUnique : Type :=
  forall Γ args Δ n m,
    deep_args Σ Γ args Δ n ->
    deep_args Σ Γ args Δ m ->
    normal_form_eqb Σ n m = true.

Definition args_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args Δ n =>
      forall m, deep_args Σ Γ args Δ m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_args_unique (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : args_unique_property j.
Proof.
  induction h; cbn [args_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw (hterm _ _ _ _ _ _ _ _ _ h2 hm2) (IHh3 _ hm3).
    reflexivity.
  - intros m hm. depelim hm. exact (IHh _ hm).
Qed.

Lemma args_unique_of_term_unique (hterm : DeepNormalUnique) : ArgsNormalUnique.
Proof.
  intros Γ args Δ n m h hm.
  exact (normal_derivation_args_unique hterm _ h m hm).
Qed.

Definition ContextNormalUnique : Type :=
  forall Γ Δ n m,
    deep_context Σ Γ Δ n ->
    deep_context Σ Γ Δ m ->
    normal_form_eqb Σ n m = true.

Definition context_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_context Γ Δ n =>
      forall m, deep_context Σ Γ Δ m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_context_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : context_unique_property j.
Proof.
  induction h; cbn [context_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw !eqb_refl ?normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h2 hm2) (IHh1 _ hm1). reflexivity.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw eqb_refl normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h2 hm2)
       (hterm _ _ _ _ _ _ _ _ _ h3 hm3) (IHh1 _ hm1).
    reflexivity.
Qed.

Lemma context_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) :
    ContextNormalUnique.
Proof.
  intros Γ Δ n m h hm.
  exact (normal_derivation_context_unique htype hterm _ h m hm).
Qed.

Definition BranchesNormalUnique : Type :=
  forall Γ ci md id p k ctors brs n m,
    deep_branches Σ Γ ci md id p k ctors brs n ->
    deep_branches Σ Γ ci md id p k ctors brs m ->
    normal_form_eqb Σ n m = true.

Definition branches_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      forall m, deep_branches Σ Γ ci md id p k ctors brs m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_branches_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    (hctx : ContextNormalUnique) j (h : certified_derivation Σ j) :
    branches_unique_property j.
Proof.
  induction h; cbn [branches_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw (hctx _ _ _ _ h1 hm1)
       (htype _ _ _ _ _ _ h2 hm2)
       (hterm _ _ _ _ _ _ _ _ _ h3 hm3) (IHh4 _ hm4).
    reflexivity.
Qed.

Lemma branches_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) :
    BranchesNormalUnique.
Proof.
  intros Γ ci md id p k ctors brs n m h hm.
  exact (normal_derivation_branches_unique htype hterm
    (context_unique_of_type_term_unique htype hterm) _ h m hm).
Qed.

Definition MfixNormalUnique : Type :=
  forall Γ Ξ defs n m,
    deep_mfix Σ Γ Ξ defs n ->
    deep_mfix Σ Γ Ξ defs m ->
    normal_form_eqb Σ n m = true.

Definition mfix_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      forall m, deep_mfix Σ Γ Ξ defs m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_mfix_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : mfix_unique_property j.
Proof.
  induction h; cbn [mfix_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw !eqb_refl.
    rw (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h1 hm1)
         (normal_sort_eqb_refl _ _))
       (hterm _ _ _ _ _ _ _ _ _ h2 hm2) (IHh3 _ hm3).
    reflexivity.
Qed.

Lemma mfix_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) : MfixNormalUnique.
Proof.
  intros Γ Ξ defs n m h hm.
  exact (normal_derivation_mfix_unique htype hterm _ h m hm).
Qed.

Lemma type_whnf_ind_unique (hargs : ArgsNormalUnique)
    Γ i u args n m S S' :
  deep_type_whnf Σ Γ (tInd i u args) n S ->
  deep_type_whnf Σ Γ (tInd i u args) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  all: pose proof d as dg; pose proof d0 as dg0.
  all: unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
  all: destruct (declared_inductive_inj dg dg0) as [<- <-].
  all: try congruence.
  - cbn [normal_form_eqb]. rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
    exact (hargs _ _ _ _ _ h h').
  - assert (v0 = v) as -> by congruence.
    cbn [normal_form_eqb].
    rw eqb_refl normal_sort_eqb_refl (normal_form_eqb_refl _ (masked_instance v u)).
    exact (el_args_eqb _ _ _ _ _ (hargs _ _ _ _ _ h h')).
Qed.

Lemma type_ind_unique (hargs : ArgsNormalUnique)
    Γ i u args n m S S' :
  deep_type Σ Γ (tInd i u args) n S ->
  deep_type Σ Γ (tInd i u args) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_value_former Γ (tInd i u args) A'
    eq_refl h1_1) as ->.
  pose proof (red_from_value_former Γ (tInd i u args) A'0
    eq_refl h'1_1) as ->.
  exact (type_whnf_ind_unique hargs _ _ _ _ _ _ _ _ h2 h'2).
Qed.

Definition NeutralNormalUnique : Type :=
  forall Γ t A B n m s s',
    deep_neutral Σ Γ t n A s ->
    deep_neutral Σ Γ t m B s' ->
    normal_form_eqb Σ n m = true.

Lemma type_whnf_neutral_unique (hneutral : NeutralNormalUnique)
    Γ A n m s s' :
  whne Σ Γ A ->
  deep_type_whnf Σ Γ A n s ->
  deep_type_whnf Σ Γ A m s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hw h h'. depelim h; depelim h'.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try (exfalso; exact (whne_not_up _ _ _ _ hw)).
  exact (hneutral _ _ _ _ _ _ _ _ h2 h'2).
Qed.

Lemma type_neutral_unique
    (hguard : IrrelevantCaseGuardConsistent)
    (hneutral : NeutralNormalUnique) Γ A n m s s' :
  whne Σ Γ A ->
  deep_type Σ Γ A n s ->
  deep_type Σ Γ A m s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hw h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_whnf_of_guard hguard Γ A A'
    (dn_whnf_ne Σ Γ A hw) h1_1) as ->.
  pose proof (red_from_whnf_of_guard hguard Γ A A'0
    (dn_whnf_ne Σ Γ A hw) h'1_1) as ->.
  exact (type_whnf_neutral_unique hneutral _ _ _ _ _ _ hw h2 h'2).
Qed.

(** The two atomic neutrals carry no recursively normalized components.
    Reducing their inferred types does not change the comparison form. *)
Definition neutral_rel_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tRel i) n _ _ => n = nfRel i
  | _ => unit
  end.

Lemma normal_derivation_neutral_rel_form j (h : certified_derivation Σ j) :
    neutral_rel_form_property j.
Proof.
  induction h; cbn [neutral_rel_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - reflexivity.
  - exact IHh.
  - exact IHh1.
Qed.

Definition neutral_const_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tConst c u) n _ _ => n = nfConst c (normal_instance u)
  | _ => unit
  end.

Lemma normal_derivation_neutral_const_form j (h : certified_derivation Σ j) :
    neutral_const_form_property j.
Proof.
  induction h; cbn [neutral_const_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - reflexivity.
  - exact IHh.
  - exact IHh1.
Qed.

Lemma neutral_rel_unique Γ i A B n m s s' :
  deep_neutral Σ Γ (tRel i) n A s ->
  deep_neutral Σ Γ (tRel i) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  rw (normal_derivation_neutral_rel_form _ h)
    (normal_derivation_neutral_rel_form _ h').
  apply normal_form_eqb_refl.
Qed.

Lemma neutral_const_unique Γ c u A B n m s s' :
  deep_neutral Σ Γ (tConst c u) n A s ->
  deep_neutral Σ Γ (tConst c u) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  rw (normal_derivation_neutral_const_form _ h)
    (normal_derivation_neutral_const_form _ h').
  apply normal_form_eqb_refl.
Qed.

Lemma neutral_app_components_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ na sA sB A B a nf nf' nA nA' nB nB' narg narg' :
  normal_form_eqb Σ nf nf' = true ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A nA' sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  deep_type Σ (Γ ,, vass na sA A) B nB' sB ->
  deep_normal Σ Γ a narg A nA sA ->
  deep_normal Σ Γ a narg' A nA' sA ->
  normal_form_eqb Σ
    (nfApp na.(binder_relevance) sA sB nf nA nB narg)
    (nfApp na.(binder_relevance) sA sB nf' nA' nB' narg') = true.
Proof.
  intros efn hA hA' hB hB' ha ha'.
  cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
  rw efn
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ hA hA') (normal_sort_eqb_refl _ _))
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ hB hB')
        (normal_sort_eqb_refl _ _))
     (hterm _ _ _ _ _ _ _ _ _ ha ha').
  reflexivity.
Qed.

Lemma neutral_proj_components_unique
    (hterm : DeepNormalUnique)
    Γ p u params s md nparams nparams' nc nc' :
  deep_args Σ Γ params
    (List.rev (subst_instance u (ind_params md : context))) nparams ->
  deep_args Σ Γ params
    (List.rev (subst_instance u (ind_params md : context))) nparams' ->
  normal_form_eqb Σ nc nc' = true ->
  normal_form_eqb Σ
    (nfProj p (normal_instance u) nparams s nc)
    (nfProj p (normal_instance u) nparams' s nc') = true.
Proof.
  intros hparams hparams' ec.
  cbn [normal_form_eqb]. rw eqb_refl normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance u))
     (args_unique_of_term_unique hterm _ _ _ _ _ hparams hparams') ec.
  reflexivity.
Qed.

(** When the head of an application is not a fixpoint, its neutral form has
    the application constructor.  The reduction-of-type rule leaves that
    form untouched. *)
Definition neutral_app_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tApp na sa sb A B f a) n _ _ =>
      isFixApp f = false ->
      ∑ nf nA nB narg,
        n = nfApp na.(binder_relevance) sa sb nf nA nB narg
  | _ => unit
  end.

Lemma normal_derivation_neutral_app_form j (h : certified_derivation Σ j) :
    neutral_app_form_property j.
Proof.
  induction h; cbn [neutral_app_form_property] in *; try exact tt.
  - intros _. exists nf, nA, nB, narg. reflexivity.
  - destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn [neutral_app_form_property]; try exact tt.
    intro hf. exfalso.
    unfold isFixApp in hf.
    apply (f_equal head) in em. rw head_mkApps in em. cbn in em.
    rw (head_tapp (mk_app_annot na sA sB t1_1 t1_2 t1_4) t1_3) in em.
    rw -em in hf. discriminate hf.
  - exact IHh.
  - exact IHh1.
Qed.

Lemma neutral_app_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ na sa sb A B f a n m X Y sx sy :
  isFixApp f = false ->
  (* The head derivations may infer different types, so the hypothesis
     quantifies over both. *)
  (forall nf nf' Tf Tf' S S',
    deep_neutral Σ Γ f nf Tf S ->
    deep_neutral Σ Γ f nf' Tf' S' ->
    normal_form_eqb Σ nf nf' = true) ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) n X sx ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) m Y sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hf hfun h h'.
  destruct (normal_derivation_neutral_app_form _ h hf)
    as (nf & nA & nB & narg & ->).
  destruct (normal_derivation_neutral_app_form _ h' hf)
    as (nf' & nA' & nB' & narg' & ->).
  destruct (normal_derivation_neutral_app_inv h)
    as (na0 & A0 & B0 & f0 & a0 & S & Tf & he & hr & hl & hft & hfn & hA & hB & ha).
  destruct (normal_derivation_neutral_app_inv h')
    as (na1 & A1 & B1 & f1 & a1 & S' & Tf' & he' & hr' & hl' & hft' & hfn' & hA' & hB' & ha').
  noconf he. noconf he'.
  eapply (neutral_app_components_unique htype hterm);
    [exact (hfun _ _ _ _ _ _ hfn hfn')|eassumption..].
Qed.

Definition neutral_proj_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tProj p u params s c) n _ _ =>
      ∑ nparams nc,
        n = nfProj p (normal_instance u) nparams s nc
  | _ => unit
  end.

Lemma normal_derivation_neutral_proj_form j (h : certified_derivation Σ j) :
    neutral_proj_form_property j.
Proof.
  induction h; cbn [neutral_proj_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - exists nparams, nc. reflexivity.
  - exact IHh.
  - exact IHh1.
Qed.

Lemma neutral_proj_unique
    (hterm : DeepNormalUnique)
    Γ p u params s c n m X Y sx sy :
  (* As at the application: the scrutinee is neutral at its own type. *)
  (forall nc nc' Tc Tc' sr sr',
    deep_neutral Σ Γ c nc Tc sr ->
    deep_neutral Σ Γ c nc' Tc' sr' ->
    normal_form_eqb Σ nc nc' = true) ->
  deep_neutral Σ Γ (tProj p u params s c) n X sx ->
  deep_neutral Σ Γ (tProj p u params s c) m Y sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hscrut h h'.
  destruct (normal_derivation_neutral_proj_form _ h)
    as (nparams & nc & ->).
  destruct (normal_derivation_neutral_proj_form _ h')
    as (nparams' & nc' & ->).
  destruct (normal_derivation_neutral_proj_inv h)
    as (u0 & params0 & c0 & md & id & cd & pd & sr & nI & nfield & Tc & src &
        he & ei & hd & hlen & hI & hparams & hct & hc & hfield & hs).
  destruct (normal_derivation_neutral_proj_inv h')
    as (u1 & params1 & c1 & md' & id' & cd' & pd' & sr' & nI' & nfield' & Tc' & src' &
        he' & ei' & hd' & hlen' & hI' & hparams' & hct' & hc' & hfield' & hs').
  noconf he. noconf he'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_projection_to_gen in hdg, hdg'; tea.
  destruct (declared_projection_inj hdg hdg') as [<- [<- [<- <-]]].
  eapply (neutral_proj_components_unique hterm);
    [eassumption|eassumption|
      exact (hscrut _ _ _ _ _ _ hc hc')].
Qed.

Definition type_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ A n s =>
      forall m s', deep_type Σ Γ A m s' ->
        normal_form_eqb Σ n m = true
  | nj_type_whnf Γ A n s =>
      forall m s', deep_type_whnf Σ Γ A m s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_type_unique
    (hnf : whnf_no_step) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) j
    (h : certified_derivation Σ j) : type_unique_property j.
Proof.
  induction h; cbn [type_unique_property] in *; try exact tt.
  - intros m s' hm. depelim hm.
    pose proof (red_type_representative_unique_of_no_step hnf
      _ _ _ _ _ _ h1 hm1) as ->.
    exact (IHh2 _ _ hm2).
  - intros m s' hm. exact (type_whnf_sort_unique _ _ _ _ _ _
      (dn_type_sort Σ Γ s S t e) hm).
  - intros m s' hm. depelim hm.
    + cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
      rw (normal_form_eqb_el _ _ _ _ _ (IHh1 _ _ hm1) (normal_sort_eqb_refl _ _))
        (normal_form_eqb_el _ _ _ _ _ (IHh2 _ _ hm2) (normal_sort_eqb_refl _ _)).
      reflexivity.
    + exfalso. pose proof (whne_not_value_former _ _ hm1) as hv.
      discriminate hv.
  - intros m s' hm. exact (type_whnf_ind_unique
      (args_unique_of_term_unique hterm) _ _ _ _ _ _ _ _
      (dn_type_ind Σ Γ i u args mdecl idecl S nargs d e t e0 h) hm).
  - intros m s' hm. exact (type_whnf_ind_unique
      (args_unique_of_term_unique hterm) _ _ _ _ _ _ _ _
      (dn_type_indV Σ Γ i u args mdecl idecl v S nargs d e t e0 h) hm).
  - intros m s0 hm. depelim hm.
    + exfalso. match goal with
      | H : certified_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exfalso. match goal with
      | H : certified_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exfalso. match goal with
      | H : certified_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exfalso. match goal with
      | H : certified_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exact (hneutral _ _ _ _ _ _ _ _ h2 hm2).
    + exfalso. exact (whne_not_up _ _ _ _ h1).
  - (* a stuck lift: the other derivation is a stuck lift of the same body *)
    intros m s0 hm. depelim hm.
    + exfalso. exact (whne_not_up _ _ _ _ hm1).
    + match goal with H : certified_derivation Σ (nj_type_whnf _ _ _ _) |- _ =>
        exact (nf_up_eqb _ _ _ _ _ (IHh _ _ H)) end.
Qed.

Lemma type_unique_of_no_step_term_neutral
    (hnf : whnf_no_step) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) : TypeNormalUnique.
Proof.
  intros Γ A nA mA s s' h hm.
  exact (normal_derivation_type_unique hnf hterm hneutral _ h mA s' hm).
Qed.

Lemma type_unique_of_guard_term_neutral
    (hguard : IrrelevantCaseGuardConsistent)
    (hterm : DeepNormalUnique) (hneutral : NeutralNormalUnique) :
    TypeNormalUnique.
Proof.
  exact (type_unique_of_no_step_term_neutral
    (whnf_no_step_of_whne (whne_no_step_of_guard hguard))
    hterm hneutral).
Qed.

Definition spine_nil_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine _ _ _ [] n _ => n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_spine_nil_form j (h : certified_derivation Σ j) :
    spine_nil_form_property j.
Proof.
  induction h; cbn [spine_nil_form_property] in *; try exact tt.
  - reflexivity.
Qed.

Definition SpineNormalUnique : Type :=
  forall Γ h T T' args n m X Y,
    deep_spine Σ Γ h T args n X ->
    deep_spine Σ Γ h T' args m Y ->
    normal_form_eqb Σ n m = true.

Definition spine_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ h _ args n X =>
      forall T' m Y, deep_spine Σ Γ h T' args m Y ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_spine_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : spine_unique_property j.
Proof.
  induction h; cbn [spine_unique_property] in *; try exact tt.
  - intros U m Y hm. pose proof (normal_derivation_spine_nil_form _ hm) as ->.
    apply normal_form_eqb_refl.
  - (* Both walks consume the same list of annotations, so their rules align. *)
    intros U m Y hm. depelim hm.
    cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
    rw (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h2 hm1) (normal_sort_eqb_refl _ _))
       (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h3 hm2)
         (normal_sort_eqb_refl _ _))
       (hterm _ _ _ _ _ _ _ _ _ h4 hm3) (IHh7 _ _ _ hm7).
    reflexivity.
Qed.

Lemma spine_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) : SpineNormalUnique.
Proof.
  intros Γ h0 T T' args n m X Y h hm.
  exact (normal_derivation_spine_unique htype hterm _ h T' m Y hm).
Qed.

Lemma neutral_fix_components_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ mfix idx (decl : def sort term) args A B nds nds' nargs nargs' :
  deep_mfix Σ Γ (fix_context mfix) mfix nds ->
  deep_mfix Σ Γ (fix_context mfix) mfix nds' ->
  deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs A ->
  deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs' B ->
  normal_form_eqb Σ (nfFix idx nds nargs) (nfFix idx nds' nargs') = true.
Proof.
  intros hdefs hdefs' hargs hargs'.
  cbn [normal_form_eqb]. rw eqb_refl.
  rw (mfix_unique_of_type_term_unique htype hterm _ _ _ _ _ hdefs hdefs')
     (spine_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ hargs hargs').
  reflexivity.
Qed.

Definition neutral_fix_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ t n _ _ =>
      forall mfix idx args, t = mkApps (tFix mfix idx) args ->
        ∑ nds nargs, n = nfFix idx nds nargs
  | _ => unit
  end.

Lemma normal_derivation_neutral_fix_form j (h : certified_derivation Σ j) :
    neutral_fix_form_property j.
Proof.
  induction h; cbn [neutral_fix_form_property] in *; try exact tt.
  all: intros mfix' idx' args' he.
  all: try head_absurd.
  - apply (f_equal head) in he.
    rw (head_tapp (mk_app_annot na sA sB A B a) f) head_mkApps in he.
    unfold isFixApp in e. rw he in e. discriminate e.
  - apply mkApps_notApp_inj in he as [eh _]; [|reflexivity|reflexivity].
    noconf eh. exists nds, nargs. reflexivity.
  - exact (IHh _ _ _ he).
  - exact (IHh1 _ _ _ he).
Qed.

Lemma neutral_fix_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ mfix idx args n m A B s s' :
  deep_neutral Σ Γ (mkApps (tFix mfix idx) args) n A s ->
  deep_neutral Σ Γ (mkApps (tFix mfix idx) args) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  destruct (normal_derivation_neutral_fix_form _ h _ _ _ eq_refl)
    as (nds & nargs & ->).
  destruct (normal_derivation_neutral_fix_form _ h' _ _ _ eq_refl)
    as (nds' & nargs' & ->).
  destruct (normal_derivation_neutral_fix_inv h)
    as (mf & decl & ar & T & he & hdecl & ht & hg & hty & hbody & hw & hob & hdefs & hargs).
  destruct (normal_derivation_neutral_fix_inv h')
    as (mf' & decl' & ar' & T' & he' & hdecl' & ht' & hg' & hty' & hbody' & hw' & hob' & hdefs' & hargs').
  apply mkApps_notApp_inj in he as [eh ea]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in he' as [eh' ea']; [|reflexivity|reflexivity].
  noconf eh. noconf eh'. subst ar ar'.
  rw hdecl in hdecl'. noconf hdecl'.
  eapply neutral_fix_components_unique; eassumption.
Qed.

Definition neutral_case_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c brs) n _ _ =>
      ∑ nparams nctx nret nbs nc tests,
        n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
          (normal_instance p.(puinst)) nparams nctx nret nbs nc tests
  | _ => unit
  end.

Definition neutral_case_relevant_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c brs) n _ _ =>
      forall md id, declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_relevance) = Relevant ->
        ∑ nparams nctx nret nbs nc,
          n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
            (normal_instance p.(puinst)) nparams nctx nret nbs nc nfNil
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_relevant j
    (h : certified_derivation Σ j) : neutral_case_relevant_property j.
Proof.
  induction h; cbn [neutral_case_relevant_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - intros md id hd hr.
    exists nparams, nctx, nret, nbs, nc. reflexivity.
  - intros md id hd hr. exfalso.
    exact (relevance_absurd hd (ic_declared d) hr (ic_relevance d)).
  - intros md id hd hr. exfalso.
    exact (relevance_absurd hd d hr e0).
  - exact IHh.
  - exact IHh1.
Qed.

Lemma neutral_case_relevant_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ ci p c brs n m A B s s' md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  (forall nc nc' Tc Tc' si si',
    deep_neutral Σ Γ c nc Tc si ->
    deep_neutral Σ Γ c nc' Tc' si' ->
    normal_form_eqb Σ nc nc' = true) ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Γ (tCase ci p c brs) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hd hr hscrut h h'.
  destruct (normal_derivation_neutral_case_relevant _ h _ _ hd hr)
    as (nparams & nctx & nret & nbs & nc & ->).
  destruct (normal_derivation_neutral_case_relevant _ h' _ _ hd hr)
    as (nparams' & nctx' & nret' & nbs' & nc' & ->).
  destruct (normal_derivation_neutral_case_inv wfΣ hd hr h)
    as (ci0 & p0 & c0 & brs0 & md0 & id0 & si0 & sI0 & nI0 & Tc0 & nTc0 & ?s_nTc0 &
        he0 & _ & _ & _ & _ & _ & hd0 & _ & _ & _ & _ &
        hargs0 & hctx0 & hret0 & hbr0 & hc0 & _ & _ & _).
  destruct (normal_derivation_neutral_case_inv wfΣ hd hr h')
    as (ci1 & p1 & c1 & brs1 & md1 & id1 & si1 & sI1 & nI1 & Tc1 & nTc1 & ?s_nTc1 &
        he1 & _ & _ & _ & _ & _ & hd1 & _ & _ & _ & _ &
        hargs1 & hctx1 & hret1 & hbr1 & hc1 & _ & _ & _).
  noconf he0. noconf he1.
  pose proof hd0 as hdg0. pose proof hd1 as hdg1.
  unshelve eapply declared_inductive_to_gen in hdg0, hdg1; tea.
  destruct (declared_inductive_inj hdg0 hdg1) as [<- <-].
  cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hargs0 hargs1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hctx0 hctx1)
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ hret0 hret1)
        (normal_sort_eqb_refl _ _))
     (branches_el_gen_of_eqb _ _ _ _ _ (branches_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ _ hbr0 hbr1) (normal_sort_eqb_refl _ _))
     (hscrut _ _ _ _ _ _ hc0 hc1).
  reflexivity.
Qed.

Definition neutral_case_empty_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c []) n _ _ =>
      forall md id, declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
        ∑ nparams nctx nret nc,
          n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
            (normal_instance p.(puinst)) nparams nctx nret nfNil nc nfNil
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_empty j (h : certified_derivation Σ j) :
    neutral_case_empty_property j.
Proof.
  induction h; cbn [neutral_case_empty_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - destruct brs; [|exact tt].
    intros md id hd hctors hr. exfalso.
    exact (relevance_absurd d hd e hr).
  - destruct brs; [|exact tt].
    intros md id hd hctors hr. exfalso.
    pose proof (ic_one_branch d) as eb. discriminate eb.
  - intros md id hd hctors hr.
    exists nparams, nctx, nret, nc. reflexivity.
  - exact IHh.
  - exact IHh1.
Qed.

Lemma neutral_case_empty_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ ci p c n m A B s s' md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ (tCase ci p c []) n A s ->
  deep_neutral Σ Γ (tCase ci p c []) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hd hctors hr h h'.
  destruct (normal_derivation_neutral_case_empty _ h _ _ hd hctors hr)
    as (nparams & nctx & nret & nc & ->).
  destruct (normal_derivation_neutral_case_empty _ h' _ _ hd hctors hr)
    as (nparams' & nctx' & nret' & nc' & ->).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hr h)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & ?s_nI0 & he0 & _ & _ & _ & _ & _ &
        hd0 & _ & _ & _ & _ & hargs0 & hctx0 & hret0 & hc0).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hr h')
    as (ci1 & p1 & c1 & md1 & id1 & nI1 & ?s_nI1 & he1 & _ & _ & _ & _ & _ &
        hd1 & _ & _ & _ & _ & hargs1 & hctx1 & hret1 & hc1).
  noconf he0. noconf he1.
  destruct hc0 as [hreturn0 hnormal0].
  destruct hc1 as [hreturn1 hnormal1].
  pose proof hd0 as hdg0. pose proof hd1 as hdg1.
  unshelve eapply declared_inductive_to_gen in hdg0, hdg1; tea.
  destruct (declared_inductive_inj hdg0 hdg1) as [<- <-].
  cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hctx0 hctx1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hret0 hret1)
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ hreturn0 hreturn1)
        (normal_sort_eqb_refl _ _))
     (hterm _ _ _ _ _ _ _ _ _ hnormal0 hnormal1).
  reflexivity.
Qed.

Definition neutral_case_irrel_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ (tCase ci p c brs) n _ _ =>
      irrelevant_case_data Σ Γ ci p c brs ->
      ∑ nparams nctx nret nbs nc nl nr,
        n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
          (normal_instance p.(puinst)) nparams nctx nret nbs nc
          (nfCons nl (nfCons nr nfNil))
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_irrel j
    (h : certified_derivation Σ j) : neutral_case_irrel_property j.
Proof.
  induction h; cbn [neutral_case_irrel_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - intro d'. exfalso.
    exact (relevance_absurd d (ic_declared d') e (ic_relevance d')).
  - intro d'.
    exists nparams, nctx, nret, nbs, nc, nl, nr. reflexivity.
  - intro d'. exfalso.
    pose proof (ic_one_branch d') as eb. discriminate eb.
  - exact IHh.
  - exact IHh1.
Qed.

Lemma neutral_case_irrel_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ ci p c brs n m A B s s'
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Γ (tCase ci p c brs) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  destruct (normal_derivation_neutral_case_irrel _ h d)
    as (nparams & nctx & nret & nbs & nc & nl & nr & ->).
  destruct (normal_derivation_neutral_case_irrel _ h' d)
    as (nparams' & nctx' & nret' & nbs' & nc' & nl' & nr' & ->).
  destruct (normal_derivation_neutral_case_irrel_inv h)
    as (ci0 & p0 & c0 & brs0 & d0 & nI0 & ?s_nI0 & he0 & _ & _ & _ & _ & _ &
        hleft0 & hright0 & _ & _ & hargs0 & hctx0 & hret0 & hbr0 & hc0).
  destruct (normal_derivation_neutral_case_irrel_inv h')
    as (ci1 & p1 & c1 & brs1 & d1 & nI1 & ?s_nI1 & he1 & _ & _ & _ & _ & _ &
        hleft1 & hright1 & _ & _ & hargs1 & hctx1 & hret1 & hbr1 & hc1).
  noconf he0. noconf he1.
  destruct (ic_components_unique d0 d1) as [[[emd eid] ecd] ebr].
  rw emd eid in hargs1.
  rw emd eid in hctx1.
  rw emd eid in hret1.
  rw emd eid ecd ebr in hbr1.
  rw -(ic_context_unique d0 d1) -(ic_left_unique d0 d1) in hleft1.
  rw -(ic_context_unique d0 d1) -(ic_right_unique d0 d1) in hright1.
  cbn [normal_form_eqb list_el_gen]. rw !eqb_refl ?normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hargs0 hargs1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hctx0 hctx1)
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ hret0 hret1)
        (normal_sort_eqb_refl _ _))
     (branches_el_gen_of_eqb _ _ _ _ _ (branches_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ _ hbr0 hbr1) (normal_sort_eqb_refl _ _))
     (hterm _ _ _ _ _ _ _ _ _ hc0 hc1)
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ hleft0 hleft1)
        (normal_sort_eqb_refl _ _))
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ hright0 hright1)
        (normal_sort_eqb_refl _ _)).
  reflexivity.
Qed.

Definition neutral_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall m B s', deep_neutral Σ Γ t m B s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_neutral_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : neutral_unique_property j.
Proof.
  induction h; cbn [neutral_unique_property] in *; try exact tt.
  - intros m B s' hm. eapply neutral_rel_unique; [econstructor; eassumption|exact hm].
  - intros m B s' hm. eapply neutral_const_unique; [econstructor; eassumption|exact hm].
  - intros m B0 s' hm.
    eapply (neutral_app_unique htype hterm); [exact e| | |exact hm].
    + intros nf0 nf1 Tf0 Tf1 S0 S1 hf0 hf1.
      eapply normal_form_eqb_trans;
        [apply normal_form_eqb_sym; exact (IHh2 _ _ _ hf0)|exact (IHh2 _ _ _ hf1)].
    + eapply dn_neutral_app; eassumption.
  - intros m B s' hm.
    eapply (neutral_proj_unique hterm); [| |exact hm].
    + intros nc0 nc1 Tc0 Tc1 sr0 sr1 hc0 hc1.
      eapply normal_form_eqb_trans;
        [apply normal_form_eqb_sym; exact (IHh4 _ _ _ hc0)|exact (IHh4 _ _ _ hc1)].
    + eapply dn_neutral_proj; eassumption.
  - intros m B s' hm.
    eapply (neutral_case_relevant_unique htype hterm);
      [exact d|exact e| | |exact hm].
    + intros nc0 nc1 Tc0 Tc1 si0 si1 hc0 hc1.
      eapply normal_form_eqb_trans;
        [apply normal_form_eqb_sym; exact (IHh7 _ _ _ hc0)|exact (IHh7 _ _ _ hc1)].
    + eapply dn_neutral_case; eassumption.
  - intros m B s' hm.
    eapply (neutral_case_irrel_unique htype hterm Γ ci p c brs
      _ _ _ _ _ _ d);
      [eapply dn_neutral_case_irrel; eassumption|exact hm].
  - intros m B s' hm.
    eapply (neutral_case_empty_unique htype hterm);
      [exact d|exact e|exact e0|eapply dn_neutral_case_empty; eassumption|exact hm].
  - intros m B s' hm.
    eapply (neutral_fix_unique htype hterm);
      [eapply dn_neutral_fix; eassumption|exact hm].
  - intros m B s'' hm. exact (IHh _ _ _ hm).
  - intros m B s' hm. exact (IHh1 _ _ _ hm).
Qed.

Lemma neutral_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) :
    NeutralNormalUnique.
Proof.
  intros Γ t A B n m s s' h hm.
  exact (normal_derivation_neutral_unique htype hterm _ h m B s' hm).
Qed.

Definition neutral_whne_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ _ _ => certified_derivation Σ (nj_whne Γ t)
  | _ => unit
  end.

Lemma normal_derivation_neutral_whne {j} (h : certified_derivation Σ j) :
  neutral_whne_property j.
Proof using wfΣ gc.
  induction h; cbn [neutral_whne_property] in *; try exact tt; try assumption.
  2:{ eapply dn_whne_case_empty; try eassumption; reflexivity. }
  eapply dn_whne_case_irrel; eassumption.
Qed.

Lemma neutral_not_value_former Γ t n A s :
  deep_neutral Σ Γ t n A s -> value_former t = false.
Proof.
  intro h. exact (whne_not_value_former _ _ (normal_derivation_neutral_whne h)).
Qed.

Definition type_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type_whnf Γ A _ _ => whnf Σ Γ A
  | _ => unit
  end.

Lemma normal_whnf_sort_unique Γ s S n m nS mS U V :
  deep_normal_whnf Σ Γ (tSort s) n (tSort S) nS U ->
  deep_normal_whnf Σ Γ (tSort s) m (tSort S) mS V ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try apply normal_form_eqb_refl.
  all: try (match goal with
       | H : whne Σ _ (tSort _) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  all: match goal with
       | H : certified_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
           pose proof (normal_derivation_neutral_whne H) as hw;
           pose proof (whne_not_value_former _ _ hw) as hv;
           discriminate hv
       end.
Qed.

Lemma normal_whnf_product_unique (htype : TypeNormalUnique)
    Γ na sA sB A B S n m nS mS U V :
  deep_normal_whnf Σ Γ (tProd na sA sB A B) n (tSort S) nS U ->
  deep_normal_whnf Σ Γ (tProd na sA sB A B) m (tSort S) mS V ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
           pose proof (normal_derivation_neutral_whne H) as hw;
           pose proof (whne_not_value_former _ _ hw) as hv;
           discriminate hv
       end).
  cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
  rw (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h2 h'2) (normal_sort_eqb_refl _ _))
    (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h3 h'3)
      (normal_sort_eqb_refl _ _)).
  reflexivity.
Qed.

Lemma normal_whnf_ind_unique (hargs : ArgsNormalUnique)
    Γ i u args S n m nS mS U V :
  deep_normal_whnf Σ Γ (tInd i u args) n (tSort S) nS U ->
  deep_normal_whnf Σ Γ (tInd i u args) m (tSort S) mS V ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
           pose proof (normal_derivation_neutral_whne H) as hw;
           pose proof (whne_not_value_former _ _ hw) as hv;
           discriminate hv
       end).
  all: pose proof d as dg; pose proof d0 as dg0.
  all: unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
  all: destruct (declared_inductive_inj dg dg0) as [<- <-].
  all: try congruence.
  - cbn [normal_form_eqb]. rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
    exact (hargs _ _ _ _ _ h2 h'2).
  - assert (v0 = v) as -> by congruence.
    cbn [normal_form_eqb].
    rw eqb_refl normal_sort_eqb_refl (normal_form_eqb_refl _ (masked_instance v u)).
    exact (el_args_eqb _ _ _ _ _ (hargs _ _ _ _ _ h2 h'2)).
Qed.

(** A primitive value is never typed at a product: its primitive type has a
    constant head, which product injectivity separates from any product. *)
Lemma prim_not_at_product Γ p na sA sB A B r :
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ (tPrim p) (tProd na sA sB A B) -> False.
Proof.
  intros sorted h.
  assert (base : forall T, typing Σ Γ (tPrim p) T -> ∑ c cd, primitive_constant Σ (prim_val_tag p) = Some c ×
    declared_constant Σ c cd × primitive_invariants (prim_val_tag p) cd ×
    primitive_typing_hyps typing Σ Γ p × typing Σ Γ (tPrim p) (prim_type p c)).
  { clear step_is_unique. intros T hT. depind hT; [|eauto..]. do 2 eexists. repeat split; try eassumption.
    eapply type_Prim; eassumption. }
  destruct (base _ h) as (c & cd & hc & hd & hinv & hyps & hbase).
  pose proof (ch := typing_unique wfΣ Γ _ _ _ h hbase).
  assert (whnfP : whnf Σ Γ (prim_type p c)).
  { destruct p as [tag m]; destruct m as [i|f|st|a]; cbn in hinv; destruct hinv as [_ hbod _]; simp prim_type.
    1-3: exact (dn_whnf_ne _ _ _ (dn_whne_const _ _ _ _ _ hd hbod)).
    cbn zeta. exact (dn_whnf_ne _ _ _ (dn_whne_app _ _ _ _ _ _ _ _ _ (dn_whne_const _ _ _ _ _ hd hbod) eq_refl (quot_eliminator_headb_const _ _ _))). }
  (* the chain collapses to a product on the right, which the primitive type
     is not *)
  assert (shape : is_prod (prim_type p c) = false).
  { destruct p as [tag m]; destruct m as [i|f|st|a]; simp prim_type; reflexivity. }
  pose proof (chain_lagree wfΣ hNorm hInj sorted (dn_whnf_prod _ _ _ _ _ _ _) whnfP ch) as la.
  inversion la; subst; try discriminate.
  match goal with H : tProd _ _ _ _ _ = prim_type p c |- _ =>
    rw -H in shape; discriminate shape end.
Qed.

Lemma prim_not_at_ind Γ p i u args r :
  typing Σ Γ (tInd i u args) (tSort r) ->
  typing Σ Γ (tPrim p) (tInd i u args) -> False.
Proof.
  intros sorted h.
  assert (base : forall T, typing Σ Γ (tPrim p) T -> ∑ c cd, primitive_constant Σ (prim_val_tag p) = Some c ×
    declared_constant Σ c cd × primitive_invariants (prim_val_tag p) cd ×
    primitive_typing_hyps typing Σ Γ p × typing Σ Γ (tPrim p) (prim_type p c)).
  { clear step_is_unique. intros T hT. depind hT; [|eauto..]. do 2 eexists. repeat split; try eassumption.
    eapply type_Prim; eassumption. }
  destruct (base _ h) as (c & cd & hc & hd & hinv & hyps & hbase).
  pose proof (ch := typing_unique wfΣ Γ _ _ _ h hbase).
  assert (whnfP : whnf Σ Γ (prim_type p c)).
  { destruct p as [tag m]; destruct m as [i'|f|st|a]; cbn in hinv; destruct hinv as [_ hbod _]; simp prim_type.
    1-3: exact (dn_whnf_ne _ _ _ (dn_whne_const _ _ _ _ _ hd hbod)).
    cbn zeta. exact (dn_whnf_ne _ _ _ (dn_whne_app _ _ _ _ _ _ _ _ _ (dn_whne_const _ _ _ _ _ hd hbod) eq_refl (quot_eliminator_headb_const _ _ _))). }
  assert (coreP : lift_core (prim_type p c) = prim_type p c).
  { destruct p as [tag m]; destruct m as [i'|f|st|a]; simp prim_type; reflexivity. }
  pose proof (conv := chain_core_collapse wfΣ hNorm hInj sorted (dn_whnf_ind _ _ _ _ _)
    whnfP eq_refl eq_refl coreP ch).
  destruct (PCUICAnnotatedTypingBoundary.prim_type_sorting (typing_wf_local h) hd hinv hyps) as [r' sortedP].
  assert (notInd : forall j uj aj, prim_type p c <> tInd j uj aj).
  { intros j uj aj shape.
    destruct p as [tag m]; destruct m as [i'|f|st|a]; simp prim_type in shape; discriminate shape. }
  assert (notUp : forall sb s' X, prim_type p c <> tUp sb s' X).
  { intros sb s' X shape.
    destruct p as [tag m]; destruct m as [i'|f|st|a]; simp prim_type in shape; discriminate shape. }
  destruct conv as [conv|lifted].
  - destruct (type_ctor_inj_ind_left hInj Γ  i u args _ r r' r
      (dn_whnf_ind _ _ _ _ _) whnfP sorted sortedP conv) as [same|irr].
    + destruct same as (? & ? & ? & ? & shape & _). exact (notInd _ _ _ shape).
    + unfold ind_agreement_irr in irr.
      repeat match type of irr with
      | sigT _ => destruct irr as [? irr]
      | prod _ _ => destruct irr as [_ irr]
      end.
      destruct irr as [shape|[sb [s' shape]]].
      * exact (notInd _ _ _ shape).
      * exact (notUp _ _ _ shape).
  - destruct lifted as (? & ? & ? & ? & ? & ? & ? & ? & _ & shape & _).
    exact (notInd _ _ _ shape).
Qed.

Lemma normal_whnf_function_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ f na sA sB A B n m nA mA s s' :
  deep_normal_whnf Σ Γ f n (tProd na sA sB A B) nA s ->
  deep_normal_whnf Σ Γ f m (tProd na sA sB A B) mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
  all: try (exfalso; match goal with
    | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H end).
  all: try (exfalso; match goal with h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ => exact (prim_not_at_product _ _ _ _ _ _ _ _ hs h) end).
  all: try (exfalso; match goal with
    | h : prim_type _ _ = tProd _ _ _ _ _ |- _ => simp prim_type in h; discriminate h
    | h : tProd _ _ _ _ _ = prim_type _ _ |- _ => simp prim_type in h; discriminate h end).
  cbn [normal_form_eqb]. rw !eqb_refl ?normal_sort_eqb_refl.
  rw (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h1 h'1) (normal_sort_eqb_refl _ _))
     (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h2 h'2)
        (normal_sort_eqb_refl _ _))
     (hterm _ _ _ _ _ _ _ _ _ h3 h'3).
  reflexivity.
Qed.

(** The two type forms of one inductive node stand at equal sorts: each
    records the declared sort up to the sort comparison. *)
Lemma type_ind_sort_eqb Γ i u args n S :
  deep_type Σ Γ (tInd i u args) n S ->
  ∑ md id, declared_inductive Σ i md id ×
    normal_sort_eqb Σ S id.(ind_sort)@[u] = true.
Proof.
  intros h. depelim h. depelim h1.
  pose proof (red_from_value_former Γ (tInd i u args) _ eq_refl h1_1) as ->.
  depelim h2; try nf_up_absurd.
  - exists mdecl, idecl. split; assumption.
  - exists mdecl, idecl. split; assumption.
  - exfalso.
    match goal with
    | H : certified_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
        pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
    end.
Qed.

Lemma type_ind_sort_unique Γ i u args n m S S' :
  deep_type Σ Γ (tInd i u args) n S ->
  deep_type Σ Γ (tInd i u args) m S' ->
  normal_sort_eqb Σ S S' = true.
Proof.
  intros h h'.
  destruct (type_ind_sort_eqb _ _ _ _ _ _ h) as [md [id [d e]]].
  destruct (type_ind_sort_eqb _ _ _ _ _ _ h') as [md' [id' [d' e']]].
  pose proof d as dg. pose proof d' as dg'.
  unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
  destruct (declared_inductive_inj dg dg') as [-> ->].
  eapply normal_sort_eqb_trans; [exact e|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma normal_whnf_construct_unique (htype : TypeNormalUnique)
    (hargs : ArgsNormalUnique)
    Γ i k u args ind v params n m nI mI s s' :
  deep_normal_whnf Σ Γ (tConstruct i k u args) n
    (tInd ind v params) nI s ->
  deep_normal_whnf Σ Γ (tConstruct i k u args) m
    (tInd ind v params) mI s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
  all: try (exfalso; match goal with
    | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H end).
  all: try (match goal with
       | H : certified_derivation Σ (nj_neutral _ (tConstruct _ _ _ _) _ _ _) |- _ =>
           pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
           discriminate hv
       end).
  all: try head_absurd.
  1:{ pose proof d as dg. pose proof d0 as dg0.
      unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
      destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
      cbn [normal_form_eqb].
      rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
      exact (hargs _ _ _ _ _ h2 h'2). }
  all: try (exfalso; pose proof d as dg; pose proof d0 as dg0;
    unshelve eapply declared_constructor_to_gen in dg, dg0; tea;
    destruct (declared_constructor_inj dg dg0) as [-> [-> ->]]; congruence).
  all: try (exfalso;
    pose proof (declared_constructor_inductive' d) as dg;
    pose proof (declared_constructor_inductive' d0) as dg0;
    unshelve eapply declared_inductive_to_gen in dg, dg0; tea;
    destruct (declared_inductive_inj dg dg0) as [_ ->];
    congruence).
  1:{ pose proof d as dg. pose proof d0 as dg0.
      unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
      destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
      assert (vr0 = vr) as -> by congruence.
      cbn [normal_form_eqb].
      rw !eqb_refl (normal_form_eqb_refl _ (ctor_mask vr u)).
      cbn [andb]. apply andb_true_iff; split.
      - exact (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h3 h'3)
          (type_ind_sort_unique _ _ _ _ _ _ _ _ h3 h'3)).
      - exact (nf_skipn_eqb _ _ _ _ (hargs _ _ _ _ _ h2 h'2)). }
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
  destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
  cbn [normal_form_eqb].
  rw !eqb_refl (normal_form_eqb_refl _ (normal_instance v)).
  exact (hargs _ _ _ _ _ h2 h'2).
Qed.

Lemma normal_whnf_cofix_unique
    (hargs : ArgsNormalUnique) (hmfix : MfixNormalUnique)
    (hspine : SpineNormalUnique)
    Γ mfix idx args i u params n m nI mI s s' :
  deep_normal_whnf Σ Γ (mkApps (tCoFix mfix idx) args) n
    (tInd i u params) nI s ->
  deep_normal_whnf Σ Γ (mkApps (tCoFix mfix idx) args) m
    (tInd i u params) mI s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
  all: try (exfalso; match goal with
    | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H end).
  all: try (match goal with
    | H : mkApps (tCoFix _ _) _ = tConstruct _ _ _ _ |- _ =>
        apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H
    | H : tConstruct _ _ _ _ = mkApps (tCoFix _ _) _ |- _ =>
        apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H
    end).
  1:{ pose proof d as dg. pose proof d0 as dg0.
      unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
      destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
      cbn [normal_form_eqb].
      rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
      exact (hargs _ _ _ _ _ h2 h'2). }
  1:{ exfalso.
      pose proof (declared_constructor_inductive' d) as dg.
      pose proof d0 as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  1:{ exfalso. pose proof (normal_derivation_neutral_whne h'2) as hw.
      exact (whne_not_mkApps_cofix _ _ _ _ hw). }
  all: try (exfalso; match goal with
    | H : certified_derivation Σ (nj_neutral _ (mkApps (tCoFix _ _) _) _ _ _) |- _ =>
        pose proof (normal_derivation_neutral_whne H) as hw;
        exact (whne_not_mkApps_cofix _ _ _ _ hw)
    end).
  1:{ exfalso.
      pose proof d as dg.
      pose proof (declared_constructor_inductive' d0) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea].
  noconf eh. subst args0.
  destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [eh ea].
  noconf eh. subst args1.
  assert (decl = decl0) by congruence. subst decl0.
  cbn [normal_form_eqb]. rw eqb_refl.
  rw (hmfix _ _ _ _ _ h2 h'2)
     (hspine _ _ _ _ _ _ _ _ _ h3 h'3).
  reflexivity.
Qed.

Lemma normal_whnf_record_unique (hargs : ArgsNormalUnique)
    Γ t i u params n m nI mI s s' md id cd
    (drec : declared_constructor Σ (i, 0) md id cd)
    (erec : eta_record id = true) :
  deep_normal_whnf Σ Γ t n (tInd i u params) nI s ->
  deep_normal_whnf Σ Γ t m (tInd i u params) mI s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h.
  all: try (exfalso; match goal with
    | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H end).
  1:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof (declared_constructor_inductive' d) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  1:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof (declared_constructor_inductive' d) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof d as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      specialize (e i u params md id eq_refl
        (declared_constructor_inductive' drec)).
      congruence. }
  depelim h'; try contradiction.
  all: try (exfalso; match goal with
    | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H end).
  1:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof (declared_constructor_inductive' d0) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  1:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof (declared_constructor_inductive' d0) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof d0 as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      specialize (e0 i u params md id eq_refl
        (declared_constructor_inductive' drec)).
      congruence. }
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
  destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
  cbn [normal_form_eqb].
  rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
  exact (hargs _ _ _ _ _ h2 h'2).
Qed.

Lemma normal_whnf_neutral_unique (hneutral : NeutralNormalUnique)
    Γ t A n m mA s' B r :
  deep_neutral Σ Γ t n B r ->
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  deep_normal_whnf Σ Γ t m A mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hn hp he hm. depelim hm; try contradiction.
  all: try (exfalso; cbn in hp; exact hp).
  all: try (pose proof (neutral_not_value_former _ _ _ _ _ hn) as hv;
    discriminate hv).
  all: try (exfalso;
    pose proof (normal_derivation_neutral_whne hn) as hw;
    exact (whne_not_mkApps_cofix _ _ _ _ hw)).
  - exfalso.
    specialize (he ind u params mdecl idecl eq_refl
      (declared_constructor_inductive' d)).
    congruence.
  - exact (hneutral _ _ _ _ _ _ _ _ hn hm2).
  - exfalso. exact (whne_not_up _ _ _ _ (normal_derivation_neutral_whne hn)).
Qed.

Lemma prims_unique_of_term_unique (hterm : DeepNormalUnique) Γ A nA mA s s' :
  forall vs n m, deep_prims Σ Γ A nA s vs n -> deep_prims Σ Γ A mA s' vs m ->
  normal_form_eqb Σ n m = true.
Proof.
  intros vs. induction vs as [|v vs IH]; intros n m h h'; unfold deep_prims in h, h';
    depelim h; depelim h'; cbn [normal_form_eqb]; [reflexivity|].
  rw (hterm _ _ _ _ _ _ _ _ _ h1 h'1) (IH _ _ h2 h'2). reflexivity.
Qed.

Lemma prim_type_not_up p c :
  match prim_type p c with tUp _ _ _ => False | _ => True end.
Proof. destruct p as [tag m]; destruct m; simp prim_type; cbn; exact I. Qed.

Lemma normal_whnf_prim_unique (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ p A n m nA mA s s' :
  (* the primitive's own type is no lift, so the lift rule is not in play *)
  match A with tUp _ _ _ => False | _ => True end ->
  deep_normal_whnf Σ Γ (tPrim p) n A nA s ->
  deep_normal_whnf Σ Γ (tPrim p) m A mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hA h h'. depelim h; depelim h'; try contradiction.
  all: try (exfalso; cbn in hA; exact hA).
  all: try (exfalso; match goal with
    | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H end).
  all: try (exfalso; match goal with h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ => exact (prim_not_at_product _ _ _ _ _ _ _ _ hs h) end).
  all: try (exfalso; match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_whne H) as hw;
    pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv end).
  all: try (exfalso; match goal with h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
    exact (prim_not_at_ind _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h) end).
  all: cbn [normal_form_eqb]; try apply eqb_refl; try apply prim_string_eqb_refl.
  change (normal_universe_eqb Σ (array_universe a) (array_universe a))
    with (normal_form_eqb Σ (nfUniverse (array_universe a)) (nfUniverse (array_universe a))).
  rw (normal_form_eqb_refl _ (nfUniverse (array_universe a)))
     (htype _ _ _ _ _ _ h2 h'2) (hterm _ _ _ _ _ _ _ _ _ h3 h'3)
     (prims_unique_of_term_unique hterm _ _ _ _ _ _ _ _ _ h4 h'4).
  reflexivity.
Qed.

Definition NormalWhnfUnique : Type :=
  forall Γ t A n m nA mA s s',
    deep_normal_whnf Σ Γ t n A nA s ->
    deep_normal_whnf Σ Γ t m A mA s' ->
    normal_form_eqb Σ n m = true.

Definition normal_whnf_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal_whnf Γ t n A nA s =>
      forall m mA s', deep_normal_whnf Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_normal_whnf_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) j
    (h : certified_derivation Σ j) : normal_whnf_unique_property j.
Proof.
  induction h; cbn [normal_whnf_unique_property] in *; try exact tt.
  all: intros candidate candidateA candidateSort hc.
  - eapply normal_whnf_sort_unique;
      [eapply dn_normal_sort; eassumption|exact hc].
  - eapply normal_whnf_product_unique;
      [exact htype|eapply dn_normal_prod; eassumption|exact hc].
  - eapply normal_whnf_function_unique;
      [exact htype|exact hterm|eapply dn_normal_fun; eassumption|exact hc].
  - eapply normal_whnf_ind_unique;
      [exact (args_unique_of_term_unique hterm)|
       eapply dn_normal_ind; eassumption|exact hc].
  - eapply normal_whnf_ind_unique;
      [exact (args_unique_of_term_unique hterm)|
       eapply dn_normal_indV; eassumption|exact hc].
  - eapply normal_whnf_construct_unique;
      [exact htype|exact (args_unique_of_term_unique hterm)|
       eapply dn_normal_construct; eassumption|exact hc].
  - eapply normal_whnf_construct_unique;
      [exact htype|exact (args_unique_of_term_unique hterm)|
       eapply dn_normal_constructV; eassumption|exact hc].
  - eapply normal_whnf_prim_unique;
      [exact htype|exact hterm|apply prim_type_not_up|eapply dn_normal_prim_int; eassumption|exact hc].
  - eapply normal_whnf_prim_unique;
      [exact htype|exact hterm|apply prim_type_not_up|eapply dn_normal_prim_float; eassumption|exact hc].
  - eapply normal_whnf_prim_unique;
      [exact htype|exact hterm|apply prim_type_not_up|eapply dn_normal_prim_string; eassumption|exact hc].
  - eapply normal_whnf_prim_unique;
      [exact htype|exact hterm|apply prim_type_not_up|eapply dn_normal_prim_array; eassumption|exact hc].
  - eapply normal_whnf_record_unique;
      [exact (args_unique_of_term_unique hterm)|exact d|exact e|
       eapply dn_normal_record; eassumption|exact hc].
  - eapply normal_whnf_cofix_unique;
      [exact (args_unique_of_term_unique hterm)|
       exact (mfix_unique_of_type_term_unique htype hterm)|
       exact (spine_unique_of_type_term_unique htype hterm)|
       eapply dn_normal_cofix; eassumption|exact hc].
  - eapply normal_whnf_neutral_unique;
      [exact hneutral|exact h2|exact y|exact e|exact hc].
  - (* a stuck lift read as a term of its sort *)
    depelim hc; try contradiction.
    all: try (exfalso; match goal with H : match tUp _ _ _ with _ => _ end |- _ => exact H end).
    all: try (exfalso; match goal with H : certified_derivation _ (nj_neutral _ (tUp _ _ _) _ _ _) |- _ =>
      exact (whne_not_up _ _ _ _ (normal_derivation_neutral_whne H)) end).
    (* both read the stuck lift as a type of its sort *)
    destruct (inversion_tUp t) as [_ [ws' _]].
    assert (hd : forall nB, certified_derivation Σ (nj_type_whnf Γ A nB s) ->
      deep_type Σ Γ (tUp s s' A) (nf_up s s' nB) S).
    { intros nB hB. eapply dn_type_red; [eapply dn_red_type;
        [exact t|apply dn_red_refl|eassumption|apply conv_Refl; exact t]|].
      eapply dn_type_up; eassumption. }
    match goal with H : certified_derivation _ (nj_type_whnf _ A ?n1 s),
      H' : certified_derivation _ (nj_type_whnf _ A ?n2 s) |- normal_form_eqb _ (nf_up _ _ ?n1) (nf_up _ _ ?n2) = _ =>
      exact (htype _ _ _ _ _ _ (hd _ H) (hd _ H')) end.
  - (* a term at a stuck lift is read at the body's type *)
    depelim hc; try contradiction.
    all: try (exfalso; match goal with H : match tUp _ _ _ with _ => _ end |- _ => exact H end).
    all: try (exfalso; match goal with H : tUp _ _ _ = prim_type ?p ?c |- _ =>
      pose proof (prim_type_not_up p c) as hp; rw -H in hp; exact hp end).
    match goal with H : certified_derivation _ (nj_normal_whnf _ _ candidate _ _ _) |- _ =>
      exact (IHh2 _ _ _ H) end.
Qed.

Lemma normal_whnf_unique_of_type_term_neutral
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) : NormalWhnfUnique.
Proof.
  intros Γ t A n m nA mA s s' h hm.
  exact (normal_derivation_normal_whnf_unique htype hterm hneutral
    _ h m mA s' hm).
Qed.

Definition normal_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal Γ t n A nA s =>
      forall m mA s', deep_normal Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_normal_unique
    (htype : TypeNormalUnique) (hwhnf : NormalWhnfUnique) j
    (h : certified_derivation Σ j) : normal_unique_property j.
Proof.
  induction h; cbn [normal_unique_property] in *; try exact tt.
  all: intros candidate candidateA candidateSort hc; depelim hc.
  1:{ assert (A' = A'0) as ea
        by (eapply red_type_representative_unique; eassumption).
      subst A'0.
      assert (t' = t'0) as et
        by (eapply red_term_representative_unique; eassumption).
      subst t'0.
      exact (hwhnf _ _ _ _ _ _ _ _ _ h3 hc3). }
  1:{ exfalso.
      pose proof (normal_derivation_type_sorting Σ _ h1) as ts.
      pose proof (normal_derivation_type_sorting Σ _ hc) as tp.
      pose proof (sort_is_prop_unique ts tp) as ep.
      cbn in ep. congruence. }
  1:{ exfalso.
      pose proof (normal_derivation_type_sorting Σ _ h) as tp.
      pose proof (normal_derivation_type_sorting Σ _ hc1) as ts.
      pose proof (sort_is_prop_unique tp ts) as ep.
      cbn in ep. congruence. }
  cbn [normal_form_eqb].
  exact (htype _ _ _ _ _ _ h hc).
Qed.

Lemma normal_unique_of_type_whnf_unique
    (htype : TypeNormalUnique) (hwhnf : NormalWhnfUnique) :
    DeepNormalUnique.
Proof.
  intros Γ t A n m nA mA s s' h hm.
  exact (normal_derivation_normal_unique htype hwhnf _ h m mA s' hm).
Qed.

(** Weak-head no-step and normalization uniqueness are proved together by
    induction on [certified_derivation]. For irrelevant cases, uniqueness of
    the branch type forms makes the stuck and contracting guards exclusive.
    [ic_left_unique], [ic_right_unique], and [normal_form_eqb_compat] align the
    two comparisons. *)

(** Inferred types can differ by reduction even when their normal forms
    agree.  The neutral and spine cases therefore retain a common weak-head
    reduct as part of the induction hypothesis. *)
Definition whred_joinable Γ (A B : term) : Type :=
  ∑ C, whred Σ Γ A C × whred Σ Γ B C.

Lemma whred_trans {Γ t u v} :
  whred Σ Γ t u -> whred Σ Γ u v -> whred Σ Γ t v.
Proof.
  unfold whred. intros h1 h2. remember (nj_red Γ t u) as j eqn:ej.
  revert t u ej h2.
  induction h1; intros tt uu ej h2; noconf ej.
  - exact h2.
  - eapply dn_red_step; [exact h1_1|exact (IHh1_2 _ _ eq_refl h2)].
Qed.


Lemma whred_joinable_refl {Γ A} : whred_joinable Γ A A.
Proof. exists A. split; apply dn_red_refl. Qed.

Lemma whred_joinable_sym {Γ A B} :
  whred_joinable Γ A B -> whred_joinable Γ B A.
Proof. intros [C [h1 h2]]. exists C. split; assumption. Qed.



Lemma whred_joinable_tSort {Γ s s'} :
  whred_joinable Γ (tSort s) (tSort s') -> s = s'.
Proof.
  intros [C [h1 h2]].
  pose proof (red_from_sort h1) as e1.
  pose proof (red_from_sort h2) as e2.
  congruence.
Qed.

(** * Neutral types up to one lowering

    A neutral read at a stuck lift of an inductive [tUp s s' (tInd ..)] is also
    read at the inductive itself ([dn_neutral_lower], TO_REVIEW note 44), so
    two readings of one neutral have types that weak head reduce to terms
    equal up to that one lift. *)
Definition strip_ind_up (t : term) : term :=
  match t with
  | tUp _ _ (tInd i u args) => tInd i u args
  | _ => t
  end.

(** The relation is DIRECTIONAL: the left type is the one the derivation the
    induction runs on reads, the right one comes from the other derivation.
    It says that every weak head reduct of the right type still meets the left
    type up to the one lift.  Quantifying over the reducts of the right type
    is what lets the induction follow the reductions of the other derivation
    without knowing them deterministic: that a weak head step is unique is
    itself a component of the induction (TO_REVIEW note 94). *)
Definition neutral_types_related Γ (A B : term) : Type :=
  forall B', whred Σ Γ B B' ->
  ∑ C D, whred Σ Γ A C × whred Σ Γ B' D × strip_ind_up C = strip_ind_up D.

Lemma neutral_types_related_refl {Γ A} : neutral_types_related Γ A A.
Proof.
  intros B' r. exists B', B'. repeat split; [exact r|apply dn_red_refl].
Qed.

Lemma red_from_up_ind {Γ s s' i u args X} :
  whred Σ Γ (tUp s s' (tInd i u args)) X ->
  (X = tUp s s' (tInd i u args)) + (X = tInd i u args).
Proof.
  intro h. depelim h; [left; reflexivity|right].
  depelim h1;
    try solve [exfalso; pose proof (step_not_value_former _ _ _ h1) as hv;
      discriminate hv].
  all: try solve [exfalso; apply (f_equal head) in H; rw head_mkApps in H;
    discriminate H].
  exact (red_from_value_former _ (tInd i u args) _ eq_refl h2).
Qed.

Lemma strip_ind_up_cases t :
  (∑ a b i u args, t = tUp a b (tInd i u args)) + (strip_ind_up t = t).
Proof.
  destruct t; try (right; reflexivity).
  destruct t; try (right; reflexivity).
  left. do 5 eexists. reflexivity.
Qed.

Lemma strip_ind_up_red {Γ C D X} :
  strip_ind_up C = strip_ind_up D -> whred Σ Γ D X ->
  ∑ C', whred Σ Γ C C' × strip_ind_up C' = strip_ind_up X.
Proof.
  intros e r.
  destruct (strip_ind_up_cases D) as [(a & b & i & u & args & ->)|eD].
  - exists C. split; [apply dn_red_refl|].
    destruct (red_from_up_ind r) as [->| ->]; exact e.
  - rw eD in e.
    destruct (strip_ind_up_cases C) as [(a & b & i & u & args & ->)|eC].
    + cbn in e. subst D.
      rw (red_from_value_former _ (tInd i u args) _ eq_refl r).
      exists (tUp a b (tInd i u args)). split; [apply dn_red_refl|reflexivity].
    + rw eC in e. subst D. exists X. split; [exact r|reflexivity].
Qed.

Lemma neutral_types_related_red_r {Γ A B B'} :
  whred Σ Γ B B' -> neutral_types_related Γ A B -> neutral_types_related Γ A B'.
Proof.
  intros r h B'' r'. exact (h B'' (whred_trans r r')).
Qed.

(** A reduction of the LEFT type is followed through its prefix property: the
    reduction is one of the derivation the induction runs on, so it is
    comparable with every other reduction from the same type. *)
Lemma neutral_types_related_red_l {Γ A A' B} :
  (forall v, whred Σ Γ A v -> whred Σ Γ v A' + whred Σ Γ A' v) ->
  neutral_types_related Γ A B -> neutral_types_related Γ A' B.
Proof.
  intros pre h B' r.
  destruct (h B' r) as (C & D & h1 & h2 & e).
  destruct (pre C h1) as [hCA|hAC].
  - symmetry in e.
    destruct (strip_ind_up_red e hCA) as (D' & hD & e').
    exists A', D'. repeat split; [apply dn_red_refl|exact (whred_trans h2 hD)|].
    symmetry. exact e'.
  - exists C, D. repeat split; assumption.
Qed.

Lemma neutral_types_related_lower_l {Γ s s' i u args B} :
  neutral_types_related Γ (tUp s s' (tInd i u args)) B ->
  neutral_types_related Γ (tInd i u args) B.
Proof.
  intros h B' r. destruct (h B' r) as (C & D & h1 & h2 & e).
  exists (tInd i u args), D.
  repeat split; [apply dn_red_refl|exact h2|].
  rw -e. destruct (red_from_up_ind h1) as [->| ->]; reflexivity.
Qed.

Lemma neutral_types_related_lower_r {Γ s s' i u args A} :
  neutral_types_related Γ A (tUp s s' (tInd i u args)) ->
  neutral_types_related Γ A (tInd i u args).
Proof.
  intros h B' r.
  rw (red_from_value_former _ (tInd i u args) _ eq_refl r).
  destruct (h _ (dn_red_refl Σ _ _)) as (C & D & h1 & h2 & e).
  exists C, (tInd i u args).
  repeat split; [exact h1|apply dn_red_refl|].
  rw e. destruct (red_from_up_ind h2) as [->| ->]; reflexivity.
Qed.

(** Two value formers other than an inductive under no lift are related only
    when equal; a weak head normal type of a neutral is read this way. *)
Lemma neutral_types_related_value_former {Γ A B} :
  neutral_types_related Γ A B ->
  value_former A = true -> value_former B = true -> A = B.
Proof.
  intros h hA hB.
  destruct (h _ (dn_red_refl Σ _ _)) as (C & D & h1 & h2 & e).
  rw (red_from_value_former _ _ _ hA h1) (red_from_value_former _ _ _ hB h2) in e.
  destruct A; try discriminate hA; destruct B; try discriminate hB; exact e.
Qed.

Definition determinism_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u =>
      (whnf Σ Γ t -> False) × (forall v, whred1 Σ Γ t v -> u = v)
  | nj_whne Γ t | nj_whnf Γ t =>
      forall u, whred1 Σ Γ t u -> False
  | nj_red Γ t u =>
      (forall v, (forall w, whred1 Σ Γ u w -> False) ->
        whred Σ Γ t v -> whnf Σ Γ v -> u = v)
      × ((forall w, whred1 Σ Γ u w -> False) ->
         forall v w, whred Σ Γ t v -> whred Σ Γ t w ->
           whred Σ Γ v w + whred Σ Γ w v)
  | nj_red_type Γ A A' _ =>
      (forall A'' s', deep_red_type Σ Γ A A'' s' -> A' = A'')
      × (forall v w, whred Σ Γ A v -> whred Σ Γ A w ->
           whred Σ Γ v w + whred Σ Γ w v)
  | nj_red_term Γ t t' A _ =>
      forall t'' s', deep_red_term Σ Γ t t'' A s' -> t' = t''
  | nj_type Γ A n s =>
      (forall m s', deep_type Σ Γ A m s' -> normal_form_eqb Σ n m = true
        × normal_sort_eqb Σ s s' = true)
      × (forall v w, whred Σ Γ A v -> whred Σ Γ A w ->
           whred Σ Γ v w + whred Σ Γ w v)
  | nj_type_whnf Γ A n s =>
      forall m s', deep_type_whnf Σ Γ A m s' ->
        normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true
  | nj_normal Γ t n A nA s =>
      (forall m mA s', deep_normal Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
        × normal_sort_eqb Σ s s' = true)
      × (forall mA s', deep_type Σ Γ A mA s' ->
          normal_form_eqb Σ nA mA = true × normal_sort_eqb Σ s s' = true)
  | nj_normal_whnf Γ t n A nA s =>
      (forall m mA s', deep_normal_whnf Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
        × normal_sort_eqb Σ s s' = true)
      × (forall mA s', deep_type_whnf Σ Γ A mA s' ->
          normal_form_eqb Σ nA mA = true × normal_sort_eqb Σ s s' = true)
  | nj_neutral Γ t n A _ =>
      forall m B s', deep_neutral Σ Γ t m B s' ->
        normal_form_eqb Σ n m = true × neutral_types_related Γ A B
  | nj_spine Γ h T args n U =>
      forall m V, deep_spine Σ Γ h T args m V ->
        normal_form_eqb Σ n m = true × U = V
  | nj_args Γ args Δ n =>
      forall m, deep_args Σ Γ args Δ m -> normal_form_eqb Σ n m = true
  | nj_prims Γ A nA s values n =>
      forall m mA s', deep_prims Σ Γ A mA s' values m -> normal_form_eqb Σ n m = true
  | nj_context Γ Δ n =>
      forall m, deep_context Σ Γ Δ m -> normal_form_eqb Σ n m = true
  | nj_branches Γ ci md id p k ctors brs n =>
      forall m, deep_branches Σ Γ ci md id p k ctors brs m ->
        normal_form_eqb Σ n m = true
  | nj_mfix Γ Ξ defs n =>
      forall m, deep_mfix Σ Γ Ξ defs m -> normal_form_eqb Σ n m = true
  end.

End NormalizationUniqueness.

Ltac prim_type_absurd H :=
  first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
        | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac];
  cbn zeta in H; discriminate H.

(** Simultaneous weak-head determinism and normal-form uniqueness. *)
Ltac relevance_clash_det :=
  exfalso;
  match goal with
  | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
    D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      exact (relevance_absurd Hd (ic_declared D) Hr (ic_relevance D))
  end.

Section Det.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** The eliminator side condition against a declaration, outside the section
    that identifies them. *)
Ltac quot_eliminator_absurd_det :=
  exfalso;
  match goal with
  | E : quot_eliminator_headb _ _ = false,
    D : declared_constant _ _ ?decl, K : cst_quot ?decl = Some QuotLift |- _ =>
      rw (quot_eliminator_headb_lift wfΣ D K) in E; discriminate E
  | E : quot_eliminator_headb _ _ = false,
    D : declared_constant _ _ ?decl, K : cst_quot ?decl = Some QuotInd |- _ =>
      rw (quot_eliminator_headb_ind wfΣ D K) in E; discriminate E
  end.

Lemma whnf_up_whnf_body Γ s s' A : whnf Σ Γ (tUp s s' A) -> whnf Σ Γ A.
Proof.
  try unfold whnf. intros h. inversion h; subst.
  all: try (exfalso; eapply whne_not_up; eassumption).
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: first [eapply dn_whnf_ne; eassumption | eapply dn_whnf_ind | eapply dn_whnf_sort].
Qed.

Lemma whnf_up_sorts Γ s s' A : whnf Σ Γ (tUp s s' A) -> normal_sort_eqb Σ s s' = false.
Proof.
  try unfold whnf. intros h. inversion h; try assumption.
  all: try (exfalso; eapply whne_not_up; eassumption).
  all: match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end.
Qed.

Lemma whnf_up_body Γ s s' A : whnf Σ Γ (tUp s s' A) ->
  match A with tUp _ _ _ | tProd _ _ _ _ _ => False | _ => True end.
Proof.
  try unfold whnf. intros h. inversion h; subst; try exact I.
  all: try (exfalso; eapply whne_not_up; eassumption).
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: match goal with H : certified_derivation _ (nj_whne _ ?B) |- _ =>
    destruct B; try exact I;
    [exact (whne_not_up _ _ _ _ H)
    |pose proof (whne_not_value_former _ _ H) as hv; discriminate hv] end.
Qed.

(** A lift steps by one of its three contractions or inside its body. *)
Lemma whred1_up_inv Γ s s' A u : whred1 Σ Γ (tUp s s' A) u ->
  (normal_sort_eqb Σ s s' = true) +
  (match A with tUp _ _ _ | tProd _ _ _ _ _ => True | _ => False end) +
  {A' & whred1 Σ Γ A A'}.
Proof.
  try unfold whred1. intros h. inversion h; subst.
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: first [left; left; assumption | left; right; exact I
             | right; eexists; eassumption].
Qed.

(** An arity lift steps inside its function only. *)
(** The tactics of the step uniqueness argument, restated here: uniqueness of
    a weak head step is now a component of the determinism induction below
    (TO_REVIEW note 94), and the tactics of the section above are local to
    it. *)
Ltac quot_decls_unique_det :=
  repeat match goal with
  | d : declared_constant _ ?c ?decl, d' : declared_constant _ ?c ?decl' |- _ =>
      tryif constr_eq decl decl' then fail
      else (pose proof (declared_constant_unique wfΣ d d'); subst decl')
  end.

Ltac annot_eta_det :=
  repeat match goal with
  | Hn : aa_name ?x = aa_name ?y, Hs : aa_sdom ?x = aa_sdom ?y,
    Hc : aa_scod ?x = aa_scod ?y, Hd : aa_dom ?x = aa_dom ?y,
    Hco : aa_cod ?x = aa_cod ?y, Ha : aa_arg ?x = aa_arg ?y |- _ =>
      tryif constr_eq x y then fail
      else (assert (y = x) by (destruct x, y; cbn in *; congruence); subst y)
  end.

Ltac quot_mk_spine_inj_det :=
  match goal with
  | E : ?t = mkApps (tConst _ _) _, E' : ?t = mkApps (tConst _ _) _ |- _ =>
      tryif constr_eq E E' then fail
      else (rw E in E'; apply mkApps_notApp_inj in E' as [he hl];
            [| reflexivity | reflexivity]; noconf he; noconf hl)
  end.

Ltac spine_of_det t :=
  lazymatch t with
  | mkApps (tConst ?c ?u) ?l => constr:((c, u, l))
  | mkApp ?a ?f =>
      let r := spine_of_det f in
      lazymatch r with (?c, ?u, ?l) => constr:((c, u, l ++ [a])) end
  | tApp ?na ?sA ?sB ?A ?B ?f ?a =>
      let r := spine_of_det f in
      lazymatch r with
      | (?c, ?u, ?l) => constr:((c, u, l ++ [mk_app_annot na sA sB A B a]))
      end
  | tConst ?c ?u => constr:((c, u, @nil app_annot))
  end.

Ltac quot_spine_in_det H :=
  lazymatch type of H with
  | certified_derivation ?S (nj_step ?G ?t ?v) =>
      let r := spine_of_det t in
      lazymatch r with
      | (?c, ?u, ?l) =>
          let l' := eval cbv [app] in l in
          change (certified_derivation S (nj_step G (mkApps (tConst c u) l') v)) in H
      end
  end.

Ltac quot_stuck_absurd_det :=
  exfalso;
  repeat match goal with
  | H : certified_derivation _ (nj_step _ ?t _), E : ?t = mkApps (tConst _ _) _ |- _ =>
      rw E in H
  end;
  match goal with
  | H : certified_derivation _ (nj_step _ _ _),
    d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some _ |- _ =>
      quot_spine_in_det H;
      lazymatch type of H with
      | certified_derivation _ (nj_step _ (mkApps (tConst c ?u) ?l) _) =>
          destruct (normal_derivation_step_quot _ H c u l decl eq_refl d
                      (fun d' hd' => declared_constant_unique wfΣ d hd')
                      (quot_constant_body wfΣ d e))
            as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]];
          subst m; cbn in hnth; first [discriminate hnth | congruence]
      end
  end.

Lemma whred1_upA_inv Γ T s' f u : whred1 Σ Γ (tUpA T s' f) u ->
  {f' & whred1 Σ Γ f f' × u = tUpA T s' f'}.
Proof.
  try unfold whred1. intros h. inversion h; subst.
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  eexists; split; [eassumption|reflexivity].
Qed.

Lemma type_whnf_up_inv {Γ s s' A m S} :
  deep_type_whnf Σ Γ (tUp s s' A) m S ->
  {nA' & ((m = nf_up s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_type_whnf Σ Γ A nA' s}.
Proof.
  try unfold deep_type_whnf. intros h. depelim h.
  all: try (exfalso; eapply whne_not_up; eassumption).
  eexists; split; [split; [reflexivity|assumption]|assumption].
Qed.

Lemma normal_whnf_up_inv {Γ s s' A m S mA U} :
  deep_normal_whnf Σ Γ (tUp s s' A) m (tSort S) mA U ->
  {nA' & ((m = nf_up s s' nA') × (mA = nfSort S))
    × (deep_type_whnf Σ Γ (tSort S) (nfSort S) U × deep_type_whnf Σ Γ A nA' s)}.
Proof.
  try unfold deep_normal_whnf. intros h. depelim h.
  all: try (exfalso; match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    exact (whne_not_up _ _ _ _ (normal_derivation_neutral_whne wfΣ H)) end).
  eexists; split; [split; reflexivity|split; assumption].
Qed.

Lemma normal_whnf_at_up_inv {Γ t n s s' A mA S} :
  deep_normal_whnf Σ Γ t n (tUp s s' A) mA S ->
  {nA' & ((mA = nf_up s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_normal_whnf Σ Γ t n A nA' s}.
Proof.
  try unfold deep_normal_whnf. intros h. depelim h.
  all: try (cbn in *; contradiction).
  all: try (exfalso; match goal with H : _ = prim_type _ _ |- _ => prim_type_absurd H end).
  eexists; split; [split; [reflexivity|assumption]|assumption].
Qed.

(** The sort under a chain of lifts, if any. *)
Fixpoint up_core_sort (W : term) : option sort :=
  match W with
  | tUp _ _ A => up_core_sort A
  | tSort r => Some r
  | _ => None
  end.

(** A term reducing to a chain of lifts over a sort is not a lift of an
    inductive. *)
Lemma strip_ind_up_core_sort {Γ C W r} :
  whred Σ Γ C W -> up_core_sort W = Some r -> strip_ind_up C = C.
Proof.
  intros h e. destruct (strip_ind_up_cases C) as [(a & b & i & u & args & ->)|eC];
    [|exact eC].
  destruct (red_from_up_ind h) as [->| ->]; cbn in e; discriminate e.
Qed.

(** A weak head normal type whose normal form is a sort up to lifts is a
    chain of lifts over that sort, and takes no step (TO_REVIEW 1.12,
    note 17). *)
Lemma type_whnf_sort_el_core {Γ W n S u s} :
  deep_type_whnf Σ Γ W n S -> normal_type_el_eqb Σ u (nfSort s) S n = true ->
  ∑ r, (up_core_sort W = Some r) × normal_sort_eqb Σ s r = true.
Proof.
  induction n in Γ, W, S |- *; try unfold deep_type_whnf; intros h hel.
  all: depelim h; try (cbn in hel; discriminate hel);
    try match goal with H : _ = _ |- _ => discriminate H end;
    try match goal with H : nfSort _ = nfSort _ |- _ => injection H; intros; subst end;
    try match goal with
      | H : _ = nf_up _ _ ?nA |- _ =>
          destruct nA; cbn [nf_up] in H; try discriminate H; injection H; intros; subst
      | H : nf_up _ _ ?nA = _ |- _ =>
          destruct nA; cbn [nf_up] in H; try discriminate H; injection H; intros; subst
      end.
  all: try (match goal with
    | H : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as hf;
      cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
  all: try (cbn in hel; rw andb_false_r in hel; discriminate hel).
  1:{ cbn in hel. apply andb_true_iff in hel. destruct hel as [_ hel].
    eexists; split; [reflexivity|exact hel]. }
  all: rw normal_type_el_eqb_up_r in hel; cbn [up_core_sort].
  all: eapply IHn; eassumption.
Qed.

Lemma type_whnf_sort_el_no_step {Γ W n S u0 s u} :
  whnf Σ Γ W -> deep_type_whnf Σ Γ W n S ->
  normal_type_el_eqb Σ u0 (nfSort s) S n = true -> whred1 Σ Γ W u -> False.
Proof.
  induction n in Γ, W, S, u |- *; try unfold deep_type_whnf; intros hw h hel hs.
  all: depelim h; try (cbn in hel; discriminate hel);
    try match goal with H : _ = _ |- _ => discriminate H end;
    try match goal with H : nfSort _ = nfSort _ |- _ => injection H; intros; subst end;
    try match goal with
      | H : _ = nf_up _ _ ?nA |- _ =>
          destruct nA; cbn [nf_up] in H; try discriminate H; injection H; intros; subst
      | H : nf_up _ _ ?nA = _ |- _ =>
          destruct nA; cbn [nf_up] in H; try discriminate H; injection H; intros; subst
      end.
  all: try (match goal with
    | H : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as hf;
      cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
  all: try (cbn in hel; rw andb_false_r in hel; discriminate hel).
  1:{ pose proof (step_not_value_former _ _ _ hs) as hv. discriminate hv. }
  all: rw normal_type_el_eqb_up_r in hel.
  all: destruct (whred1_up_inv _ _ _ _ _ hs) as [[e'|hb]|[A' hA]].
  all: try (pose proof (whnf_up_sorts _ _ _ _ hw) as e''; congruence).
  all: try (pose proof (whnf_up_body _ _ _ _ hw) as hb';
      match type of hb with match ?x with _ => _ end => destruct x end;
        cbn in hb, hb'; contradiction).
  all: eapply IHn; [exact (whnf_up_whnf_body _ _ _ _ hw)|eassumption|exact hel|exact hA].
Qed.

Theorem normal_derivation_determinism j
    (h : certified_derivation Σ j) : @determinism_property cf gc Σ j.
Proof.
  induction h; cbn [determinism_property] in *; try exact tt.
  (* The step, reduction and type judgements carry a second component: a step
     of the derivation at hand is the only one of its source, and the
     reductions of the source of a reduction of the derivation at hand are
     pairwise comparable.  They are set aside here and proved at the end, so
     that the rest of the proof reads the first components under their usual
     names. *)
  all: repeat match goal with
    | IH : (_ -> False) × (forall v, _ -> _ = v) |- _ =>
        let u := fresh IH "u" in destruct IH as [IH u]
    | IH : (forall v, (forall w, _ -> False) -> _ -> _ -> _ = v) × _ |- _ =>
        let u := fresh IH "p" in destruct IH as [IH u]
    | IH : (forall A'' s', _ -> _ = A'') × _ |- _ =>
        let u := fresh IH "p" in destruct IH as [IH u]
    | IH : (forall m s', _ -> _ × _) × (forall v w, _ -> _ -> _ + _) |- _ =>
        let u := fresh IH "p" in destruct IH as [IH u]
    end.
  all: try match goal with
    | |- (_ -> False) × (forall v, _ -> _ = v) => split; [|shelve]
    | |- (forall v, (forall w, _ -> False) -> _ -> _ -> _ = v) × _ =>
        split; [|shelve]
    | |- (forall A'' s', _ -> _ = A'') × _ => split; [|shelve]
    | |- (forall m s', _ -> _ × _) × (forall v w, _ -> _ -> _ + _) =>
        split; [|shelve]
    end.
  all: try solve [intro hw; eapply beta_not_whnf; exact hw].
  (* primitive values *)
  all: try solve [intros u hu; pose proof (step_not_value_former _ _ _ hu) as hv; discriminate hv].
  all: try solve [intros m mA s' hm; unfold deep_prims in hm; depelim hm; reflexivity].
  all: try solve [intros m mA s' hm; unfold deep_prims in hm; depelim hm; cbn [normal_form_eqb];
    destruct (fst IHh1 _ _ _ hm1) as [e1 _]; rw e1 (IHh2 _ _ _ hm2); reflexivity].
  all: try solve [intro hw; eapply zeta_not_whnf; exact hw].
  all: try solve [intro hw; eapply delta_not_whnf; eassumption].
  all: try solve [intro hw; eapply (fix_contraction_not_whnf wfΣ hNorm hInj);
    eassumption].
  all: try solve [intro hw; eapply (fix_argument_not_whnf wfΣ hNorm hInj);
    eassumption].
  all: try solve [intro hw; eapply (quot_lift_contraction_not_whnf wfΣ hNorm hInj);
    [| | | | | | |exact hw]; [| | | |eassumption| |]; eassumption].
  all: try solve [intro hw; eapply (quot_ind_contraction_not_whnf wfΣ hNorm hInj);
    [| | | | | | | |exact hw]; [| | | |eassumption| | |]; eassumption].
  all: try solve [intro hw; eapply (quot_lift_argument_not_whnf wfΣ hNorm hInj);
    [eassumption|eassumption|eassumption|eassumption|exact IHh|exact hw]].
  all: try solve [intro hw; eapply (quot_ind_argument_not_whnf wfΣ hNorm hInj);
    [eassumption|eassumption|eassumption|eassumption|exact IHh|exact hw]].
  all: try solve [intro hw; eapply relevant_iota_not_whnf; eassumption].
  all: try solve [intro hw; eapply (irrelevant_iota_not_whnf_local wfΣ);
    eassumption].
  all: try solve [intro hw;
    eapply (irrelevant_iota_not_whnf_local wfΣ d nl nr);
    [intros m s' hm; exact (fst (IHh1 m s' hm))|
     intros m s' hm; exact (fst (IHh2 m s' hm))|
     exact e|exact hw]].
  all: try solve [intro hw; eapply relevant_cofix_case_not_whnf; eassumption].
  all: try solve [intro hw; eapply cofix_projection_not_whnf; exact hw].
  all: try solve [intro hw; eapply constructor_projection_not_whnf; exact hw].
  all: try solve [intro hw; eapply (application_not_whnf_of_function wfΣ);
    [exact IHh|exact hw]].
  all: try solve [intro hw; eapply relevant_case_not_whnf_of_scrutinee;
    eassumption].
  all: try solve [intro hw; eapply projection_not_whnf_of_scrutinee;
    eassumption].
  all: try solve [intro hw; depelim hw; try head_absurd; depelim hw;
    try head_absurd; congruence].
  all: try solve [intros u hu;
    pose proof (step_not_value_former _ _ _ hu) as hv;
    discriminate hv].
  all: try solve [intros u hu; exact (step_not_mkApps_cofix _ _ _ _ _ hu)].
  all: try solve [intros u hu; depelim hu; congruence].
  all: try solve [intros v hns hr hv; depelim hr;
    [reflexivity|exfalso; eauto]].
  all: try solve [intros v0 hns hr hv; depelim hr;
    [exfalso; exact (IHh1 hv)|];
    pose proof (IHh1u _ hr1) as ->;
    exact (IHh2 _ hns hr2 hv)].
  all: try solve [intros w hu; depelim hu;
    try head_absurd; congruence].
  all: try solve [intros w hu; depelim hu;
    pose proof d as dg; pose proof d0 as dg0;
    unshelve eapply declared_constant_to_gen in dg, dg0; tea;
    rw (declared_constant_inj _ _ dg dg0) in e; congruence].
  all: try solve [intros w hu;
    eapply (irrelevant_case_stuck_no_step_local wfΣ);
    eassumption].
  all: try solve [intros w hu;
    eapply (irrelevant_case_stuck_no_step_local wfΣ d nl nr);
    [intros m s' hm; exact (fst (IHh1 m s' hm))|
     intros m s' hm; exact (fst (IHh2 m s' hm))|
     exact e|exact hu]].
  all: try solve [intros w hu; depelim hu; try head_absurd;
    try congruence;
    try (pose proof (whne_not_value_former _ _ h) as hv; discriminate hv);
    try (exfalso; eapply IHh; eassumption);
    try (exfalso; unfold isFixApp in e;
      rw head_mkApps in e; discriminate e)].
  1:{ intros w hu; depelim hu; try head_absurd; try congruence.
      pose proof d as dg. pose proof d0 as dg0.
      unshelve eapply declared_constant_to_gen in dg, dg0; tea.
      rw (declared_constant_inj _ _ dg dg0) in e. congruence. }
  1:{ intros w hu; depelim hu; try head_absurd; try congruence;
      try (exfalso; eapply IHh; eassumption).
      all: try (pose proof (whne_not_value_former _ _ h) as hv;
        discriminate hv).
      all: try quot_eliminator_absurd_det.
      all: try solve [exfalso; eapply certified_whne_not_upA; eassumption].
      all: apply (f_equal head) in H;
        rw (head_tapp (mk_app_annot na sA sB A B a) f) head_mkApps in H;
        unfold isFixApp in e; rw H in e; discriminate e. }
  1:{ intros w hu; depelim hu; try relevance_clash_det;
      try head_absurd; try congruence;
      try (exfalso; eapply IHh; eassumption).
      all: try (pose proof (whne_not_value_former _ _ h) as hv;
        discriminate hv).
      all: try (exfalso; eapply whne_not_mkApps_cofix; eassumption).
      all: try (exfalso; eapply IHh; eassumption).
      exact (relevance_absurd wfΣ d (ic_declared d0) e
        (ic_relevance d0)). }
  1:{ intros w hu; depelim hu; try head_absurd;
      try congruence; try relevance_clash_det.
      all: try (match goal with
        | D : irrelevant_case_data _ _ _ _ _ ?brs,
          E : ?brs = [] |- _ =>
            pose proof (ic_one_branch D) as eb; congruence
        end).
      all: exact (relevance_absurd wfΣ d0 d e2 e). }
  1:{ intros w hu; depelim hu; try head_absurd;
      try congruence;
      try (exfalso; eapply IHh; eassumption).
      all: try (pose proof (whne_not_value_former _ _ h) as hv;
        discriminate hv).
      all: try (exfalso; eapply whne_not_mkApps_cofix; eassumption).
      all: try (exfalso; eapply IHh; eassumption). }
  1:{ intros w hu; depelim hu; try head_absurd; try congruence.
      all: match goal with
        | H : tFix ?mf0 ?ix0 = mkApps (tFix ?mf ?ix) ?xs |- _ =>
          change (mkApps (tFix mf0 ix0) [] =
            mkApps (tFix mf ix) xs) in H
        end;
        apply mkApps_notApp_inj in H as [he ha];
        [|reflexivity|reflexivity]; noconf he;
        cbn in ha; try subst args; try congruence;
        destruct pre; cbn in ha; discriminate ha. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_fix _ hu _ _ _ _ _ eq_refl e)
        as [hlt _].
      rw nth_error_None in e0. len in e0. lia. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [_ hcase]]].
      rw nth_error_map hnth in e0. cbn in e0. noconf e0.
      destruct hcase as [hc|[a' hstep]]; [|exact (IHh _ hstep)].
      unfold is_constructor in hc. rw nth_error_map hnth in hc.
      cbn in hc.
      pose proof (whne_not_value_former _ _ h) as hv.
      pose proof (isConstruct_app_value_former _ hc) as hvt.
      congruence. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [[Targ' [hT' hrel]] _]]].
      rw e0 in hnth. noconf hnth.
      exact (term_relevance_unique wfΣ hNorm hInj hT' t hrel i). }
  (* the four quotient neutrals, as in [normal_derivation_whne_no_step] *)
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique wfΣ d hd')
                  (quot_constant_body wfΣ d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [noconf hnth|congruence].
      destruct hcase as [[mk [u' [decl' [m1 [m2 [m3 [[[dmk hmk] hspine] hprin]]]]]]]|[a' hstep]];
        [|exact (IHh _ hstep)].
      rw hspine (quot_mk_spineb_true wfΣ dmk hmk) in e0. discriminate e0. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique wfΣ d hd')
                  (quot_constant_body wfΣ d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth [Tq' [hT' hrel]]] hcase]]]]; subst m;
        cbn in hnth; [noconf hnth|congruence].
      exact (term_relevance_unique wfΣ hNorm hInj hT' t hrel i). }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique wfΣ d hd')
                  (quot_constant_body wfΣ d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [congruence|noconf hnth].
      destruct hcase as [[mk [u' [decl' [m1 [m2 [m3 [[[dmk hmk] hspine] hprin]]]]]]]|[a' hstep]];
        [|exact (IHh _ hstep)].
      rw hspine (quot_mk_principal_spineb_eq wfΣ dmk hmk) (hprin eq_refl) in e0. discriminate e0. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique wfΣ d hd')
                  (quot_constant_body wfΣ d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth [Tq' [hT' hrel]]] hcase]]]]; subst m;
        cbn in hnth; [congruence|noconf hnth].
      exact (term_relevance_unique wfΣ hNorm hInj hT' t hrel i). }
  1: exact IHh.
  1:{ intros A'' s' hr. depelim hr.
      eapply IHh1; [exact IHh2|eassumption|eassumption]. }
  1:{ intros t'' s' hr. depelim hr.
      eapply IHh1; [exact IHh2|eassumption|eassumption]. }
  1:{ intros m s' hm. depelim hm.
      assert (A' = A'0) as -> by (eapply IHh1; eassumption).
      eapply IHh2; eassumption. }
  1:{ intros m s' hm. depelim hm.
      - split; [apply normal_form_eqb_refl|].
        eapply normal_sort_eqb_trans; [exact e|].
        apply normal_sort_eqb_sym. exact e0.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s' hm. depelim hm.
      - destruct (IHh1 _ _ hm1) as [ea _].
        destruct (IHh2 _ _ hm2) as [eb _].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
          reflexivity.
        + eapply normal_sort_eqb_trans; [exact e|].
          apply normal_sort_eqb_sym. exact e0.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s' hm. depelim hm.
      all: try (exfalso;
        match goal with
        | H : certified_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv;
          discriminate hv
        end).
      all: pose proof d as dg; pose proof d0 as dg0.
      all: unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      all: destruct (declared_inductive_inj dg dg0) as [<- <-].
      all: try congruence.
      split.
      + cbn [normal_form_eqb].
        rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
        exact (IHh _ hm).
      + eapply normal_sort_eqb_trans;
          [eassumption|apply normal_sort_eqb_sym; eassumption]. }
  1:{ intros m s' hm. depelim hm.
      all: try (exfalso;
        match goal with
        | H : certified_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv;
          discriminate hv
        end).
      all: pose proof d as dg; pose proof d0 as dg0.
      all: unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      all: destruct (declared_inductive_inj dg dg0) as [<- <-].
      all: try congruence.
      assert (v0 = v) as -> by congruence.
      split.
      + cbn [normal_form_eqb].
        rw !eqb_refl normal_sort_eqb_refl (normal_form_eqb_refl _ (masked_instance v u)).
        exact (el_args_eqb _ _ _ _ _ (IHh _ hm)).
      + eapply normal_sort_eqb_trans;
          [eassumption|apply normal_sort_eqb_sym; eassumption]. }
  1:{ intros m s'' hm. depelim hm;
      try (pose proof (whne_not_value_former _ _ h1) as hv;
        discriminate hv);
      try (exfalso; exact (whne_not_up _ _ _ _ h1)).
      destruct (IHh2 _ _ _ hm2) as [en ej].
      split; [exact en|].
      (* both inferred types reduce to whnfs that are chains of lifts over a
         sort; neither takes a step, so they are the same term *)
      depelim h3. depelim h3_1.
      depelim hm3. depelim hm3_1.
      (* the relation is read at the weak head normal form of the other type,
         which takes no step *)
      destruct (ej _ hm3_1_1) as (C & D & hC1 & hC2 & eCD).
      assert (hCW0 : whred Σ Γ D A'2).
      { unfold whred in hC2. depelim hC2; [apply dn_red_refl|].
        exfalso. eapply (type_whnf_sort_el_no_step hm3_1_2 hm3_2 e0); eassumption. }
      (* the reductions of the type at hand are comparable *)
      assert (hCW : whred Σ Γ C A'0).
      { destruct (IHh3p _ _ hC1 h3_1_1) as [hCW|hWC]; [exact hCW|].
        unfold whred in hWC. depelim hWC; [apply dn_red_refl|].
        exfalso. eapply (type_whnf_sort_el_no_step h3_1_2 h3_2 e); eassumption. }
      (* both reducts reach chains of lifts over a sort, so neither is a lift
         of an inductive and the two are equal *)
      assert (C = D) as <-.
      { destruct (type_whnf_sort_el_core h3_2 e) as [r0 [er0 _]].
        destruct (type_whnf_sort_el_core hm3_2 e0) as [r1 [er1 _]].
        rw (strip_ind_up_core_sort hCW er0) (strip_ind_up_core_sort hCW0 er1) in eCD.
        exact eCD. }
      assert (eW : A'0 = A'2).
      { unfold whred in hC2, hCW.
        depelim hC2;
          [|exfalso; eapply (type_whnf_sort_el_no_step hm3_1_2 hm3_2 e0); eassumption].
        depelim hCW; [reflexivity|].
        exfalso. eapply (type_whnf_sort_el_no_step hm3_1_2 hm3_2 e0); eassumption. }
      subst A'2.
      destruct (type_whnf_sort_el_core h3_2 e) as [r [er1 er2]].
      destruct (type_whnf_sort_el_core hm3_2 e0) as [r' [er1' er2']].
      rw er1 in er1'. injection er1' as <-.
      eapply normal_sort_eqb_trans; [exact er2|].
      apply normal_sort_eqb_sym. exact er2'. }
  1:{ split.
      - intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
              exact (prim_not_at_product wfΣ hInj _ _ _ _ _ _ _ _ hs h)
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => discriminate H
          | H : tPrim _ = _ |- _ => discriminate H
          end).
        + assert (A' = A'0) as ea by (eapply IHh1; eassumption).
          subst A'0.
          assert (t' = t'0) as et by (eapply IHh2; eassumption).
          subst t'0.
          exact (fst IHh3 _ _ _ hm3).
        + exfalso.
          pose proof (normal_derivation_type_sorting Σ _ h1) as ts.
          pose proof (normal_derivation_type_sorting Σ _ hm) as tp.
          pose proof (sort_is_prop_unique wfΣ hNorm hInj ts tp) as ep.
          cbn in ep. congruence.
      - intros mA s' hm. depelim hm.
        assert (A' = A'0) as ea by (eapply IHh1; eassumption).
        subst A'0. exact (snd IHh3 _ _ hm2). }
  1:{ split.
      - intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
              exact (prim_not_at_product wfΣ hInj _ _ _ _ _ _ _ _ hs h)
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => discriminate H
          | H : tPrim _ = _ |- _ => discriminate H
          end).
        + exfalso.
          pose proof (normal_derivation_type_sorting Σ _ h) as tp.
          pose proof (normal_derivation_type_sorting Σ _ hm1) as ts.
          pose proof (sort_is_prop_unique wfΣ hNorm hInj tp ts) as ep.
          cbn in ep. congruence.
        + destruct (IHh _ _ hm) as [en es].
          cbn [normal_form_eqb].
          split; [exact en|split; [exact en|apply normal_sort_eqb_refl]].
      - intros mA s' hm. exact (IHh _ _ hm). }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
      - destruct (IHh _ _ hm) as [_ es].
        split; [apply normal_form_eqb_refl|].
        split; [apply normal_form_eqb_refl|exact es].
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - destruct (IHh2 _ _ hm2) as [ea _].
        destruct (IHh3 _ _ hm3) as [eb _].
        destruct (IHh1 _ _ hm1) as [_ es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
          reflexivity.
        + split; [apply normal_form_eqb_refl|exact es].
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split.
      - intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
              exact (prim_not_at_product wfΣ hInj _ _ _ _ _ _ _ _ hs h)
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => discriminate H
          | H : tPrim _ = _ |- _ => discriminate H
          end).
        + destruct (IHh1 _ _ hm1) as [ea _].
          destruct (IHh2 _ _ hm2) as [eb _].
          destruct (fst IHh3 _ _ _ hm3) as [ef _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)) ef.
            reflexivity.
          * split.
            -- cbn [normal_form_eqb].
               rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
               reflexivity.
            -- eapply normal_sort_eqb_trans; [exact e|].
               apply normal_sort_eqb_sym. exact e0.
        + exfalso. exact y.
      - intros mA s' hm. depelim hm.
        + destruct (IHh1 _ _ hm1) as [ea _].
          destruct (IHh2 _ _ hm2) as [eb _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
            reflexivity.
          * eapply normal_sort_eqb_trans; [exact e|].
            apply normal_sort_eqb_sym. exact e0.
        + exfalso.
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ hm2)
            as hv. discriminate hv. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      all: try (exfalso;
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end).
      all: pose proof d as dg; pose proof d0 as dg0.
      all: unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      all: destruct (declared_inductive_inj dg dg0) as [<- <-].
      all: try congruence.
      destruct (IHh1 _ _ hm1) as [_ es].
      split.
      + cbn [normal_form_eqb].
        rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
        exact (IHh2 _ hm2).
      + split; [apply normal_form_eqb_refl|exact es]. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      all: try (exfalso;
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end).
      all: pose proof d as dg; pose proof d0 as dg0.
      all: unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      all: destruct (declared_inductive_inj dg dg0) as [<- <-].
      all: try congruence.
      assert (v0 = v) as -> by congruence.
      destruct (IHh1 _ _ hm1) as [_ es].
      split.
      + cbn [normal_form_eqb].
        rw eqb_refl normal_sort_eqb_refl (normal_form_eqb_refl _ (masked_instance v u)).
        exact (el_args_eqb _ _ _ _ _ (IHh2 _ hm2)).
      + split; [apply normal_form_eqb_refl|exact es]. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
        destruct (IHh1 _ _ hm1) as [en es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh2 _ hm2).
        + split; assumption.
      - exfalso. pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]]. congruence.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso. head_absurd.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tConstruct _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - exfalso. pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]]. congruence.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
        assert (vr0 = vr) as -> by congruence.
        destruct (IHh1 _ _ hm1) as [en es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (ctor_mask vr u)).
          destruct (IHh3 _ _ hm3) as [enT esT].
          cbn [andb]. apply andb_true_iff; split.
          * exact (normal_form_eqb_el _ _ _ _ _ enT esT).
          * exact (nf_skipn_eqb _ _ _ _ (IHh2 _ hm2)).
        + split; assumption.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso. head_absurd.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tConstruct _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
              exact (prim_not_at_ind wfΣ hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h)
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          | H : certified_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : certified_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              simp prim_type in H; injection H as H; try subst c0
          end).
        destruct (IHh _ _ hm) as [en es]. cbn [normal_form_eqb].
        first [rw eqb_refl|rw prim_string_eqb_refl]. rw en es. repeat split. }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
              exact (prim_not_at_ind wfΣ hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h)
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          | H : certified_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : certified_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              simp prim_type in H; injection H as H; try subst c0
          end).
        destruct (IHh _ _ hm) as [en es]. cbn [normal_form_eqb].
        first [rw eqb_refl|rw prim_string_eqb_refl]. rw en es. repeat split. }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
              exact (prim_not_at_ind wfΣ hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h)
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          | H : certified_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : certified_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              simp prim_type in H; injection H as H; try subst c0
          end).
        destruct (IHh _ _ hm) as [en es]. cbn [normal_form_eqb].
        first [rw eqb_refl|rw prim_string_eqb_refl]. rw en es. repeat split. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
              exact (prim_not_at_ind wfΣ hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h)
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          | H : certified_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : certified_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              simp prim_type in H; injection H as H; try subst c0
          end).
        destruct (IHh1 _ _ hm1) as [en es].
        destruct (IHh2 _ _ hm2) as [et _].
        destruct (fst IHh3 _ _ _ hm3) as [ed _].
        pose proof (IHh4 _ _ _ hm4) as ev.
        cbn [normal_form_eqb].
        change (normal_universe_eqb Σ (array_universe a) (array_universe a))
          with (normal_form_eqb Σ (nfUniverse (array_universe a)) (nfUniverse (array_universe a))).
        rw (normal_form_eqb_refl _ (nfUniverse (array_universe a))) et ed ev en es. repeat split. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
              exact (prim_not_at_ind wfΣ hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h)
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          end).
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
        destruct (IHh1 _ _ hm1) as [en es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh2 _ hm2).
        + split; assumption.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso.
        specialize (e0 ind u params mdecl idecl eq_refl
          (declared_constructor_inductive' d)).
        congruence. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
              exact (prim_not_at_ind wfΣ hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h)
          | h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
              exact (prim_not_at_product wfΣ hInj _ _ _ _ _ _ _ _ hs h)
          | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
          | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          end).
      - exfalso. head_absurd.
      - exfalso. head_absurd.
      - exfalso.
        pose proof d as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - apply mkApps_notApp_inj in H as [he ha];
          [|reflexivity|reflexivity].
        noconf he. subst args0.
        (* the two derivations select the same definition of the block *)
        match goal with
        | hx : nth_error mfix idx = Some ?d |- _ =>
            rw e in hx; noconf hx
        end.
        destruct (IHh1 _ _ hm1) as [en es].
        pose proof (IHh2 _ hm2) as ends.
        destruct (IHh3 _ _ hm3) as [ens _].
        split.
        + cbn [normal_form_eqb]. rw !eqb_refl ends ens.
          reflexivity.
        + split; assumption.
      - exfalso.
        pose proof (normal_derivation_neutral_whne wfΣ hm2) as hw.
        exact (whne_not_mkApps_cofix _ _ _ _ hw). }
  1:{ split; [|exact IHh1].
      intros m mA s'' hm. depelim hm; try contradiction;
        try (pose proof (neutral_not_value_former wfΣ _ _ _ _ _ h2)
          as hv; discriminate hv).
      all: try (exfalso; match goal with H : match tUp _ _ _ with _ => _ end |- _ => exact H end).
      all: try (exfalso; exact (whne_not_up _ _ _ _ (normal_derivation_neutral_whne wfΣ h2))).
      - exfalso.
        specialize (e ind u params mdecl idecl eq_refl
          (declared_constructor_inductive' d)).
        congruence.
      - exfalso.
        pose proof (normal_derivation_neutral_whne wfΣ h2) as hw.
        exact (whne_not_mkApps_cofix _ _ _ _ hw).
      - destruct (IHh2 _ _ _ hm2) as [en _].
        destruct (IHh1 _ _ hm1) as [eA es].
        split; [exact en|split; assumption]. }
  1:{ intros m B s' hm.
      unfold deep_neutral in hm.
      remember (nj_neutral Γ (tRel i) m B s') as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - (* Both derivations select the same context declaration. *)
        match goal with
        | hx : nth_error Γ i = Some ?d |- _ => rw e in hx; noconf hx
        end.
        split; [apply normal_form_eqb_refl|apply neutral_types_related_refl].
      - exfalso. head_absurd.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tConst c u) m B s') as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constant_to_gen in dg, dg0; tea.
        rw (declared_constant_inj _ _ dg dg0).
        split; [apply normal_form_eqb_refl|apply neutral_types_related_refl].
      - exfalso. head_absurd.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B0 s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tApp na sA sB A B f a) m B0 s')
        as j' eqn:ej' in hm.
      revert m B0 s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - destruct (IHh2 _ _ _ hm2) as [ef ej].
        destruct (IHh3 _ _ hm3) as [ea _].
        destruct (IHh4 _ _ hm4) as [eb _].
        destruct (fst IHh5 _ _ _ hm5) as [earg _].
        (* both heads' types are products, which do not reduce, so the two
           products, hence the two result types, are the same term *)
        pose proof (neutral_types_related_value_former ej eq_refl eq_refl) as same.
        noconf same.
        split; [|apply neutral_types_related_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl ?normal_sort_eqb_refl ef (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)) earg.
        reflexivity.
      - exfalso. symmetry in H. apply (f_equal head) in H.
        rw (head_tapp (mk_app_annot na sA sB A B a) f)
          head_mkApps in H.
        unfold isFixApp in e. rw H in e. discriminate e.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tProj p u params s c) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_projection_to_gen in dg, dg0; tea.
        destruct (declared_projection_inj dg dg0)
          as [<- [<- [<- <-]]].
        pose proof (IHh3 _ hm3) as eparams.
        destruct (IHh4 _ _ _ hm4) as [ec ej].
        pose proof (neutral_types_related_value_former ej eq_refl eq_refl) as same.
        noconf same.
        split; [|apply neutral_types_related_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl ?normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance u)) eparams ec.
        reflexivity.
      - exfalso. head_absurd.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tCase ci p c brs) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        pose proof (IHh2 _ hm2) as ep.
        pose proof (IHh3 _ hm3) as ecx.
        destruct (IHh4 _ _ hm4) as [er _].
        pose proof (IHh5 _ hm5) as ebs.
        destruct (IHh7 _ _ _ hm7) as [escr _].
        split; [|apply neutral_types_related_refl].
        cbn [normal_form_eqb list_el_gen].
        rw !eqb_refl ?normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx (normal_form_eqb_el _ _ _ _ _ er (normal_sort_eqb_refl _ _))
          (branches_el_gen_of_eqb _ _ _ _ _ ebs (normal_sort_eqb_refl _ _)) escr.
        reflexivity.
      - exfalso.
        exact (relevance_absurd wfΣ d (ic_declared d0) e
          (ic_relevance d0)).
      - exfalso.
        pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso. head_absurd.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tCase ci p c brs) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - exfalso.
        exact (relevance_absurd wfΣ d0 (ic_declared d) e0
          (ic_relevance d)).
      - destruct (ic_components_unique wfΣ d d0)
          as [[[emd eid] ecd] ebr].
        rw emd eid in hm3, hm4, hm5.
        rw emd eid ecd ebr in hm6.
        rw -(ic_context_unique wfΣ d d0)
          -(ic_left_unique wfΣ d d0) in hm1.
        rw -(ic_context_unique wfΣ d d0)
          -(ic_right_unique wfΣ d d0) in hm2.
        pose proof (fst (IHh1 _ _ hm1)) as el.
        pose proof (fst (IHh2 _ _ hm2)) as er.
        pose proof (IHh3 _ hm3) as ep.
        pose proof (IHh4 _ hm4) as ecx.
        pose proof (fst (IHh5 _ _ hm5)) as eret.
        pose proof (IHh6 _ hm6) as ebs.
        pose proof (fst (fst IHh7 _ _ _ hm7)) as escr.
        rw emd eid.
        split; [|apply neutral_types_related_refl].
        cbn [normal_form_eqb list_el_gen].
        rw !eqb_refl ?normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx (normal_form_eqb_el _ _ _ _ _ eret (normal_sort_eqb_refl _ _)) (branches_el_gen_of_eqb _ _ _ _ _ ebs (normal_sort_eqb_refl _ _)) escr (normal_form_eqb_el _ _ _ _ _ el (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ er (normal_sort_eqb_refl _ _)).
        reflexivity.
      - exfalso. pose proof (ic_one_branch d) as eb.
        congruence.
      - exfalso. head_absurd.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tCase ci p c []) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - exfalso.
        exact (relevance_absurd wfΣ d0 d e1 e0).
      - exfalso. pose proof (ic_one_branch d0) as eb.
        congruence.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        pose proof (IHh1 _ hm1) as ep.
        pose proof (IHh2 _ hm2) as ecx.
        destruct (IHh3 _ _ hm3) as [eret _].
        destruct (fst IHh4 _ _ _ hm4) as [escr _].
        split; [|apply neutral_types_related_refl].
        cbn [normal_form_eqb list_el_gen].
        rw !eqb_refl ?normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx (normal_form_eqb_el _ _ _ _ _ eret (normal_sort_eqb_refl _ _)) escr.
        reflexivity.
      - exfalso. head_absurd.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (mkApps (tFix mfix idx) args) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej';
        try (exfalso; head_absurd).
      - exfalso. apply (f_equal head) in H.
        rw (head_tapp (mk_app_annot na sA sB A0 B a2) f0)
          head_mkApps in H.
        unfold isFixApp in e0. rw H in e0. discriminate e0.
      - apply mkApps_notApp_inj in H as [he ha];
          [|reflexivity|reflexivity].
        noconf he. subst args0. rw e in e0. noconf e0.
        pose proof (IHh2 _ hm2) as eds.
        destruct (IHh3 _ _ hm3) as [ens ej].
        split; [|rw ej; apply neutral_types_related_refl].
        cbn [normal_form_eqb]. rw !eqb_refl eds ens.
        reflexivity.
      - destruct (IHhm _ _ _ eq_refl) as [en ej].
        split; [exact en|]. exact (neutral_types_related_lower_r ej).
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (neutral_types_related_red_r hm2_1 ej). }
  1:{ intros m B s'' hm.
      destruct (IHh _ _ _ hm) as [en ej].
      split; [exact en|]. exact (neutral_types_related_lower_l ej). }
  1:{ intros m B s' hm.
      destruct (IHh1 _ _ _ hm) as [en ej].
      split; [exact en|].
      depelim h2.
      exact (neutral_types_related_red_l (fun v hv => IHh2p _ _ hv h2_1) ej). }
  (* [dn_spine_nil]: the other walk on an empty list is the same rule, so the
     two results are the incoming type itself. *)
  1:{ intros m V hm. depelim hm.
      split; [apply normal_form_eqb_refl|reflexivity]. }
  (* [dn_spine_cons]: the two walks consume the same annotation, since they
     consume the same list, and continue at the same product, the weak-head
     normal form the incoming type reduces to. *)
  1:{ intros m V hm. depelim hm.
      destruct (IHh1 _ _ hm1) as [ea _].
      destruct (IHh2 _ _ hm2) as [eb _].
      destruct (fst IHh3 _ _ _ hm3) as [earg _].
      pose proof (IHh4 _ _ hm4) as same. noconf same.
      destruct (IHh7 _ _ hm7) as [es ej].
      split; [|exact ej].
      cbn [normal_form_eqb].
      rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) earg es
        (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
      reflexivity. }
  all: try solve [intros m hm; depelim hm;
    apply normal_form_eqb_refl].
  1:{ intros m hm. depelim hm.
      destruct (fst IHh2 _ _ _ hm2) as [ea _].
      pose proof (IHh3 _ hm3) as es.
      cbn [normal_form_eqb]. rw ea es. reflexivity. }
  1:{ intros m hm. depelim hm.
      exact (IHh _ hm). }
  1:{ intros m hm. depelim hm.
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ea _].
      cbn [normal_form_eqb].
      rw !eqb_refl ?normal_sort_eqb_refl ea ecx.
      reflexivity. }
  1:{ intros m hm. depelim hm.
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ea _].
      destruct (fst IHh3 _ _ _ hm3) as [eb _].
      cbn [normal_form_eqb].
      rw !eqb_refl ?normal_sort_eqb_refl ea eb ecx.
      reflexivity. }
  1:{ intros m hm. depelim hm.
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ety _].
      destruct (fst IHh3 _ _ _ hm3) as [eb _].
      pose proof (IHh4 _ hm4) as ebs.
      cbn [normal_form_eqb].
      rw ecx ety eb ebs. reflexivity. }
  1:{ intros m hm. depelim hm.
      destruct (IHh1 _ _ hm1) as [ety _].
      destruct (fst IHh2 _ _ _ hm2) as [eb _].
      pose proof (IHh3 _ hm3) as eds.
      cbn [normal_form_eqb].
      rw !eqb_refl ?normal_sort_eqb_refl
        (normal_form_eqb_el _ _ _ _ _ ety (normal_sort_eqb_refl _ _)) eb eds.
      reflexivity. }
  (* The lift rules. *)
  all: try solve [intros hw; pose proof (whnf_up_sorts _ _ _ _ hw); congruence].
  all: try solve [intros hw; pose proof (whnf_up_body _ _ _ _ hw) as hb;
    cbn in hb; exact hb].
  all: try solve [intros u0 hu;
    destruct (whred1_up_inv _ _ _ _ _ hu) as [[he|hb]|[A' hA]];
    [congruence
    |try (match goal with H : certified_derivation _ (nj_whne _ ?B) |- _ =>
       destruct B; cbn in hb; try contradiction;
       first [exact (whne_not_up _ _ _ _ H)
             |pose proof (whne_not_value_former _ _ H) as hv; discriminate hv] end);
     cbn in hb; contradiction
    |first [eauto
           |pose proof (step_not_value_former _ _ _ hA) as hv; discriminate hv]]].
  all: try solve [intros hw; apply whnf_up_whnf_body in hw; eauto].
  all: try solve [intros u0 hu;
    destruct (whred1_up_inv _ _ _ _ _ hu) as [[he|hb]|[A' hA]];
    [congruence|cbn in hb; exact hb
    |unfold whred1 in hA; inversion hA; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end]].
  1:{ intros m s0 hm.
      destruct (type_whnf_up_inv hm) as [nA' [[-> e'] hA]].
      destruct (IHh _ _ hA) as [en _].
      split; [exact (nf_up_eqb _ _ _ _ _ en)|].
      eapply normal_sort_eqb_trans; [eassumption|apply normal_sort_eqb_sym; exact e']. }
  1:{ split.
      - intros m mA s0 hm.
        destruct (normal_whnf_up_inv hm) as [nA' [[-> ->] [hT hA]]].
        match goal with IH : forall m s', deep_type_whnf _ _ A m s' -> _ |- _ =>
          destruct (IH _ _ hA) as [en _] end.
        match goal with IH : forall m s', deep_type_whnf _ _ (tSort S) m s' -> _ |- _ =>
          destruct (IH _ _ hT) as [_ es] end.
        split; [exact (nf_up_eqb _ _ _ _ _ en)|].
        split; [apply normal_form_eqb_refl|exact es].
      - match goal with IH : forall m s', deep_type_whnf _ _ (tSort S) m s' -> _ |- _ =>
          exact IH end. }
  1:{ split.
      - intros m mA s0 hm.
        destruct (normal_whnf_at_up_inv hm) as [nA' [[-> e'] hn]].
        destruct (fst IHh2 _ _ _ hn) as [en [ea _]].
        split; [exact en|].
        split; [exact (nf_up_eqb _ _ _ _ _ ea)|].
        eapply normal_sort_eqb_trans; [eassumption|apply normal_sort_eqb_sym; exact e'].
      - intros mA s0 hm.
        destruct (type_whnf_up_inv hm) as [nA' [[-> e'] hA]].
        destruct (snd IHh2 _ _ hA) as [ea _].
        split; [exact (nf_up_eqb _ _ _ _ _ ea)|].
        eapply normal_sort_eqb_trans; [eassumption|apply normal_sort_eqb_sym; exact e']. }
  all: try solve [intro hw; exact (certified_upA_app_not_whnf hw)].
  (* a step under an arity lift: the lifted function is not weak head normal *)
  all: intro hw; depelim hw;
    first [exfalso; eapply certified_whne_not_upA; eassumption
          |exact (IHh ltac:(eassumption))
          |exfalso; match goal with
         | H : mkApps _ ?l = _ |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         | H : _ = mkApps _ ?l |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         end].
  (* The components set aside at the start. *)
  Unshelve.
  (* the reductions of the source of a reduction are pairwise comparable *)
  all: try solve [intros hns v0 w0 hv hw;
    depelim hv; [|exfalso; eauto]; depelim hw; [|exfalso; eauto];
    left; apply dn_red_refl].
  all: try solve [intros hns v0 w0 hv hw; depelim hv; depelim hw;
    [left; apply dn_red_refl
    |left; eapply dn_red_step; eassumption
    |right; eapply dn_red_step; eassumption
    |pose proof (IHh1u _ hv1) as ->; pose proof (IHh1u _ hw1) as ->;
     exact (IHh2p hns _ _ hv2 hw2)]].
  all: try solve [exact (IHh1p IHh2)].
  all: try solve [exact IHh1p].
  (* a weak head step is the only one of its source *)
  all: intros v hv.
  (* the two fixpoint rules read their reduct off the SECOND derivation and
     need no inversion at all *)
  all: try solve [symmetry;
    exact (snd (normal_derivation_step_fix _ hv _ _ _ _ _ eq_refl e) e0)].
  all: try solve [symmetry;
    exact (normal_derivation_step_fix_arg _ hv _ _ _ _ _ _ _ _
             eq_refl e e0 h (fun w hw => eq_sym (IHhu w hw)))].
  all: depelim hv.
  all: try reflexivity.
  (* an applied arity lift pushes only when its function is weak head normal,
     and steps in its function otherwise: the two exclude each other by the
     first components of the induction (TO_REVIEW note 94) *)
  all: try solve [exfalso; match goal with IH : _ -> False |- _ =>
    eapply IH; eapply dn_whnf_upA; eassumption end].
  all: try solve [exfalso;
    match goal with H : certified_derivation _ (nj_step _ (tUpA _ _ _) _) |- _ =>
      destruct (whred1_upA_inv _ _ _ _ _ H) as [? [? _]] end;
    match goal with IH : forall u, _ -> False |- _ =>
      eapply IH; eassumption end].
  all: try head_absurd.
  all: try step_absurd.
  all: try solve [exfalso; match goal with
    | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
      D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
        exact (relevance_absurd wfΣ Hd (ic_declared D) Hr (ic_relevance D))
    end].
  (* one rule against itself: a lookup, or the induction hypothesis, decides
     the reduct *)
  all: try (now f_equal; congruence).
  all: try (now f_equal; eauto).
  all: try (now apply ic_reduct_unique).
  all: try (now cofix_spine_inj; f_equal; congruence).
  all: annot_eta_det.
  all: try quot_stuck_absurd_det.
  all: try (now quot_mk_spine_inj_det; quot_decls_unique_det; f_equal; congruence).
  all: try (now repeat f_equal; eauto).
  - (* two unfoldings of one constant *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_constant_to_gen in dg, dg0; tea.
    rw (declared_constant_inj _ _ dg dg0) in e. rw e in e0. now noconf e0.
  - (* the application congruence against the fixpoint contraction: put the
       congruence back together and let the spine lemma read the reduct *)
    assert (hfull : whred1 Σ Γ (tApp na sA sB A B f a)
        (tApp na sA sB A B f' a)) by now constructor.
    exact (snd (normal_derivation_step_fix _ hfull _ _ _ _ _ H e) e0).
  - (* the application congruence against the argument congruence: either the
       shorter spine no longer reaches the recursive argument, and then it
       cannot step, or it does and the induction hypothesis applies to it *)
    destruct suffix as [|yy suf] using rev_ind; [|clear IHsuf].
    + exfalso.
      rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
      destruct (normal_derivation_step_fix _ h _ _ _ _ _ eq_refl e) as [hlt _].
      lia.
    + rw app_comm_cons app_assoc mkApps_app in H. cbn in H.
      unfold mkApp in H. noconf H.
      assert (hshort : whred1 Σ Γ (mkApps (tFix mfix idx) (pre ++ a0 :: suf))
          (mkApps (tFix mfix idx) (pre ++ mk_app_annot a0.(aa_name)
             a0.(aa_sdom) a0.(aa_scod) a0.(aa_dom) a0.(aa_cod) a' :: suf)))
        by (eapply dn_fix_arg; eassumption).
      rw (IHhu _ hshort) app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

End Det.

Section DeterminismConsequences.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Theorem deep_type_unique {Γ A n m s s'} :
  deep_type Σ Γ A n s -> deep_type Σ Γ A m s' ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intros h h'. exact ((normal_derivation_determinism wfΣ hNorm hInj _ h).1 _ _ h').
Qed.

Theorem deep_normal_unique {Γ t n m A nA mA s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t m A mA s' ->
  normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
    × normal_sort_eqb Σ s s' = true.
Proof.
  intros h h'. exact ((normal_derivation_determinism wfΣ hNorm hInj _ h).1 _ _ _ h').
Qed.

Theorem deep_whnf_nostep {Γ t u} :
  whnf Σ Γ t -> whred1 Σ Γ t u -> False.
Proof.
  intros h. exact (normal_derivation_determinism wfΣ hNorm hInj _ h u).
Qed.

(** A weak head step is deterministic.  The statement is a component of the
    simultaneous induction: an applied arity lift pushes only once the lifted
    function is weak head normal (TO_REVIEW note 94), so that the push and the
    step of the function exclude each other is the statement that a weak head
    normal form does not step. *)
Theorem weak_head_step_unique Γ t u v :
  whred1 Σ Γ t u -> whred1 Σ Γ t v -> u = v.
Proof.
  intro h. exact ((normal_derivation_determinism wfΣ hNorm hInj _ h).2 v).
Qed.

Lemma whred_prefix {Γ t u v} :
  whred Σ Γ t u -> whred Σ Γ t v -> whred Σ Γ u v + whred Σ Γ v u.
Proof.
  unfold whred. intros h1. remember (nj_red Γ t u) as j eqn:ej.
  revert t u v ej.
  induction h1; intros tt uu vv ej h2; noconf ej.
  - left. exact h2.
  - depelim h2.
    + right. eapply dn_red_step; [exact h1_1|exact h1_2].
    + pose proof (weak_head_step_unique _ _ _ _ h1_1 h2_1) as e.
      subst. exact (IHh1_2 _ _ _ eq_refl h2_2).
Qed.

Lemma whred_joinable_red_l {Γ A A' B} :
  whred Σ Γ A A' -> whred_joinable (Σ := Σ) Γ A B ->
  whred_joinable (Σ := Σ) Γ A' B.
Proof.
  intros r [C [h1 h2]]. destruct (whred_prefix r h1) as [h|h].
  - exists C. split; assumption.
  - exists A'. split; [apply dn_red_refl|exact (whred_trans h2 h)].
Qed.

Lemma whred_joinable_red_r {Γ A B B'} :
  whred Σ Γ B B' -> whred_joinable (Σ := Σ) Γ A B ->
  whred_joinable (Σ := Σ) Γ A B'.
Proof.
  intros r h. apply whred_joinable_sym.
  apply (whred_joinable_red_l r). now apply whred_joinable_sym.
Qed.

End DeterminismConsequences.

Section ProofIrrelevanceCase.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Lemma deep_normal_prop_form {Γ t n A nA s} :
  deep_normal Σ Γ t n A nA s -> Sort.is_sprop s = true -> n = nfProof nA.
Proof.
  intros h hp. unfold deep_normal in h. depelim h; congruence.
Qed.

Lemma complete_proof_case {Γ t u A n m nA mA s s'} :
  Sort.is_sprop s = true -> Sort.is_sprop s' = true ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hp hp' h h'.
  rw (deep_normal_prop_form h hp) (deep_normal_prop_form h' hp').
  cbn [normal_form_eqb].
  exact (deep_type_unique wfΣ hNorm hInj
    (deep_normal_boundary Σ _ _ _ _ _ _ h)
    (deep_normal_boundary Σ _ _ _ _ _ _ h')).1.
Qed.

End ProofIrrelevanceCase.

Section ComparisonInterfaces.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Definition ComparisonCompleteAt Γ t u A : Type :=
  forall n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    normal_form_eqb Σ n m = true.

Lemma comparison_complete_refl Γ t A : ComparisonCompleteAt Γ t t A.
Proof.
  intros n m nA mA s s' h h'.
  exact (deep_normal_unique wfΣ hNorm hInj h h').1.
Qed.

(** Normalizing a type as a term at a sort produces its deep type form. *)
Lemma normal_sort_eqb_prop_l {s} :
  normal_sort_eqb Σ sSProp s = true -> s = sSProp.
Proof.
  rw normal_sort_eqb_spec. intro e.
  destruct s; cbn in e; [reflexivity|contradiction|contradiction].
Qed.

(** An el comparison whose left form is a core form may change its left
    sort to any sort equal to it. *)
Lemma normal_type_el_eqb_core_retype_l {s0 s1 x s y} :
  nf_el_core x = true -> normal_sort_eqb Σ s1 s0 = true ->
  normal_type_el_eqb Σ s0 x s y = true -> normal_type_el_eqb Σ s1 x s y = true.
Proof.
  intros hx e h.
  rw (el_gen_generic _ _ _ _ _ _ hx) in h. rw (el_gen_generic _ _ _ _ _ _ hx).
  apply andb_true_iff in h. destruct h as [h1 h2].
  apply andb_true_iff. split; [|exact h2].
  exact (normal_sort_eqb_trans _ _ _ _ e h1).
Qed.

Lemma deep_normal_whnf_sort_type {Γ t n S nS s'} :
  deep_normal_whnf Σ Γ t n (tSort S) nS s' -> deep_type_whnf Σ Γ t n S.
Proof.
  intro h. unfold deep_normal_whnf in h.
  remember (tSort S) as A eqn:eA. depelim h; try discriminate eA.
  - (* a sort *) noconf eA. eapply dn_type_sort; eassumption.
  - (* a product *) noconf eA. eapply dn_type_prod; eassumption.
  - (* an applied inductive *) noconf eA. eapply dn_type_ind; eassumption.
  - (* a node of a cumulative block *) noconf eA. eapply dn_type_indV; eassumption.
  - (* a neutral.  Its expected type normalizes to its own sort, so the
       recorded normal form is that sort, and the neutral's inferred type is
       the sort up to lifts, which is what [dn_type_neutral] asks. *)
    noconf eA.
    match goal with hty : certified_derivation Σ (nj_type_whnf _ (tSort _) _ _) |- _ =>
      pose proof hty as hty'; depelim hty'
    end.
    2:{ exfalso. match goal with
        | hw : certified_derivation Σ (nj_whne _ (tSort _)) |- _ =>
            exact (deep_whne_not_sort Σ _ _ hw) end. }
    match goal with hn : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
      eapply dn_type_neutral;
        [eassumption|exact (normal_derivation_neutral_whne wfΣ hn)
        |exact hn|eassumption|] end.
    refine (normal_type_el_eqb_core_retype_l _ (normal_sort_eqb_sym _ _ _ _) _);
      [reflexivity|eassumption|eassumption].
  - (* a stuck lift: its normal form is the lift node's type form *)
    noconf eA.
    match goal with ht : Σ ;;; Γ |- tUp _ _ _ : tSort _ |- _ =>
      destruct (inversion_tUp ht) as [_ [ws' _]] end.
    eapply dn_type_up; eassumption.
Qed.

Lemma deep_normal_sort_type {Γ t n S nS s'} :
  deep_normal Σ Γ t n (tSort S) nS s' -> deep_type Σ Γ t n S.
Proof.
  intro h. unfold deep_normal in h.
  remember (tSort S) as A eqn:eA. depelim h.
  - (* read through the head: the reduction out of a sort is the empty one,
       so the term's own reduction is a reduction of A type at that sort *)
    subst A.
    depelim h1.
    pose proof (red_from_sort h1_1) as ->.
    depelim h2.
    eapply dn_type_red.
    + eapply dn_red_type; eassumption.
    + exact (deep_normal_whnf_sort_type h3).
  - (* a proof: its type would be a sort living in [sSProp], and none does *)
    exfalso. subst A.
    unfold deep_type in h. depelim h.
    depelim h1.
    pose proof (red_from_sort h1_1) as ->.
    depelim h2.
    2:{ exact (deep_whne_not_sort Σ _ _ h2_1). }
    pose proof (normal_sort_eqb_prop_l e) as ep.
    destruct S; discriminate ep.
Qed.

Definition TypeComparisonCompleteAt Γ A B : Type :=
  forall nA nB s s',
    deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s' ->
    normal_form_eqb Σ nA nB = true.

Lemma type_comparison_complete_at {Γ A B s} :
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) ->
  ComparisonCompleteAt Γ A B (tSort s) -> TypeComparisonCompleteAt Γ A B.
Proof.
  intros hA hB hc nA nB σ σ' h h'.
  pose proof (hS := type_Sort Σ Γ s (typing_wf_local hA)
    (typing_wf_sort wfΣ hA)).
  destruct (@deep_type_normalization_in cf gc Σ hNorm Γ A (tSort s)
    (Sort.super s) hA hS) as [mS [m hm]].
  destruct (@deep_type_normalization_in cf gc Σ hNorm Γ B (tSort s)
    (Sort.super s) hB hS) as [mS' [m' hm']].
  pose proof (ea := (deep_type_unique wfΣ hNorm hInj h
    (deep_normal_sort_type hm)).1).
  pose proof (eb := (deep_type_unique wfΣ hNorm hInj
    (deep_normal_sort_type hm') h').1).
  exact (normal_form_eqb_trans _ _ _ _ ea
    (normal_form_eqb_trans _ _ _ _ (hc _ _ _ _ _ _ hm hm') eb)).
Qed.

End ComparisonInterfaces.

Section WeakHeadExpansion.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** The two halves of a reduction to weak-head normal form. *)
Lemma deep_red_term_parts {Γ t t' A s} :
  deep_red_term Σ Γ t t' A s -> whred Σ Γ t t' * whnf Σ Γ t'.
Proof.
  intro h. unfold deep_red_term in h. depelim h. split.
  - match goal with hh : certified_derivation Σ (nj_red _ _ _) |- _ => exact hh end.
  - match goal with hh : certified_derivation Σ (nj_whnf _ _) |- _ => exact hh end.
Qed.

(** A normalization reduces to weak-head normal form first, so a derivation
    splits into that reduction and the normal form read at its reduct. *)
Lemma deep_normal_reduction_certificate {Γ t n A nA s} :
  deep_normal Σ Γ t n A nA s -> Sort.is_sprop s = false ->
  ∑ A' t', (deep_red_type Σ Γ A A' s * deep_red_term Σ Γ t t' A' s)
    * deep_normal_whnf Σ Γ t' n A' nA s.
Proof.
  intros h hp. unfold deep_normal in h. depelim h; [|discriminate hp].
  exists A', t'. split; [split|]; assumption.
Qed.

Lemma whnf_reduct_unique {Γ t u v} :
  whred Σ Γ t u -> whnf Σ Γ u ->
  whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof.
  intros r hu r' hv.
  exact ((normal_derivation_determinism wfΣ hNorm hInj _ r).1 v
    (fun w hw => deep_whnf_nostep wfΣ hNorm hInj hu hw) r' hv).
Qed.

End WeakHeadExpansion.

Section StructuralTermComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** A term normalized at a chain of lifts over a sort is a type: the raises
    peel the lifts, and [type_Lower] moves any typing at the chain down to
    the sort (TO_REVIEW 1.12, note 17). *)
Lemma deep_normal_whnf_lifted_sort_type {Γ t n A nA s} :
  up_core_sort A <> None -> deep_normal_whnf Σ Γ t n A nA s ->
  ∑ R, deep_type_whnf Σ Γ t n R ×
    (forall u, typing Σ Γ u A -> typing Σ Γ u (tSort R)).
Proof.
  revert t n nA s. induction A; intros t0 n0 nA0 s0 hA cert.
  all: try (eexists; split;
    [exact (deep_normal_whnf_sort_type wfΣ cert)|exact (fun u hu => hu)]; fail).
  all: cbn [up_core_sort] in hA; try (exfalso; exact (hA eq_refl)).
  pose proof cert as cert'. unfold deep_normal_whnf in cert'. depelim cert'.
  all: try contradiction.
  all: try (exfalso; match goal with H : tUp _ _ _ = prim_type _ _ |- _ =>
    cbn in H; discriminate H end).
  all: destruct (IHA _ _ _ _ hA cert'2) as [R [hR low]];
    destruct (inversion_tUp t2) as [hX [wb lab]];
    exists R; split; [exact hR|];
    intros u' hu; apply low;
    exact (type_Lower _ _ _ _ _ _ hu hX wb lab).
Qed.

(** A canonical type form normalized as a term is assigned a universe up to
    lifts: the assigned type is a chain of lifts over a sort, read through by
    [dn_normal_raise], and [type_Lower] moves any typing at it down to the
    sort (TO_REVIEW 1.12, note 17). *)
Lemma deep_normal_whnf_structural_type {Γ t n A nA s} :
  structural_type_form n -> deep_normal_whnf Σ Γ t n A nA s ->
  ∑ R, deep_type_whnf Σ Γ t n R ×
    (forall u, typing Σ Γ u A -> typing Σ Γ u (tSort R)).
Proof.
  revert t n nA s. induction A; intros t0 n0 nA0 s0 shape cert.
  all: try (eexists; split;
    [exact (deep_normal_whnf_sort_type wfΣ cert)|exact (fun u hu => hu)]; fail).
  all: pose proof shape as shape'; pose proof cert as cert';
    unfold deep_normal_whnf in cert'; depelim shape'; depelim cert';
    try discriminate.
  all: try (exfalso; match goal with
    H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as neutral;
      cbn [neutral_nf_property neutral_nf] in neutral; discriminate neutral
  end).
  (* the raise through a stuck lift; its inner reading is at [A] *)
  all: destruct (IHA _ _ _ _ shape cert'2) as [R [hR low]];
    destruct (inversion_tUp t2) as [hX [wb lab]];
    exists R; split; [exact hR|];
    intros u' hu; apply low;
    exact (type_Lower _ _ _ _ _ _ hu hX wb lab).
Qed.

(** Recover type normalization from a structural term form. *)
Lemma deep_normal_structural_type {Γ t n A nA s} :
  structural_type_form n -> deep_normal Σ Γ t n A nA s ->
  ∑ R, deep_type Σ Γ t n R.
Proof.
  intros shape cert. unfold deep_normal in cert. depelim cert.
  - destruct (deep_normal_whnf_structural_type shape cert3) as [R [node low]].
    exists R. eapply dn_type_red; [|exact node].
    unfold deep_red_term in cert2. depelim cert2.
    pose proof (low _ t2) as htR.
    eapply dn_red_type; try eassumption.
    exact (normal_conversion_retype wfΣ htR c).
  - depelim shape; discriminate.
Qed.

(** A term certificate for a type can be read as type normalization even
    when its assigned type is only convertible to a universe. *)
Lemma deep_normal_typed_at_sort {Γ t n A nA s R} :
  deep_normal Σ Γ t n A nA s -> typing Σ Γ t (tSort R) ->
  ∑ R', deep_type Σ Γ t n R'.
Proof.
  intros cert sorted. unfold deep_normal in cert. depelim cert.
  - pose proof (type_Sort Σ Γ R (typing_wf_local sorted)
      (typing_wf_sort wfΣ sorted)) as sortSorted.
    pose proof cert2 as termRed. unfold deep_red_term in termRed. depelim termRed.
    (* the assigned type and the universe are related by a chain, so the
       assigned type's whnf is a sort up to one lift *)
    pose proof (deep_type_red_whnf cert1) as wA'.
    pose proof (chain_lagree wfΣ hNorm hInj sortSorted (dn_whnf_sort Σ Γ R) wA'
      (typing_unique wfΣ Γ t _ _ sorted t2)) as la.
    depelim la;
      [|match goal with h : lift_core (tSort _) = tInd _ _ _ |- _ =>
          cbn in h; discriminate h end].
    cbn [lift_core] in c0 |- *.
    assert (wX : whnf Σ Γ (lift_core A')).
    { destruct A'; cbn [lift_core]; try exact wA'.
      exact (whnf_up_whnf_body _ _ _ _ wA'). }
    destruct (conv_typing wfΣ _  _ _ _ c0) as [_ hX].
    pose proof (hInj Γ  (tSort R) (lift_core A') _ _ _
      (dn_whnf_sort Σ Γ R) wX sortSorted hX c0) as agreement.
    destruct (deep_sort_agreement_left agreement) as [R' [node _]].
    assert (hcore : up_core_sort A' <> None).
    { destruct A'; cbn [lift_core] in node; cbn [up_core_sort];
        try (subst; cbn; discriminate); try discriminate node. }
    destruct (deep_normal_whnf_lifted_sort_type hcore cert3) as [R'' [nodeT low]].
    exists R''. eapply dn_type_red; [|exact nodeT].
    eapply dn_red_type; try eassumption.
    + exact (low _ t2).
    + exact (normal_conversion_retype wfΣ (low _ t2) c).
  - pose proof (type_Sort Σ Γ R (typing_wf_local sorted)
      (typing_wf_sort wfΣ sorted)) as sortSorted.
    pose proof (chain_sort_indices wfΣ hNorm hInj
      (typing_unique wfΣ Γ t A (tSort R) t1 sorted)
      (deep_type_has_type Σ _ _ _ _ cert) sortSorted) as impossible.
    exfalso. destruct R; cbn in impossible; first [discriminate impossible|contradiction].
Qed.

(** Structural type forms compare as terms at arbitrary assigned types. *)
Theorem deep_normal_structural_comparison {Γ t u A B n m nA nB s s' T} :
  structural_type_form n ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B nB s' ->
  convSpec0 typing Σ Γ  t u T ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape left right converted.
  destruct (deep_normal_structural_type shape left) as [R leftType].
  pose proof (conversion_retype wfΣ converted
    (deep_type_has_type Σ _ _ _ _ leftType)) as typeConverted.
  destruct (deep_normal_typed_at_sort right
    (conv_typing wfΣ _  _ _ _ typeConverted).2) as [R' rightType].
  exact (structural_type_comparison_complete wfΣ hNorm hInj _ shape
    _ _ _ _ _ _ _ _
    (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ leftType)))
    leftType rightType typeConverted).
Qed.
(** Proof terms normalized at different assigned types compare when the left
    proposition has a structural form. Typing uniqueness supplies the type
    conversion and ensures that the right normalization also erases proofs. *)
Theorem deep_normal_structural_proof_comparison {Γ t u A B n m nA nB s s' T} :
  structural_type_form nA -> Sort.is_sprop s = true ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B nB s' ->
  convSpec0 typing Σ Γ  t u T ->
  normal_form_eqb Σ n m = true.
Proof.
  intros shape proofSort left right converted.
  assert (isSProp : s = sSProp) by (destruct s; cbn in proofSort; congruence).
  subst s.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (deep_normal_soundness Σ _ _ _ _ _ _ left) as typed.
  pose proof (deep_normal_soundness Σ _ _ _ _ _ _ right) as typed'.
  pose proof (conversion_retype wfΣ converted typed) as convertedAtA.
  pose proof (typing_unique wfΣ Γ u A B
    (conv_typing wfΣ _  _ _ _ convertedAtA).2 typed') as typesChain.
  pose proof (chain_sort_indices wfΣ hNorm hInj typesChain
    (deep_type_has_type Σ _ _ _ _ leftType)
    (deep_type_has_type Σ _ _ _ _ rightType)) as sorts.
  assert (isSProp' : s' = sSProp) by (destruct s'; cbn in sorts; first [reflexivity|discriminate sorts]).
  subst s'.
  rw (deep_normal_prop_form left eq_refl) (deep_normal_prop_form right eq_refl).
  cbn [normal_form_eqb].
  exact (structural_type_chain_comparison wfΣ hNorm hInj shape typesChain leftType rightType).
Qed.

End StructuralTermComparison.

Section TransportStatements.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Definition DeepTypeVassMove : Type :=
  forall Γ na na' s s' A A' B n m sB sB',
    eq_binder_annot na na' ->
    eq_sort Σ  s s' -> eq_sort Σ  sB sB' ->
    convSpec0 typing Σ Γ  A A' (tSort s) ->
    deep_type Σ (Γ ,, vass na s A) B n sB ->
    deep_type Σ (Γ ,, vass na' s' A') B m sB' ->
    normal_form_eqb Σ n m = true.

Definition DeepNormalRetype : Type :=
  forall Γ t A B r n m nA nB s s',
    convSpec0 typing Σ Γ  A B (tSort r) ->
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ t m B nB s' ->
    normal_form_eqb Σ n m = true.

(** A substitution for a definition must use its body. The right
    substituend may be any term convertible to the left one. *)
Definition DeepNormalSubst : Type :=
  forall Γ (dd : context_decl) A u u' x x' C,
    PCUICSubslet.subslet Σ Γ [u] [dd] ->
    convSpec0 typing Σ Γ  u u' A ->
    convSpec0 typing Σ (Γ ,, dd)  x x' C ->
    @ComparisonCompleteAt cf gc Σ Γ (x {0 := u}) (x' {0 := u'}) (C {0 := u}).

Definition DeepNormalAppAnnot : Type :=
  forall Γ na na' sA sA' sB sB' A A' B B' f a T,
    eq_binder_annot na na' ->
    eq_sort Σ  sA sA' -> eq_sort Σ  sB sB' ->
    convSpec0 typing Σ Γ  A A' (tSort sA) ->
    convSpec0 typing Σ (Γ ,, vass na sA A)  B B' (tSort sB) ->
    @ComparisonCompleteAt cf gc Σ Γ (tApp na sA sB A B f a)
      (tApp na' sA' sB' A' B' f a) T.

(** Certified case reductions transport source conversion to the reducts.
    Comparing their raw weak-head forms requires non-propositional type sorts;
    proof terms use erased deep forms. *)
Definition DeepCaseIota : Type :=
  forall Γ ci p p' c c' brs brs' A X Y n m nA mA s s',
    convSpec0 typing Σ Γ  (tCase ci p c brs) (tCase ci p' c' brs') A ->
    deep_red_term Σ Γ (tCase ci p c brs) X A s ->
    deep_red_term Σ Γ (tCase ci p' c' brs') Y A s' ->
    Sort.is_sprop s = false -> Sort.is_sprop s' = false ->
    deep_normal_whnf Σ Γ X n A nA s ->
    deep_normal_whnf Σ Γ Y m A mA s' ->
    normal_form_eqb Σ n m = true.

Definition DeepCaseIrrel : Type :=
  forall Γ ci p p' c c' brs brs' md id A n m nA mA s s',
    declared_inductive Σ ci.(ci_ind) md id ->
    id.(ind_relevance) = Irrelevant ->
    convSpec0 typing Σ Γ  (tCase ci p c brs) (tCase ci p' c' brs') A ->
    deep_normal Σ Γ (tCase ci p c brs) n A nA s ->
    deep_normal Σ Γ (tCase ci p' c' brs') m A mA s' ->
    normal_form_eqb Σ n m = true.

Definition DeepNormalProjAnnot : Type :=
  forall Γ pr md id cd pd uu uu' pars pars' sr sr' x T,
    declared_projection Σ pr md id cd pd ->
    cmp_universe_instance (eq_universe Σ ) uu uu' ->
    conv_ctx_inst (fun Δ t v B => convSpec0 typing Σ Δ  t v B)
      Γ pars pars'
      (List.rev (subst_instance uu (md.(ind_params) : context))) ->
    eq_sort Σ  sr sr' ->
    @ComparisonCompleteAt cf gc Σ Γ (tProj pr uu pars sr x)
      (tProj pr uu' pars' sr' x) T.

End TransportStatements.

Section NeutralObservationCompleteness.

Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (happ : CertifiedNeutralAppComparison Σ).

(** Observe the forms through a fresh variable of type [A -> Type₀], retyped
    to [B -> Type₀] on the right. Weakening supplies both argument derivations.
    The application results have a relevant type sort, including when the
    arguments themselves are proofs. *)
Lemma comparison_complete_observe {Γ t u A B r n m nA nB s s'} :
  convSpec0 typing Σ Γ  A B (tSort r) ->
  convSpec0 typing Σ Γ  t u A ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B nB s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hAB hc hn hm.
  destruct (structural_type_formb n) eqn:leftShape.
  { exact (deep_normal_structural_comparison wfΣ hNorm hInj
      (structural_type_formb_sound _ leftShape) hn hm hc). }
  destruct (structural_type_formb m) eqn:rightShape.
  { apply normal_form_eqb_sym.
    exact (deep_normal_structural_comparison wfΣ hNorm hInj
      (structural_type_formb_sound _ rightShape) hm hn (conv_Sym typing Σ Γ  _ _ _ hc)). }
  clear leftShape rightShape.
  destruct (structural_type_formb nA && Sort.is_sprop s) eqn:proofShape.
  { move/andP: proofShape => [typeShape proofSort].
    exact (deep_normal_structural_proof_comparison wfΣ hNorm hInj
      (structural_type_formb_sound _ typeShape) proofSort hn hm hc). }
  clear proofShape.
  pose proof (hAn := deep_normal_boundary Σ _ _ _ _ _ _ hn).
  pose proof (hBn := deep_normal_boundary Σ _ _ _ _ _ _ hm).
  pose proof (hA := deep_type_has_type Σ _ _ _ _ hAn).
  pose proof (hB := deep_type_has_type Σ _ _ _ _ hBn).
  pose proof (hwΓ := typing_wf_local hA).
  pose proof (hABs := conversion_retype wfΣ hAB hA).
  (* [B] is also a type of sort [s], and a term normalized twice at one type
     records one sort: the two sorts agree (TO_REVIEW 1.12, note 17) *)
  assert (es : eq_sort Σ  s s').
  { pose proof (hBs := (conv_typing wfΣ _  _ _ _ hABs).2).
    destruct (deep_type_normalization_in (Σ := Σ)
      (deep_normal_soundness Σ _ _ _ _ _ _ hm) hBs) as [nB2 [m2 hm2]].
    exact (proj1 (normal_sort_eqb_spec _ _ _)
      (deep_normal_unique wfΣ hNorm hInj hm2 hm).2.2). }
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}).
  set (U := Sort.super Sort.type0).
  set (P := tProd na s U A (tSort Sort.type0)).
  set (P' := tProd na s' U B (tSort Sort.type0)).
  set (S := Sort.sort_of_product s U).
  set (fn := {| binder_name := nAnon; binder_relevance := relevance_of_sort S |}).
  set (dd := vass fn S P).
  assert (hj : lift_typing typing Σ Γ (j_vass_s na A s)).
  { split; [exact tt|]. exists s. split; [exact hA|]. constructor; split; reflexivity. }
  assert (hwA : wf_local Σ (Γ ,, vass na s A)).
  { apply localenv_cons_abs; assumption. }
  pose proof (hProp := type_Sort Σ (Γ ,, vass na s A) Sort.type0 hwA (wf_sort_type0 Σ)).
  pose proof (hP := type_Prod Σ Γ na A (tSort Sort.type0) s U hj hProp).
  assert (hPP' : convSpec0 typing Σ Γ  P P' (tSort S)).
  { eapply conv_Prod;
      [reflexivity|exact es|exact (typing_wf_sort wfΣ hB)
      |apply eq_sort_refl|exact (wf_sort_super (Σ := Σ) (u := Sort.type0) (wf_sort_type0 Σ))|exact hj|exact hABs|].
    apply conv_Refl. exact hProp. }
  assert (hw : wf_local Σ (Γ ,, dd)).
  { apply localenv_cons_abs; [exact hwΓ|].
    split; [exact tt|]. exists S. split; [exact hP|]. constructor; split; reflexivity. }
  pose proof (hr := nren_weaken (Ξ := [dd]) hw).
  pose proof (htn := certified_derivation_rename hn _ _ hr).
  pose proof (hum := certified_derivation_rename hm _ _ hr).
  pose proof (hAl := certified_derivation_rename hAn _ _ hr).
  pose proof (hBl := certified_derivation_rename hBn _ _ hr).
  pose proof (hcl := nren_conv hr (deep_normal_soundness Σ _ _ _ _ _ _ hn) hc).
  pose proof (hABl := nren_conv hr hA hABs).
  rw -!lift_rename in htn, hum, hAl, hBl, hcl, hABl.
  cbn in htn, hum, hAl, hBl, hcl, hABl.
  rw -!lift_rename in htn, hum, hAl, hBl.
  pose proof (hf := type_Rel Σ (Γ ,, dd) 0 dd hw eq_refl).
  pose proof (hPl := weakening Σ Γ [dd] _ _ wfΣ hw hP).
  pose proof (hPP'l := nren_conv hr hP hPP').
  rw -!lift_rename in hPP'l.
  cbn [lift P P'] in hPP'l, hPl, hf.
  pose proof (hf' := type_Conv Σ (Γ ,, dd) (tRel 0) _ _ S hf
    (conv_typing wfΣ _  _ _ _ hPP'l).2 hPP'l).
  assert (hne0 : deep_neutral Σ (Γ ,, dd) (tRel 0) (nfRel 0) (lift0 1 P) S).
  { eapply dn_neutral_rel with (decl := dd); [reflexivity|apply dn_whne_rel; reflexivity
      |exact hPl|apply normal_sort_eqb_refl]. }
  destruct (inversion_tProd hPl) as [hjl hPropl].
  assert (hPropn : deep_type Σ ((Γ ,, dd) ,, vass na s (lift0 1 A))
    (tSort Sort.type0) (nfSort Sort.type0) U).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hPropl|apply dn_red_refl|apply dn_whnf_sort|].
      apply conv_Refl. exact hPropl.
    - eapply dn_type_sort; [exact hPropl|apply normal_sort_eqb_refl]. }
  destruct (inversion_tProd (conv_typing wfΣ _  _ _ _ hPP'l).2)
    as [hj'l hProp'l].
  assert (hPropn' : deep_type Σ ((Γ ,, dd) ,, vass na s' (lift0 1 B))
    (tSort Sort.type0) (nfSort Sort.type0) U).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hProp'l|apply dn_red_refl|apply dn_whnf_sort|].
      apply conv_Refl. exact hProp'l.
    - eapply dn_type_sort; [exact hProp'l|apply normal_sort_eqb_refl]. }
  assert (hneL : whne Σ (Γ ,, dd)
    (tApp na s U (lift0 1 A) (tSort Sort.type0) (tRel 0) (lift0 1 t))).
  { apply dn_whne_app; [apply dn_whne_rel; reflexivity|reflexivity|reflexivity]. }
  assert (hneR : whne Σ (Γ ,, dd)
    (tApp na s' U (lift0 1 B) (tSort Sort.type0) (tRel 0) (lift0 1 u))).
  { apply dn_whne_app; [apply dn_whne_rel; reflexivity|reflexivity|reflexivity]. }
  assert (hPn : deep_type Σ (Γ ,, dd) (lift0 1 P)
    (nfProd na.(binder_relevance) s U (rename_nf (lift_renaming 1 0) nA)
      (nfSort Sort.type0)) S).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hPl|apply dn_red_refl|apply dn_whnf_prod|].
      apply conv_Refl. exact hPl.
    - eapply dn_type_prod; [exact hPl|apply normal_sort_eqb_refl|exact hAl|exact hPropn]. }
  assert (hL : deep_neutral Σ (Γ ,, dd)
    (tApp na s U (lift0 1 A) (tSort Sort.type0) (tRel 0) (lift0 1 t))
    (nfApp na.(binder_relevance) s U (nfRel 0) (rename_nf (lift_renaming 1 0) nA)
      (nfSort Sort.type0) (rename_nf (lift_renaming 1 0) n)) (tSort Sort.type0) U).
  { pose proof (htl := normal_derivation_typing Σ _ htn). cbn in htl.
    eapply dn_neutral_app with (na' := na) (sA' := s) (sB' := U) (A' := lift0 1 A) (B' := tSort Sort.type0); [exact hneL|reflexivity|exact hjl| |exact hne0
      |exact hAl|exact hPropn|exact htn|apply normal_sort_eqb_refl|exact hPn|exact htn| |].
    - apply conv_Refl. exact hPl.
    - exact (type_App Σ (Γ ,, dd) (tRel 0) na (lift0 1 A) (tSort Sort.type0) s U
        (lift0 1 t) hjl hPropl hf htl).
    - exact (type_Sort Σ (Γ ,, dd) Sort.type0 hw (wf_sort_type0 Σ)). }
  assert (hR : deep_neutral Σ (Γ ,, dd)
    (tApp na s' U (lift0 1 B) (tSort Sort.type0) (tRel 0) (lift0 1 u))
    (nfApp na.(binder_relevance) s' U (nfRel 0) (rename_nf (lift_renaming 1 0) nB)
      (nfSort Sort.type0) (rename_nf (lift_renaming 1 0) m)) (tSort Sort.type0) U).
  { pose proof (hul := normal_derivation_typing Σ _ hum). cbn in hul.
    pose proof (hAlT := deep_type_has_type Σ _ _ _ _ hAl).
    (* the head's type is [P], so the argument is also normalized at its
       domain [A], a fresh certificate *)
    assert (huA : typing Σ (Γ ,, dd) (lift0 1 u) (lift0 1 A)).
    { eapply type_Conv; [exact hul|exact hAlT|]. apply conv_Sym.
      exact (conversion_retype wfΣ hABl hAlT). }
    destruct (deep_type_normalization_in (Σ := Σ) huA hAlT) as [nA' [narg' hua]].
    eapply dn_neutral_app with (na' := na) (sA' := s) (sB' := U) (A' := lift0 1 A) (B' := tSort Sort.type0); [exact hneR|reflexivity|exact hj'l| |exact hne0
      |exact hBl|exact hPropn'|exact hum| |exact hPn|exact hua| |].
    3:{ exact (type_App Σ (Γ ,, dd) (tRel 0) na (lift0 1 B) (tSort Sort.type0) s' U
        (lift0 1 u) hj'l hProp'l hf' hul). }
    3:{ exact (type_Sort Σ (Γ ,, dd) Sort.type0 hw (wf_sort_type0 Σ)). }
    - apply conv_Sym. eapply (conversion_retype wfΣ); [apply conv_Sym; exact hPP'l|].
      exact (type_Prod Σ (Γ ,, dd) na (lift0 1 B) (tSort Sort.type0) s' U hj'l hProp'l).
    - apply normal_sort_eqb_spec. apply compare_sort_product'; [exact es|apply eq_sort_refl]. }
  assert (hobs : convSpec0 typing Σ (Γ ,, dd)
    (tApp na s U (lift0 1 A) (tSort Sort.type0) (tRel 0) (lift0 1 t))
    (tApp na s' U (lift0 1 B) (tSort Sort.type0) (tRel 0) (lift0 1 u)) (tSort Sort.type0)).
  { eapply conv_App;
      [reflexivity|exact es|exact (typing_wf_sort wfΣ hB)
      |apply eq_sort_refl|exact (wf_sort_super (Σ := Σ) (u := Sort.type0) (wf_sort_type0 Σ))|exact hjl|exact hABl| | |exact hcl].
    - apply conv_Refl. exact hPropl.
    - apply conv_Refl. exact hf. }
  assert (hU : isSortRel U Relevant) by reflexivity.
  pose proof (ee := happ (Γ ,, dd)
    (tApp na s U (lift0 1 A) (tSort Sort.type0) (tRel 0) (lift0 1 t))
    (tApp na s' U (lift0 1 B) (tSort Sort.type0) (tRel 0) (lift0 1 u))
    _ _ _ _ _ _ _ eq_refl eq_refl hneL hneR hobs hL hR hU hU).
  cbn [normal_form_eqb] in ee.
  move/andP: ee => [_ ee].
  rw rename_nf_eqb in ee; [apply lift_renaming_injective|exact ee].
Qed.
(** General completeness follows directly from neutral observation. *)
Theorem deep_normal_comparison_complete : @DeepNormalComparisonComplete cf gc Σ.
Proof.
  intros Γ t u A n m nA mA s s' hn hm hc.
  eapply comparison_complete_observe; [|exact hc|exact hn|exact hm].
  apply conv_Refl. exact (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
Qed.

Lemma type_comparison_complete_of_conversion {Γ A B r} :
  convSpec0 typing Σ Γ  A B (tSort r) ->
  @TypeComparisonCompleteAt cf gc Σ Γ A B.
Proof.
  intro hc. destruct (conv_typing wfΣ Γ  A B _ hc) as [hA hB].
  eapply type_comparison_complete_at; [exact wfΣ|exact hNorm|exact hInj
    |exact hA|exact hB|].
  intros n m nA mA s s' hn hm.
  exact (deep_normal_comparison_complete _ _ _ _ _ _ _ _ _ _ hn hm hc).
Qed.


End NeutralObservationCompleteness.

Section AnnotationInvariance.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).
Context (happ : CertifiedNeutralAppComparison Σ).

End AnnotationInvariance.

End AbstractPositivity.

Set Default Goal Selector "!".

Ltac step_absurd :=
  exfalso;
  match goal with
  | H : certified_derivation _ (nj_step _ (mkApps (tCoFix _ _) _) _) |- _ =>
      exact (step_not_mkApps_cofix _ _ _ _ _ H)
  | H : certified_derivation _ (nj_step _ _ _) |- _ =>
      pose proof (step_not_value_former _ _ _ H) as hvf; discriminate hvf
  end.

Ltac relevance_clash_det :=
  exfalso;
  match goal with
  | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
    D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      exact (relevance_absurd Hd (ic_declared D) Hr (ic_relevance D))
  end.
