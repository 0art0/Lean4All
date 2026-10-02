(* Distributed under the terms of the MIT license. *)
(** Completeness of the deep comparison: the converse of
    [deep_normal_comparison_sound].

    Where this stands.  [comparison_complete_all] below closes sixteen of the
    twenty-eight cases of [convSpec0_ind_all], namely every REDUCTION rule,
    the structural rules, sorts, proof irrelevance, products given
    [DeepTypeVassMove], and the change of type given [DeepNormalRetype].  The
    twelve that remain are parameters, and they are exactly the CONGRUENCES:
    [Xind], [Xconstruct], [Xconst], [Xapp], [Xlambda], [Xletin], [Xcase],
    [Xproj], [Xfix], [Xcofix], [Xetafun], [Xetarecord].

    They are not twelve separate problems.  Three facts about normalization
    derivations are missing, and each congruence waits on one of them.

    - Transport across a CONTEXT extension.  A binding congruence compares two
      bodies under two declarations, and the normalization of a body reduces
      under the binder, so the reduction of the head has to be weakened along
      [lift0 1].  That is what [Xlambda], [Xletin], [Xfix], [Xcofix] and
      [Xetafun] wait on, and it is also what [DeepTypeVassMove] is.  For
      [Xetafun] the rest is already here: [complete_function_eta_whnf] closes
      the case once both sides are in weak-head normal form, and what is left
      is to push the head's reduction under the application.  The live tree
      has no renaming or weakening lemma for [certified_derivation] at all;
      [Legacy/Conversion/PCUICNormalRename.v] has one for the retired
      relation, including invariance of [normal_form_eqb] under an injective
      renaming, which is the part the irrelevant-iota rule needs.

    - Invariance under a change of UNIVERSE INSTANCE that
      [cmp_universe_instance] relates.  [Xconst] has no induction hypothesis
      at all: at a constant without a body both sides are neutral and the
      rule's premise is the whole of it, but at a constant WITH one the two
      sides unfold to the same body at two instances, and nothing here says
      their normal forms agree.  [Xind] and [Xconstruct] need it for their two
      telescopes.

    - Argument WALKS.  [Xind], [Xconstruct], [Xproj] and [Xcase] compare two
      [nj_args] walks over telescopes instantiated by their own arguments, so
      the right side's derivations have to be moved to the left side's types.
      [DeepNormalRetype] does that at each position, given the conversion
      between the two types, which the walk's own premises supply. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICConversionChain
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICClosedTyp PCUICIrrelevantFields PCUICOnFreeVars.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound.
From Stdlib Require Import ssreflect ssrbool.

(** These existing proofs concern the typing-certified relation.
    Computational normalization is defined independently in [PCUICDeepNormal]. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Values do not step

    Every case of the determinism analysis below needs to know that a
    contraction rule and a congruence rule cannot both apply, and each time
    the reason is the same: the congruence asks a subterm to step, and the
    subterm the contraction matched on is a value.  This says it once. *)
Definition value_former (t : term) : bool :=
  match t with
  | tLambda _ _ _ _ _ _ | tConstruct _ _ _ _ | tSort _
  | tProd _ _ _ _ _ | tInd _ _ _ | tCoFix _ _ => true
  | _ => false
  end.

(** A constructor application is a value: in this syntax a constructor is
    fully applied, so [isConstruct_app] tests the node itself. *)
Lemma isConstruct_app_value_former t :
  isConstruct_app t = true -> value_former t = true.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma value_former_head t : value_former t = true -> head t = t.
Proof. destruct t; try discriminate; reflexivity. Qed.

(** A fixed point applied to a spine is never one, whatever the spine: its
    head is the block, and a value former is its own head. *)
Lemma value_former_mkApps_fix mfix idx args :
  value_former (mkApps (tFix mfix idx) args) = false.
Proof.
  destruct (value_former (mkApps (tFix mfix idx) args)) eqn:e;
    [exfalso|reflexivity].
  pose proof (value_former_head _ e) as eh.
  rw head_mkApps in eh. cbn in eh.
  rw -eh in e. discriminate e.
Qed.

(** A node whose head is a fixpoint or a cofixpoint block is not one of the
    nodes the other rules match on, and with a nonempty spine that cannot be
    read off the node's own constructor, so the two HEADS are compared. *)
Ltac head_absurd :=
  match goal with
  | H : _ = mkApps (tFix _ _) _ |- _ => apply (f_equal head) in H
  | H : mkApps (tFix _ _) _ = _ |- _ => apply (f_equal head) in H
  | H : _ = mkApps (tCoFix _ _) _ |- _ => apply (f_equal head) in H
  | H : mkApps (tCoFix _ _) _ = _ |- _ => apply (f_equal head) in H
  end;
  match goal with
  | H : head _ = head _ |- _ => rw ?head_mkApps in H; cbn in H; discriminate H
  end.

Section StepValues.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

(** The same for a cofixpoint applied to a spine, which the two case and
    projection unfoldings match their scrutinee against.  It cannot be read
    off the term's own constructor, since with a nonempty spine the term IS
    an application, so it is read off the HEAD, and the application rule is
    the one case that needs the induction hypothesis. *)
Definition head_cofix (t : term) : bool :=
  match head t with tCoFix _ _ => true | _ => false end.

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

(** A weak-head neutral satisfies the same two facts as a term that steps,
    and they are needed for the same reason: to tell a contraction apart
    from the rule that left the term stuck. *)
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

(** * A fixpoint block applied to a spine steps one way only

    This is the one overlap that the value argument does not settle.  Nothing
    stops [dn_step_app] from stepping the function of a fixpoint application,
    so a fix redex with a nonempty spine steps BOTH by contracting the whole
    spine and by contracting the shorter one and reapplying the last
    argument.  The two reducts do agree, but only through
    [mkApps f (l ++ [x]) = mkApp x (mkApps f l)], so this is a computation
    and not a discrimination.

    The same induction yields the fact that makes the recursion terminate:
    a fixpoint application steps only once its recursive argument is there,
    so the spine is always longer than [narg]. *)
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

(** The companion statement for the OTHER fixpoint rule.  Stepping the
    recursive argument overlaps with [dn_step_app] the same way, and this
    time the two derivations really do contract the same redex at different
    spine lengths, so again the reducts have to be computed and not told
    apart.  Uniqueness of the inner step is taken as a hypothesis: in the
    determinism proof below it is exactly the induction hypothesis. *)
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
    destruct suffix' as [|y suf] using rev_ind; [|clear IHsuf].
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


(** Which of the two fixpoint rules a step of a fix application used.  The
    application congruence hides the rule one spine down, so the premises
    that tell the two apart have to be propagated out of it; this is what
    lets a stuck fixpoint be told apart from a reducible one. *)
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

Section Complete.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The two inputs completeness is conditional on, taken here so that they
    stand in the type of everything proved below.

    Normalization is needed at [cumul_Trans] alone: the rule carries only
    [is_closed_context] beside its two conversions, so the term in the middle
    occurs only as a term, and the induction hypothesis for the left half
    asks for a normal form of it that nothing else supplies.

    Property 1 is needed wherever two forms could differ at the head.  The
    eta side conditions on [dn_normal_neutral] already forbid a neutral at a
    product or at a record type, so the term level is largely covered; what
    is not is the TYPE level, where a sort has to be told from a product and
    from an inductive, and that is exactly type-constructor agreement. *)
Context (hNorm : DeepNormalizationIn Σ).
Context (hInj : Property1 Σ).

(** The goal.  Both normalizations are HYPOTHESES, so nothing here asserts
    that normal forms exist; what it asserts is that the comparison the
    algorithm runs cannot answer no to a conversion.  With
    [deep_normal_comparison_sound] this makes [normal_form_eqb] decide
    conversion on terms that normalize. *)
Definition DeepNormalComparisonComplete : Type :=
  forall Γ t u A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    cumulSpec0 typing Σ Γ Conv t u A ->
    normal_form_eqb Σ n m = true.

(** * Two facts the induction rests on, PROVED here and not assumed

    The first is that a weak-head step is deterministic.  Every reduction
    rule of the conversion contracts a redex, and the normalization of that
    redex begins by contracting it too, so the two meet as soon as the two
    contractions agree. *)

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

(** An [irrelevant_case_data] is not a proposition, but the four components
    the record derives everything from are a function of the node:
    [declared_inductive_inj] identifies the two declarations, and the
    one-constructor and one-branch conditions then pin the constructor and
    the branch.  Only the sort escapes, and that would need unicity of
    typing. *)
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

(** Inducting on the first derivation settles the two fixpoint rules
    outright, by the two lemmas of the previous section.  Inverting the
    second derivation in the remaining cases leaves, after
    [step_not_value_former] and [step_not_mkApps_cofix] have run, one rule
    against itself, where a lookup decides the reduct, and the relevant case
    rules against the irrelevant one, told apart by [ind_relevance] once
    [declared_inductive_inj] has identified the two declarations, which is
    where [wf] enters. *)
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

(** Two cofixpoint unfoldings of one scrutinee: align the spines, and the
    two [unfold_cofix] equations then agree. *)
Ltac cofix_spine_inj :=
  match goal with
  | H : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
      apply mkApps_notApp_inj in H as [he <-]; [| reflexivity | reflexivity];
      noconf he
  end.

Definition step_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => forall v, whred1 Σ Γ t v -> u = v
  | _ => unit
  end.

Lemma normal_derivation_step_unique j (h : certified_derivation Σ j) :
  step_unique_property j.
Proof.
  induction h; cbn [step_unique_property] in *; try exact tt.
  all: intros v hv.
  (* the two fixpoint rules read their reduct off the SECOND derivation and
     need no inversion at all *)
  10:{ symmetry.
       exact (snd (normal_derivation_step_fix _ hv _ _ _ _ _ eq_refl e) e0). }
  10:{ symmetry.
       exact (normal_derivation_step_fix_arg _ hv _ _ _ _ _ _ _ _
                eq_refl e e0 h (fun w hw => eq_sym (IHh w hw))). }
  all: depelim hv.
  all: try reflexivity.
  all: try head_absurd.
  all: try step_absurd.
  all: try relevance_clash.
  (* one rule against itself: a lookup, or the induction hypothesis, decides
     the reduct *)
  all: try (now f_equal; congruence).
  all: try (now f_equal; eauto).
  all: try (now apply ic_reduct_unique).
  all: try (now cofix_spine_inj; f_equal; congruence).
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
    destruct suffix as [|y suf] using rev_ind; [|clear IHsuf].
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
      rw (IHh _ hshort) app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

Lemma weak_head_step_unique Γ t u v :
  whred1 Σ Γ t u -> whred1 Σ Γ t v -> u = v.
Proof. intro h. exact (normal_derivation_step_unique _ h v). Qed.

(** * Weak-head reduction to a normal form is deterministic

    The second fact.  It is stated over the assumption that a weak-head
    normal form does not step, because that assumption is not available
    yet: it is proved only by the induction of the next section, which in
    turn uses this lemma.  On a value former the assumption is already
    discharged by [step_not_value_former], so what it really asks about is
    a neutral. *)
Definition whne_no_step : Type :=
  forall Γ t u, whne Σ Γ t -> whred1 Σ Γ t u -> False.

Definition whnf_no_step : Type :=
  forall Γ t u, whnf Σ Γ t -> whred1 Σ Γ t u -> False.

Lemma whnf_no_step_of_whne : whne_no_step -> whnf_no_step.
Proof.
  intros hne Γ t u h hs. depelim h; [now eapply hne|..].
  all: pose proof (step_not_value_former _ _ _ hs) as hv; discriminate hv.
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
    + rw (weak_head_step_unique _ _ _ _ h1 hx1) in IHh2.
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

(** A local form of reduction determinism is needed by the simultaneous
    uniqueness induction.  That induction knows that its particular two
    endpoints cannot step, before it has established [whnf_no_step] for every
    derivation. *)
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
    + rw (weak_head_step_unique _ _ _ _ h1 hv1) in IHh2.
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


(** * Two sorts of one type agree

    [typing_unique] joins any two types of a term by a chain of conversion
    steps, so the sorts one type can be given are joined by a chain whose
    endpoints are sorts.  Reading a sort comparison off such a chain is what
    follows, and it uses both inputs: normalization exposes a weak-head
    normal form at each intermediate point, and Property 1 says that a
    weak-head normal type convertible to a sort IS a sort.

    The obstacle is that successive steps of a chain carry different sort
    indices, and two conversions at different indices do not compose.  What
    makes them compose is that the two indices are two TYPES OF ONE TERM, so
    unicity of typing joins them as well, one level up. *)
Lemma retype_conv_at_sorts {Γ X r s} :
  typing Σ Γ X (tSort r) -> typing Σ Γ X (tSort s) ->
  forall pb t u, cumulSpec0 typing Σ Γ pb t u (tSort r) ->
    cumulSpec0 typing Σ Γ pb t u (tSort s).
Proof.
  intros h h' pb t u hc.
  exact (conversion_along_cumul_path Γ pb t u _ _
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

(** The weak-head normal form of a type, with the conversion to it read at
    the sort the type was normalized at.  Normalization is stated for a term
    at a type, so a type is normalized as a term at its sort, and the sort
    of a sort is never [sProp], which is what rules out the proof rule. *)
Lemma type_whnf_at {Γ A s} (hA : typing Σ Γ A (tSort s)) :
  ∑ A', whnf Σ Γ A' *
        cumulSpec0 typing Σ Γ Conv A A' (tSort s).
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
  cumulSpec0 typing Σ Γ Conv (tSort s0) X (tSort r) ->
  ∑ sx, (X = tSort sx) * compare_sort Σ Conv s0 sx.
Proof.
  intros hw hc.
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hc) as [h0 hX].
  pose proof (hInj Γ Conv (tSort s0) X r r r
    (dn_whnf_sort Σ Γ s0) hw h0 hX hc) as ag.
  depelim ag.
  - (* the sort case is the only one a sort on the left allows *)
    exists s'. split; [reflexivity|exact c].
  - exfalso. pose proof (whne_not_value_former _ _ w) as hv. discriminate hv.
Qed.

(** The invariant carried along a chain: the point is convertible to a sort
    that compares with the one the chain started from. *)
Definition sort_reach Γ (s0 : sort) (X : term) : Type :=
  ∑ sx r, (typing Σ Γ X (tSort r)
           * cumulSpec0 typing Σ Γ Conv X (tSort sx) (tSort r))
          * compare_sort Σ Conv s0 sx.

Lemma sort_reach_step {Γ s0 X Y} :
  sort_reach Γ s0 X -> cstep Σ Γ X Y -> sort_reach Γ s0 Y.
Proof.
  intros (sx & r & (hXr & hXs) & c0) [s hst].
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hst) as [hXsort hYsort].
  (* move the invariant's conversion to the index this step uses *)
  pose proof (retype_conv_at_sorts hXr hXsort Conv _ _ hXs) as hXs'.
  destruct (type_whnf_at hYsort) as [Y' [hwY' hYY']].
  pose proof (typing_closed_context hXsort) as hcl.
  assert (hc : cumulSpec0 typing Σ Γ Conv (tSort sx) Y' (tSort s)).
  { exact (cumul_Trans typing Σ Γ Conv (tSort sx) Y Y' (tSort s) hcl
      (cumul_Trans typing Σ Γ Conv (tSort sx) X Y (tSort s) hcl
        (cumul_Sym typing Σ Γ Conv X (tSort sx) (tSort s) hXs') hst)
      hYY'). }
  destruct (whnf_conv_sort hwY' hc) as [sy [-> csy]].
  exists sy, s. split; [split|].
  - exact hYsort.
  - exact hYY'.
  - etransitivity; eassumption.
Qed.

Lemma chain_sort_reach {Γ s0 X Z} :
  sort_reach Γ s0 X -> Chain Σ Γ X Z -> sort_reach Γ s0 Z.
Proof.
  intros hr ch. induction ch as [X|X Y Z st ch IH] in hr |- *.
  - exact hr.
  - exact (IH (sort_reach_step hr st)).
Qed.

(** Hence the endpoints of a chain between sorts compare. *)
Theorem chain_sorts {Γ s0 S} :
  Chain Σ Γ (tSort s0) (tSort S) -> compare_sort Σ Conv s0 S.
Proof.
  intro ch. depelim ch; [reflexivity|].
  (* the first step gives the invariant, the rest transports it *)
  destruct c as [s hst].
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hst) as [h0 hY].
  destruct (type_whnf_at hY) as [Y' [hwY' hYY']].
  assert (hc : cumulSpec0 typing Σ Γ Conv (tSort s0) Y' (tSort s)).
  { exact (cumul_Trans typing Σ Γ Conv (tSort s0) Y Y' (tSort s)
      (typing_closed_context h0) hst hYY'). }
  destruct (whnf_conv_sort hwY' hc) as [sy [-> csy]].
  assert (hr : sort_reach Γ s0 Y).
  { exists sy, s. split; [split|exact csy].
    - exact hY.
    - exact hYY'. }
  destruct (chain_sort_reach hr ch) as (sx & r & (hSr & hSx) & c0).
  (* at the far end the point IS a sort, so one last use of Property 1 *)
  destruct (whnf_conv_sort (dn_whnf_sort Σ Γ sx) hSx) as [s' [e cS]].
  noconf e. etransitivity; [exact c0|]. symmetry. exact cS.
Qed.

(** What the induction on normal derivations needs: a type has at most one
    sort.  Unicity of typing supplies the chain, and the theorem above reads
    the comparison off it. *)
Theorem sort_of_type_unique {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
  compare_sort Σ Conv s s'.
Proof.
  intros h h'. exact (chain_sorts (typing_unique wfΣ Γ A _ _ h h')).
Qed.


(** The two forms sort uniqueness is used in.  Each is what separates one
    pair of rules that would otherwise both apply to the same term. *)
Lemma compare_sort_relevance pb s s' :
  compare_sort Σ pb s s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. destruct pb, s, s'; cbn; try now idtac. Qed.

Lemma compare_sort_is_prop pb s s' :
  compare_sort Σ pb s s' -> Sort.is_prop s = Sort.is_prop s'.
Proof. destruct pb, s, s'; cbn; try now idtac. Qed.

(** A term whose type lives in [sProp] is read as a proof and one whose type
    does not is read through its head, so [dn_normal_proof] and
    [dn_normal_red] never both apply. *)
Lemma sort_is_prop_unique {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
  Sort.is_prop s = Sort.is_prop s'.
Proof.
  intros h h'. exact (compare_sort_is_prop _ _ _ (sort_of_type_unique h h')).
Qed.

(** A fixpoint contracts at a relevant recursive argument and is stuck at an
    irrelevant one, so [dn_fix] and [dn_whne_fix_irrel] never both apply. *)
Lemma relevance_not_irrelevance {Γ A} :
  is_relevant typing Σ Γ A -> is_irrelevant typing Σ Γ A -> False.
Proof.
  intros [s [hs hr]] [s' [hs' hr']].
  pose proof (compare_sort_relevance _ _ _ (sort_of_type_unique hs hs')) as e.
  congruence.
Qed.



(** Along a chain, consecutive steps share their middle point, so the sorts
    the steps are indexed by all compare; hence the sorts of the two ends
    compare, even though the ends are not sorts themselves. *)
Lemma chain_sort_indices {Γ A B s s'} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  compare_sort Σ Conv s s'.
Proof.
  intro ch. induction ch as [A|A X B [r st] ch IH] in s, s' |- *; intros hA hB.
  - exact (sort_of_type_unique hA hB).
  - destruct (cumul_typing wfΣ Γ Conv _ _ _ st) as [hAr hXr].
    etransitivity; [exact (sort_of_type_unique hA hAr)|].
    exact (IH _ _ hXr hB).
Qed.

(** Relevance is therefore a property of a TERM and not of the type it is
    read at, which is the form the fixpoint rules need: [dn_fix] fixes the
    recursive argument's type as relevant and [dn_whne_fix_irrel] fixes it
    as irrelevant, but the two rules need not name the same type. *)
Lemma term_relevance_unique {Γ t A B} :
  typing Σ Γ t A -> typing Σ Γ t B ->
  is_relevant typing Σ Γ A -> is_irrelevant typing Σ Γ B -> False.
Proof.
  intros ht ht' [s [hs hr]] [s' [hs' hr']].
  pose proof (chain_sort_indices (typing_unique wfΣ Γ t A B ht ht') hs hs') as c.
  pose proof (compare_sort_relevance _ _ _ c) as e. congruence.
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
  normal_form_eqb Σ nl nr = normal_form_eqb Σ nl' nr'.
Proof.
  intros luniq runiq hl' hr'.
  rw (ic_context_unique d' d) (ic_left_unique d' d) in hl'.
  rw (ic_context_unique d' d) (ic_right_unique d' d) in hr'.
  exact (normal_form_eqb_compat _ _ _ _ _
    (luniq _ _ hl') (runiq _ _ hr')).
Qed.

Definition IrrelevantCaseGuardConsistent : Type :=
  forall Γ ci p c brs
    (d d' : irrelevant_case_data Σ Γ ci p c brs) nl nr nl' nr',
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    deep_type Σ (ic_context d') (ic_left d') nl' d'.(ic_sort) ->
    deep_type Σ (ic_context d') (ic_right d') nr' d'.(ic_sort) ->
    normal_form_eqb Σ nl nr = normal_form_eqb Σ nl' nr'.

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
  normal_form_eqb Σ nl nr = true ->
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
  normal_form_eqb Σ nl nr = true ->
  whnf Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros luniq runiq eguard hw. depelim hw.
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
  normal_form_eqb Σ nl nr = false ->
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
  intros hd hr hw. depelim hw.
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
  intro hw. depelim hw. depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try head_absurd.
Qed.

Lemma cofix_projection_not_whnf Γ p u pars s mfix idx args :
  whnf Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) -> False.
Proof.
  intro hw. depelim hw. depelim hw.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try head_absurd.
Qed.

Lemma relevant_cofix_case_not_whnf
    Γ ci p mfix idx args brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  whnf Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) -> False.
Proof.
  intros hd hr hw. depelim hw. depelim hw.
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
  intros hd hr hc hw. depelim hw. depelim hw.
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
  intros hc hw. depelim hw. depelim hw.
  all: try (exact (hc (dn_whnf_ne Σ Γ c hw))).
  all: try head_absurd.
Qed.

Lemma beta_not_whnf Γ na sa sb A B na' sa' sb' A' B' b a :
  whnf Σ Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a) -> False.
Proof.
  intro hw. depelim hw. depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try head_absurd.
Qed.

Lemma zeta_not_whnf Γ na sb b B t T :
  whnf Σ Γ (tLetIn na sb b B t T) -> False.
Proof.
  intro hw. depelim hw. depelim hw.
  all: try head_absurd.
Qed.

Lemma application_whnf_function Γ na sa sb A B f a :
  whnf Σ Γ (tApp na sa sb A B f a) -> whnf Σ Γ f.
Proof.
  intro hw. depelim hw. depelim hw.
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
  intros hd hb hw. depelim hw. depelim hw.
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
  (* the three fixpoint neutrals are settled BEFORE the inversion, because
     the application congruence hides the fixpoint rule one spine down and
     carries none of its premises *)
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
  all: depelim hu.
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

(** A term has at most one deep normal form, up to the comparison.  Needed
    at [cumul_Refl], where the two derivations normalize the same term, and
    at every congruence, where a component's two normalizations are not the
    ones the induction picked.  The choices a normalization makes are the
    reduction it begins with, which [weak_head_step_unique] pins down, and
    the sort and type form it is read at, which unicity of typing pins
    down. *)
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
  cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
  rw (huniq _ _ _ _ _ _ h1 h'1) (huniq _ _ _ _ _ _ h2 h'2).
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
    rw !eqb_refl !normal_sort_eqb_refl.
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
    rw !eqb_refl !normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h1 hm1)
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
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
  destruct (declared_inductive_inj dg dg0) as [<- <-].
  cbn [normal_form_eqb]. rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
  exact (hargs _ _ _ _ _ h h').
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
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw efn
     (htype _ _ _ _ _ _ hA hA')
     (htype _ _ _ _ _ _ hB hB')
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
  - exact IHh1.
Qed.

Lemma neutral_app_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ na sa sb A B f a n m X Y sx sy :
  isFixApp f = false ->
  (* The head is neutral at the type ITS OWN head declares, which the two
     derivations need not agree on, so the hypothesis quantifies both. *)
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
    + cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
      rw (IHh1 _ _ hm1) (IHh2 _ _ hm2). reflexivity.
    + exfalso. pose proof (whne_not_value_former _ _ hm1) as hv.
      discriminate hv.
  - intros m s' hm. exact (type_whnf_ind_unique
      (args_unique_of_term_unique hterm) _ _ _ _ _ _ _ _
      (dn_type_ind Σ Γ i u args mdecl idecl S nargs d t e h) hm).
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
    + exact (hneutral _ _ _ _ _ _ _ _ h2 hm2).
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
  - (* The two walks consume the SAME annotation, since they consume the same
       list, and nothing re-indexes a spine's incoming type, so the other walk
       takes the same rule at this step. *)
    intros U m Y hm. depelim hm.
    cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h2 hm1) (htype _ _ _ _ _ _ h3 hm2)
       (hterm _ _ _ _ _ _ _ _ _ h4 hm3) (IHh4 _ _ _ hm4).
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
    as (mf & decl & ar & T & he & hdecl & ht & hg & hty & hbody & hw & hdefs & hargs).
  destruct (normal_derivation_neutral_fix_inv h')
    as (mf' & decl' & ar' & T' & he' & hdecl' & ht' & hg' & hty' & hbody' & hw' & hdefs' & hargs').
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

Lemma normal_derivation_neutral_case_form j (h : certified_derivation Σ j) :
    neutral_case_form_property j.
Proof.
  induction h; cbn [neutral_case_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - exists nparams, nctx, nret, nbs, nc, nfNil. reflexivity.
  - exists nparams, nctx, nret, nbs, nc, (nfCons nl (nfCons nr nfNil)).
    reflexivity.
  - exists nparams, nctx, nret, nfNil, nc, nfNil. reflexivity.
  - exact IHh1.
Qed.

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
    as (ci0 & p0 & c0 & brs0 & md0 & id0 & si0 & sI0 & nI0 & Tc0 & nTc0 &
        he0 & _ & _ & _ & _ & _ & hd0 & _ & _ & _ & _ &
        hargs0 & hctx0 & hret0 & hbr0 & hc0 & _ & _ & _).
  destruct (normal_derivation_neutral_case_inv wfΣ hd hr h')
    as (ci1 & p1 & c1 & brs1 & md1 & id1 & si1 & sI1 & nI1 & Tc1 & nTc1 &
        he1 & _ & _ & _ & _ & _ & hd1 & _ & _ & _ & _ &
        hargs1 & hctx1 & hret1 & hbr1 & hc1 & _ & _ & _).
  noconf he0. noconf he1.
  pose proof hd0 as hdg0. pose proof hd1 as hdg1.
  unshelve eapply declared_inductive_to_gen in hdg0, hdg1; tea.
  destruct (declared_inductive_inj hdg0 hdg1) as [<- <-].
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hargs0 hargs1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hctx0 hctx1)
     (htype _ _ _ _ _ _ hret0 hret1)
     (branches_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ _ hbr0 hbr1)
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
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & he0 & _ & _ & _ & _ & _ &
        hd0 & _ & _ & _ & _ & hargs0 & hctx0 & hret0 & hc0).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hr h')
    as (ci1 & p1 & c1 & md1 & id1 & nI1 & he1 & _ & _ & _ & _ & _ &
        hd1 & _ & _ & _ & _ & hargs1 & hctx1 & hret1 & hc1).
  noconf he0. noconf he1.
  destruct hc0 as [hreturn0 hnormal0].
  destruct hc1 as [hreturn1 hnormal1].
  pose proof hd0 as hdg0. pose proof hd1 as hdg1.
  unshelve eapply declared_inductive_to_gen in hdg0, hdg1; tea.
  destruct (declared_inductive_inj hdg0 hdg1) as [<- <-].
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hctx0 hctx1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hret0 hret1)
     (htype _ _ _ _ _ _ hreturn0 hreturn1)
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
    as (ci0 & p0 & c0 & brs0 & d0 & nI0 & he0 & _ & _ & _ & _ & _ &
        hleft0 & hright0 & _ & _ & hargs0 & hctx0 & hret0 & hbr0 & hc0).
  destruct (normal_derivation_neutral_case_irrel_inv h')
    as (ci1 & p1 & c1 & brs1 & d1 & nI1 & he1 & _ & _ & _ & _ & _ &
        hleft1 & hright1 & _ & _ & hargs1 & hctx1 & hret1 & hbr1 & hc1).
  noconf he0. noconf he1.
  destruct (ic_components_unique d0 d1) as [[[emd eid] ecd] ebr].
  rw emd eid in hargs1.
  rw emd eid in hctx1.
  rw emd eid in hret1.
  rw emd eid ecd ebr in hbr1.
  rw -(ic_context_unique d0 d1) -(ic_left_unique d0 d1) in hleft1.
  rw -(ic_context_unique d0 d1) -(ic_right_unique d0 d1) in hright1.
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hargs0 hargs1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hctx0 hctx1)
     (htype _ _ _ _ _ _ hret0 hret1)
     (branches_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ _ hbr0 hbr1)
     (hterm _ _ _ _ _ _ _ _ _ hc0 hc1)
     (htype _ _ _ _ _ _ hleft0 hleft1)
     (htype _ _ _ _ _ _ hright0 hright1).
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
Proof using wfΣ.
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

Lemma normal_derivation_type_whnf {j} (h : certified_derivation Σ j) :
  type_whnf_property j.
Proof.
  induction h; cbn [type_whnf_property] in *; try exact tt.
  - apply dn_whnf_sort.
  - apply dn_whnf_prod.
  - apply dn_whnf_ind.
  - now apply dn_whnf_ne.
Qed.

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
  cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
  rw (htype _ _ _ _ _ _ h2 h'2) (htype _ _ _ _ _ _ h3 h'3).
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
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
  destruct (declared_inductive_inj dg dg0) as [<- <-].
  cbn [normal_form_eqb]. rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
  exact (hargs _ _ _ _ _ h2 h'2).
Qed.

Lemma normal_whnf_function_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ f na sA sB A B n m nA mA s s' :
  deep_normal_whnf Σ Γ f n (tProd na sA sB A B) nA s ->
  deep_normal_whnf Σ Γ f m (tProd na sA sB A B) mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
  cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
  rw (htype _ _ _ _ _ _ h1 h'1)
     (htype _ _ _ _ _ _ h2 h'2)
     (hterm _ _ _ _ _ _ _ _ _ h3 h'3).
  reflexivity.
Qed.

Lemma normal_whnf_construct_unique (hargs : ArgsNormalUnique)
    Γ i k u args ind v params n m nI mI s s' :
  deep_normal_whnf Σ Γ (tConstruct i k u args) n
    (tInd ind v params) nI s ->
  deep_normal_whnf Σ Γ (tConstruct i k u args) m
    (tInd ind v params) mI s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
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
  all: try (exfalso;
    pose proof (declared_constructor_inductive' d) as dg;
    pose proof (declared_constructor_inductive' d0) as dg0;
    unshelve eapply declared_inductive_to_gen in dg, dg0; tea;
    destruct (declared_inductive_inj dg dg0) as [_ ->];
    congruence).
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
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  deep_normal_whnf Σ Γ t m A mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hn hp he hm. depelim hm; try contradiction.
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
  - eapply normal_whnf_construct_unique;
      [exact (args_unique_of_term_unique hterm)|
       eapply dn_normal_construct; eassumption|exact hc].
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

(** Getting there goes through "a weak-head normal form does not step", and
    that statement is NOT a corollary of determinism: it has to be proved
    together with uniqueness, in one induction over [certified_derivation].

    The reason is a single pair of rules.  [dn_whne_case_irrel] leaves an
    irrelevant case stuck because the two sides of its branch comparison
    have normal forms that [normal_form_eqb] separates, and [dn_iota_irrel]
    contracts the same node because they have normal forms it identifies.
    Ruling that out means knowing that [ic_left] and [ic_right] have ONE
    normal form up to the comparison, which is uniqueness at a subterm.
    [ic_left_unique] and [ic_right_unique] supply the other half, that the
    two rules are comparing the same two terms, and
    [normal_form_eqb_compat] then turns the two verdicts into one. *)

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

Lemma whred_prefix {Γ t u v} :
  whred Σ Γ t u -> whred Σ Γ t v ->
  whred Σ Γ u v + whred Σ Γ v u.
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

Lemma whred_joinable_refl {Γ A} : whred_joinable Γ A A.
Proof. exists A. split; apply dn_red_refl. Qed.

Lemma whred_joinable_sym {Γ A B} :
  whred_joinable Γ A B -> whred_joinable Γ B A.
Proof. intros [C [h1 h2]]. exists C. split; assumption. Qed.

Lemma whred_joinable_red_l {Γ A A' B} :
  whred Σ Γ A A' -> whred_joinable Γ A B ->
  whred_joinable Γ A' B.
Proof.
  intros r [C [h1 h2]]. destruct (whred_prefix r h1) as [h|h].
  - exists C. split; assumption.
  - exists A'. split; [apply dn_red_refl|exact (whred_trans h2 h)].
Qed.

Lemma whred_joinable_red_r {Γ A B B'} :
  whred Σ Γ B B' -> whred_joinable Γ A B ->
  whred_joinable Γ A B'.
Proof.
  intros r h. apply whred_joinable_sym.
  apply (whred_joinable_red_l r).
  now apply whred_joinable_sym.
Qed.

Lemma whred_joinable_tProd {Γ na sA sB A B na' sA' sB' A' B'} :
  whred_joinable Γ (tProd na sA sB A B)
    (tProd na' sA' sB' A' B') ->
  tProd na sA sB A B = tProd na' sA' sB' A' B'.
Proof.
  intros [C [h1 h2]].
  pose proof (red_from_value_former Γ (tProd na sA sB A B) C
    eq_refl h1) as e1.
  pose proof (red_from_value_former Γ (tProd na' sA' sB' A' B') C
    eq_refl h2) as e2.
  congruence.
Qed.

Lemma whred_joinable_tSort {Γ s s'} :
  whred_joinable Γ (tSort s) (tSort s') -> s = s'.
Proof.
  intros [C [h1 h2]].
  pose proof (red_from_sort h1) as e1.
  pose proof (red_from_sort h2) as e2.
  congruence.
Qed.

Lemma whred_joinable_tInd {Γ i u args i' u' args'} :
  whred_joinable Γ (tInd i u args) (tInd i' u' args') ->
  tInd i u args = tInd i' u' args'.
Proof.
  intros [C [h1 h2]].
  pose proof (red_from_value_former Γ (tInd i u args) C
    eq_refl h1) as e1.
  pose proof (red_from_value_former Γ (tInd i' u' args') C
    eq_refl h2) as e2.
  congruence.
Qed.

Definition determinism_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t _ => whnf Σ Γ t -> False
  | nj_whne Γ t | nj_whnf Γ t =>
      forall u, whred1 Σ Γ t u -> False
  | nj_red Γ t u =>
      forall v, (forall w, whred1 Σ Γ u w -> False) ->
        whred Σ Γ t v -> whnf Σ Γ v -> u = v
  | nj_red_type Γ A A' _ =>
      forall A'' s', deep_red_type Σ Γ A A'' s' -> A' = A''
  | nj_red_term Γ t t' A _ =>
      forall t'' s', deep_red_term Σ Γ t t'' A s' -> t' = t''
  | nj_type Γ A n s =>
      forall m s', deep_type Σ Γ A m s' -> normal_form_eqb Σ n m = true
        × normal_sort_eqb Σ s s' = true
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
        normal_form_eqb Σ n m = true × whred_joinable Γ A B
  | nj_spine Γ h T args n U =>
      forall m V, deep_spine Σ Γ h T args m V ->
        normal_form_eqb Σ n m = true × whred_joinable Γ U V
  | nj_args Γ args Δ n =>
      forall m, deep_args Σ Γ args Δ m -> normal_form_eqb Σ n m = true
  | nj_context Γ Δ n =>
      forall m, deep_context Σ Γ Δ m -> normal_form_eqb Σ n m = true
  | nj_branches Γ ci md id p k ctors brs n =>
      forall m, deep_branches Σ Γ ci md id p k ctors brs m ->
        normal_form_eqb Σ n m = true
  | nj_mfix Γ Ξ defs n =>
      forall m, deep_mfix Σ Γ Ξ defs m -> normal_form_eqb Σ n m = true
  end.

End Complete.

(** Simultaneous weak-head determinism and normal-form uniqueness. *)
Ltac relevance_clash_det :=
  exfalso;
  match goal with
  | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
    D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      exact (relevance_absurd Hd (ic_declared D) Hr (ic_relevance D))
  end.

Section Det.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Theorem normal_derivation_determinism j
    (h : certified_derivation Σ j) : @determinism_property cf Σ j.
Proof.
  induction h; cbn [determinism_property] in *; try exact tt.
  all: try solve [intro hw; eapply beta_not_whnf; exact hw].
  all: try solve [intro hw; eapply zeta_not_whnf; exact hw].
  all: try solve [intro hw; eapply delta_not_whnf; eassumption].
  all: try solve [intro hw; eapply (fix_contraction_not_whnf wfΣ hNorm hInj);
    eassumption].
  all: try solve [intro hw; eapply (fix_argument_not_whnf wfΣ hNorm hInj);
    eassumption].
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
  all: try solve [intro hw; eapply application_not_whnf_of_function;
    [exact IHh|exact hw]].
  all: try solve [intro hw; eapply relevant_case_not_whnf_of_scrutinee;
    eassumption].
  all: try solve [intro hw; eapply projection_not_whnf_of_scrutinee;
    eassumption].
  all: try solve [intro hw; depelim hw; depelim hw;
    try head_absurd; congruence].
  all: try solve [intros u hu;
    pose proof (step_not_value_former _ _ _ hu) as hv;
    discriminate hv].
  all: try solve [intros u hu; depelim hu; congruence].
  all: try solve [intros v hns hr hv; depelim hr;
    [reflexivity|exfalso; eauto]].
  all: try solve [intros v0 hns hr hv; depelim hr;
    [exfalso; exact (IHh1 hv)|];
    pose proof (weak_head_step_unique wfΣ _ _ _ _ h1 hr1) as ->;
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
          rw !eqb_refl !normal_sort_eqb_refl ea eb.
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
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh _ hm).
        + eapply normal_sort_eqb_trans; [exact e|].
          apply normal_sort_eqb_sym. exact e0.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s'' hm. depelim hm;
      try (pose proof (whne_not_value_former _ _ h1) as hv;
        discriminate hv).
      destruct (IHh2 _ _ _ hm2) as [en ej].
      pose proof (whred_joinable_tSort ej) as es.
      subst s'0. split; [exact en|].
      eapply normal_sort_eqb_trans; [exact e|].
      apply normal_sort_eqb_sym. eassumption. }
  1:{ split.
      - intros m mA s' hm. depelim hm.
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
          rw !eqb_refl !normal_sort_eqb_refl ea eb.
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
        + destruct (IHh1 _ _ hm1) as [ea _].
          destruct (IHh2 _ _ hm2) as [eb _].
          destruct (fst IHh3 _ _ _ hm3) as [ef _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl !normal_sort_eqb_refl ea eb ef.
            reflexivity.
          * split.
            -- cbn [normal_form_eqb].
               rw !eqb_refl !normal_sort_eqb_refl ea eb.
               reflexivity.
            -- eapply normal_sort_eqb_trans; [exact e|].
               apply normal_sort_eqb_sym. exact e0.
        + exfalso. exact y.
      - intros mA s' hm. depelim hm.
        + destruct (IHh1 _ _ hm1) as [ea _].
          destruct (IHh2 _ _ hm2) as [eb _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl !normal_sort_eqb_refl ea eb.
            reflexivity.
          * eapply normal_sort_eqb_trans; [exact e|].
            apply normal_sort_eqb_sym. exact e0.
        + exfalso.
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ hm2)
            as hv. discriminate hv. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        destruct (IHh1 _ _ hm1) as [_ es].
        split.
        + cbn [normal_form_eqb].
          rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh2 _ hm2).
        + split; [apply normal_form_eqb_refl|exact es].
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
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
      - (* both derivations read the SAME declaration out of the context *)
        match goal with
        | hx : nth_error Γ i = Some ?d |- _ => rw e in hx; noconf hx
        end.
        split; [apply normal_form_eqb_refl|apply whred_joinable_refl].
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tConst c u) m B s') as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constant_to_gen in dg, dg0; tea.
        rw (declared_constant_inj _ _ dg dg0).
        split; [apply normal_form_eqb_refl|apply whred_joinable_refl].
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B0 s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tApp na sA sB A B f a) m B0 s')
        as j' eqn:ej' in hm.
      revert m B0 s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - destruct (IHh2 _ _ _ hm2) as [ef _].
        destruct (IHh3 _ _ hm3) as [ea _].
        destruct (IHh4 _ _ hm4) as [eb _].
        destruct (fst IHh5 _ _ _ hm5) as [earg _].
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl ef ea eb earg.
        reflexivity.
      - exfalso. symmetry in H. apply (f_equal head) in H.
        rw (head_tapp (mk_app_annot na sA sB A B a) f)
          head_mkApps in H.
        unfold isFixApp in e. rw H in e. discriminate e.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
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
        destruct (IHh4 _ _ _ hm4) as [ec _].
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance u)) eparams ec.
        reflexivity.
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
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
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx er ebs escr.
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
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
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
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx eret ebs escr el er.
        reflexivity.
      - exfalso. pose proof (ic_one_branch d) as eb.
        congruence.
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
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
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx eret escr.
        reflexivity.
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (mkApps (tFix mfix idx) args) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej';
        try (exfalso; head_absurd).
      - exfalso. apply (f_equal head) in H.
        rw (head_tapp (mk_app_annot na sA sB A0 B a1) f0)
          head_mkApps in H.
        unfold isFixApp in e0. rw H in e0. discriminate e0.
      - apply mkApps_notApp_inj in H as [he ha];
          [|reflexivity|reflexivity].
        noconf he. subst args0. rw e in e0. noconf e0.
        pose proof (IHh2 _ hm2) as eds.
        destruct (IHh3 _ _ hm3) as [ens ej].
        split; [|exact ej].
        cbn [normal_form_eqb]. rw !eqb_refl eds ens.
        reflexivity.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm.
      destruct (IHh1 _ _ _ hm) as [en ej].
      split; [exact en|].
      depelim h2. exact (whred_joinable_red_l wfΣ h2_1 ej). }
  (* [dn_spine_nil]: the other walk on an empty list is the same rule, so the
     two results are the incoming type itself. *)
  1:{ intros m V hm. depelim hm.
      split; [apply normal_form_eqb_refl|apply whred_joinable_refl]. }
  (* [dn_spine_cons]: the two walks consume the same annotation, since they
     consume the same list and nothing re-indexes a spine's incoming type. *)
  1:{ intros m V hm. depelim hm.
      destruct (IHh1 _ _ hm1) as [ea _].
      destruct (IHh2 _ _ hm2) as [eb _].
      destruct (fst IHh3 _ _ _ hm3) as [earg _].
      destruct (IHh4 _ _ hm4) as [es ej].
      split; [|exact ej].
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ea eb earg es.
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
      rw !eqb_refl !normal_sort_eqb_refl ea ecx.
      reflexivity. }
  1:{ intros m hm. depelim hm.
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ea _].
      destruct (fst IHh3 _ _ _ hm3) as [eb _].
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ea eb ecx.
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
      rw !eqb_refl !normal_sort_eqb_refl ety eb eds.
      reflexivity. }
Qed.

End Det.

Section DeterminismConsequences.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Theorem deep_type_unique {Γ A n m s s'} :
  deep_type Σ Γ A n s -> deep_type Σ Γ A m s' ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intros h h'. exact (normal_derivation_determinism wfΣ hNorm hInj _ h _ _ h').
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

End DeterminismConsequences.

Section ConversionConstructorCases.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma deep_type_sort_form {Γ s n S} :
  deep_type Σ Γ (tSort s) n S -> n = nfSort s.
Proof.
  intro h.
  destruct (deep_type_reduction_certificate Σ Γ (tSort s) n S h)
    as [B [hr hw]].
  unfold deep_red_type in hr. depelim hr.
  pose proof (red_from_sort hr1) as eB. subst B.
  unfold deep_type_whnf in hw. depelim hw; try reflexivity;
    try discriminate.
  now apply deep_whne_not_sort in hw1.
Qed.

Lemma complete_sort_case {Γ s s' n m S S'} :
  compare_sort Σ Conv s s' ->
  deep_type Σ Γ (tSort s) n S ->
  deep_type Σ Γ (tSort s') m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros e h h'.
  rw (deep_type_sort_form h) (deep_type_sort_form h').
  cbn [normal_form_eqb]. now apply normal_sort_eqb_spec.
Qed.

End ConversionConstructorCases.

Section ProofIrrelevanceCase.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma deep_normal_prop_form {Γ t n A nA s} :
  deep_normal Σ Γ t n A nA s -> Sort.is_prop s = true -> n = nfProof nA.
Proof.
  intros h hp. unfold deep_normal in h. depelim h; congruence.
Qed.

Lemma complete_proof_case {Γ t u A n m nA mA s s'} :
  Sort.is_prop s = true -> Sort.is_prop s' = true ->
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

Section ProductCase.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma deep_type_product_form {Γ na sA sB A B n S} :
  deep_type Σ Γ (tProd na sA sB A B) n S ->
  ∑ nA nB,
    n = nfProd na.(binder_relevance) sA sB nA nB ×
    deep_type Σ Γ A nA sA ×
    deep_type Σ (Γ ,, vass na sA A) B nB sB.
Proof.
  intro h.
  destruct (deep_type_reduction_certificate Σ Γ
    (tProd na sA sB A B) n S h) as [T [hr hw]].
  unfold deep_red_type in hr. depelim hr.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) T
    eq_refl hr1) as eT. subst T.
  unfold deep_type_whnf in hw. depelim hw.
  - exists nA, nB. repeat split; try reflexivity; assumption.
  - exfalso. now apply deep_whne_not_product in hw1.
Qed.

End ProductCase.

Section ProductComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma complete_product_case
    {Γ na na' sA sA' sB sB' A A' B B' n m nA mA nB mB S S'} :
  na.(binder_relevance) = na'.(binder_relevance) ->
  normal_sort_eqb Σ sA sA' = true -> normal_sort_eqb Σ sB sB' = true ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A' mA sA' ->
  normal_form_eqb Σ nA mA = true ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  deep_type Σ (Γ ,, vass na' sA' A') B' mB sB' ->
  normal_form_eqb Σ nB mB = true ->
  deep_type Σ Γ (tProd na sA sB A B) n S ->
  deep_type Σ Γ (tProd na' sA' sB' A' B') m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros er esA esB hA hA' eA hB hB' eB h h'.
  destruct (deep_type_product_form h) as [a [b [-> [ha hb]]]].
  destruct (deep_type_product_form h') as [a' [b' [-> [ha' hb']]]].
  pose proof (deep_type_unique wfΣ hNorm hInj ha hA).1 as ea.
  pose proof (deep_type_unique wfΣ hNorm hInj hA' ha').1 as ea'.
  pose proof (deep_type_unique wfΣ hNorm hInj hb hB).1 as eb.
  pose proof (deep_type_unique wfΣ hNorm hInj hB' hb').1 as eb'.
  cbn [normal_form_eqb].
  rw er !eqb_refl esA esB.
  rw (normal_form_eqb_trans _ _ _ _ ea
    (normal_form_eqb_trans _ _ _ _ eA ea')).
  exact (normal_form_eqb_trans _ _ _ _ eb
    (normal_form_eqb_trans _ _ _ _ eB eb')).
Qed.

End ProductComparison.

Section ComparisonStructuralRules.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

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

Lemma comparison_complete_sym Γ t u A :
  ComparisonCompleteAt Γ t u A -> ComparisonCompleteAt Γ u t A.
Proof.
  intros hc n m nA mA s s' h h'.
  apply normal_form_eqb_sym. exact (hc _ _ _ _ _ _ h' h).
Qed.

Lemma comparison_complete_trans Γ t u v A :
  cumulSpec0 typing Σ Γ Conv t u A ->
  ComparisonCompleteAt Γ t u A ->
  ComparisonCompleteAt Γ u v A ->
  ComparisonCompleteAt Γ t v A.
Proof.
  intros htu hleft hright n m nA mA s s' ht hv.
  pose proof (cumul_typing wfΣ Γ Conv t u A htu).2 as hu.
  pose proof (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ ht)) as hA.
  destruct (@deep_type_normalization_in cf Σ hNorm Γ u A s hu hA)
    as [nuA [nu hnu]].
  eapply normal_form_eqb_trans;
    [exact (hleft _ _ _ _ _ _ ht hnu)|
     exact (hright _ _ _ _ _ _ hnu hv)].
Qed.

(** Every REDUCTION rule of the conversion is settled at once.  A
    normalization of [t] begins by reducing it to weak-head normal form, and
    that reduction has to begin with the step to [u], since the step
    relation is deterministic.  So the two sides reach the same weak-head
    normal form, and the derivation for [t] can be rebuilt as one for [u]
    with the same normal form. *)
Lemma comparison_complete_step Γ t u A :
  cumulSpec0 typing Σ Γ Conv t u A ->
  whred1 Σ Γ t u -> ComparisonCompleteAt Γ t u A.
Proof.
  intros hconv hstep n m nA mA s s' ht hu.
  pose proof (hAs := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ ht)).
  pose proof (hAs' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hu)).
  pose proof (hpp := sort_is_prop_unique wfΣ hNorm hInj hAs hAs').
  destruct (Sort.is_prop s) eqn:hp.
  (* at a proposition neither side is read through its head *)
  1:{ exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym hpp) ht hu). }
  unfold deep_normal in ht. depelim ht; [|cbn in hp; discriminate hp].
  rename t' into w.
  unfold deep_red_term in ht2. depelim ht2.
  (* the reduction of [t] cannot stop before the step, and its first step
     is the step, so its tail reduces [u] to the same normal form *)
  assert (hru : whred Σ Γ u w).
  { depelim ht2_1.
    - exfalso. exact (deep_whnf_nostep wfΣ hNorm hInj ht2_2 hstep).
    - assert (ev : u = u0) by (eapply weak_head_step_unique; eassumption).
      subst u0. exact ht2_1_2. }
  (* the conversion is read at the reduced type, where the two reductions
     and the step compose *)
  pose proof ht1 as ht1'. unfold deep_red_type in ht1'. depelim ht1'.
  pose proof (tcp_cons t1 c0 (tcp_refl A')) as hpath.
  pose proof (conversion_along_cumul_path Γ Conv t u A A' hpath hconv) as hconv'.
  pose proof (cumul_typing wfΣ Γ Conv t u A' hconv').2 as htu.
  pose proof (cumul_Trans typing Σ Γ Conv u t w A' (typing_closed_context t1)
    (cumul_Sym typing Σ Γ Conv t u A' hconv') c) as hcu.
  exact (deep_normal_unique wfΣ hNorm hInj
    (dn_normal_red Σ Γ u w A A' n nA s ht1
      (dn_red_term Σ Γ u w A' s t1 htu hru ht2_2 hcu) ht3 e) hu).1.
Qed.

(** The reduction rules whose weak-head step needs nothing beyond what the
    conversion rule already names.  [dn_beta] and [dn_zeta] have no premises
    at all, and the other two ask for the lookup the rule performed. *)
Lemma complete_beta_case Γ na sA sB A B na' sA' sB' A' B' b a T :
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) T ->
  ComparisonCompleteAt Γ
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) T.
Proof.
  intro h. apply (comparison_complete_step _ _ _ _ h). constructor.
Qed.

Lemma complete_zeta_case Γ na sB b B t T U :
  cumulSpec0 typing Σ Γ Conv (tLetIn na sB b B t T) (t{0 := b}) U ->
  ComparisonCompleteAt Γ (tLetIn na sB b B t T) (t{0 := b}) U.
Proof.
  intro h. apply (comparison_complete_step _ _ _ _ h). constructor.
Qed.

Lemma complete_rel_case Γ i decl body T :
  nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
  cumulSpec0 typing Σ Γ Conv (tRel i) (lift0 (S i) body) T ->
  ComparisonCompleteAt Γ (tRel i) (lift0 (S i) body) T.
Proof.
  intros hn hb h. apply (comparison_complete_step _ _ _ _ h).
  apply dn_rel. rw hn. cbn. now rw hb.
Qed.

Lemma complete_delta_case Γ c decl body u T :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  cumulSpec0 typing Σ Γ Conv (tConst c u) body@[u] T ->
  ComparisonCompleteAt Γ (tConst c u) body@[u] T.
Proof.
  intros hd hb h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_delta Σ Γ c decl body u).
Qed.

(** Three more reductions whose operational rule and conversion rule already
    ask for exactly the same premises, so the step is the rule's own data. *)
Lemma complete_fix_case Γ mfix idx args narg fn arg Targ T :
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  typing Σ Γ arg.(aa_arg) Targ -> is_relevant typing Σ Γ Targ ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tFix mfix idx) args) (mkApps fn args) T ->
  ComparisonCompleteAt Γ (mkApps (tFix mfix idx) args) (mkApps fn args) T.
Proof.
  intros hT e ec en ha hr h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_fix Σ Γ mfix idx args narg fn arg Targ T).
Qed.

Lemma complete_cofix_proj_case Γ p u pars s mfix idx args narg fn T :
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  cumulSpec0 typing Σ Γ Conv (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T ->
  ComparisonCompleteAt Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros h1 h2 e h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_cofix_proj Σ Γ p u pars s mfix idx args narg fn T).
Qed.

Lemma complete_proj_case Γ p u pars s args u' arg T mdecl idecl cdecl pdecl :
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  ctx_inst (typing Σ) Γ args
    (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
  cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
  cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T ->
  ComparisonCompleteAt Γ
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T.
Proof.
  intros h1 h2 hn hd hc he h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_proj Σ Γ p u pars s args u' arg T mdecl idecl cdecl pdecl).
Qed.

(** Relevant iota, now that [dn_iota] quantifies the indices the way the
    conversion rule does.  Its six premises are the six the rule carries. *)
Lemma complete_iota_rel_case Γ ci k u args p brs br mdecl idecl indices T :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  typing Σ Γ (tConstruct ci.(ci_ind) k u args)
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T ->
  ComparisonCompleteAt Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros hd hr hc hT hb hl h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_iota Σ Γ ci k u args p brs br mdecl idecl indices T).
Qed.

(** The record [dn_iota_irrel] asks for, assembled from the premises the
    conversion rule carries.  All but two fields are premises outright.  The
    two are the singleton conditions: an irrelevant inductive eliminating
    into every sort is a singleton proposition, which is
    [irrelevant_ind_singleton], and the branches then walk a one element
    constructor list, so there is one of them. *)
Definition irrelevant_case_data_of_rule
    {Γ ci mdecl idecl cdecl c p ps brs br s}
    (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p)
    (ptm := case_motive predctx p)
    (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl)
    (hd : declared_inductive Σ ci.(ci_ind) mdecl idecl)
    (hr : idecl.(ind_relevance) = Irrelevant)
    (hel : forall s', is_allowed_elimination idecl.(ind_kelim) s')
    (hc : typing Σ Γ c
            (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hirr : is_irrelevant typing Σ Γ
            (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
    (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
               mdecl idecl p.(pindices) predctx)
    (hbrs : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
              mdecl idecl ptm brs)
    (hres : typing Σ Γ (case_type predctx p p.(pindices) c) (tSort ps))
    (hcd : nth_error idecl.(ind_ctors) 0 = Some cdecl)
    (hbr : nth_error brs 0 = Some br)
    (hleft : typing Σ (Γ ,,, cbty.1)
               (lift0 #|cbty.1| (case_type predctx p p.(pindices) c)) (tSort s))
    (hright : typing Σ (Γ ,,, cbty.1) cbty.2 (tSort s))
  : irrelevant_case_data Σ Γ ci p c brs.
Proof.
  unshelve refine {| ic_mdecl := mdecl; ic_idecl := idecl; ic_cdecl := cdecl;
                     ic_branch := br; ic_sort := s;
                     ic_declared := hd; ic_relevance := hr;
                     ic_elimination := hel; ic_scrutinee := hc;
                     ic_irrelevant := hirr;
                     ic_left_typing := hleft; ic_right_typing := hright |}.
  - exact (@irrelevant_ind_singleton cf Σ wfΣ _ _ _ _ hd hr hel hcd).
  - (* one constructor, so one branch *)
    pose proof (@irrelevant_ind_singleton cf Σ wfΣ _ _ _ _ hd hr hel hcd)
      as hctors.
    destruct hbrs as [_ hwalk].
    apply All2i_length in hwalk. rw hctors in hwalk. cbn in hwalk.
    destruct brs as [|b0 [|b1 bs]]; cbn in hwalk, hbr;
      [discriminate hbr|now injection hbr as <-|discriminate hwalk].
  - exact (type_Case Σ Γ ci p c brs p.(pindices) ps mdecl idecl
             hd hret hc hside hbrs hres).
  - exact (typing_wf_local hleft).
Defined.

(** Irrelevant iota.  The machine reduces a case on a proposition when the
    return type and the branch type have the same normal form, and that is
    what the rule's guard, a conversion between those two types, says once
    the comparison is complete at them.  So the case is the step again, and
    the induction hypothesis the rule needs is the guard's, taken here in the
    form the type level uses, as at [complete_product_case]. *)
Lemma complete_iota_irrel_case
    {Γ ci mdecl idecl cdecl indices c p ps brs br s nl nr}
    (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p)
    (ptm := case_motive predctx p)
    (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl)
    (ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
    (get_proj := fun x => List.rev (make_projections ci_br x p.(pparams)
                   p.(pindices) p.(puinst) p.(pcontext)
                   (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 cbty.1)) :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs ->
  typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  nth_error brs 0 = Some br ->
  (* the guard, at the comparison the induction supplies for it *)
  deep_type Σ (Γ ,,, cbty.1)
    (lift0 #|cbty.1| (case_type predctx p indices c)) nl s ->
  deep_type Σ (Γ ,,, cbty.1) cbty.2 nr s ->
  normal_form_eqb Σ nl nr = true ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
    (case_type predctx p indices c) ->
  ComparisonCompleteAt Γ (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
    (case_type predctx p indices c).
Proof.
  intros hd hr hel hc hirr hret hside hbrs hres hcd hbr hl hrt eg hconv.
  apply (comparison_complete_step _ _ _ _ hconv).
  (* the indices the node stores ARE the ones the scrutinee is typed at *)
  pose proof hside as hside'. destruct hside' as [_ _ _ _ _ _ _ _ _ _ eidx _].
  subst indices.
  exact (dn_iota_irrel Σ Γ ci p c brs
    (irrelevant_case_data_of_rule hd hr hel hc hirr hret hside hbrs hres
       hcd hbr (deep_type_has_type Σ _ _ _ _ hl)
       (deep_type_has_type Σ _ _ _ _ hrt))
    nl nr hl hrt eg).
Qed.

(** * A type normalized as a term is a normalized type

    Normalization is stated for a term at a sort of its type, so a TYPE is
    normalized by reading it as a term at its own sort.  What the machine
    wants of a type is [deep_type], and the two judgments agree: the weak
    head normal forms a term at a sort can take are exactly the ones a type
    takes, and at a NEUTRAL the inferred type, which need not be a sort
    outright, is re-indexed along its own reduction by [dn_neutral_red].

    This is what keeps the induction to ONE motive.  A conversion between two
    types is a conversion at a sort, so the term layer settles the type layer
    too, and the two layers do not have to be carried as a pair. *)
Lemma normal_sort_eqb_prop_l {s} :
  normal_sort_eqb Σ sProp s = true -> s = sProp.
Proof.
  rw normal_sort_eqb_spec. intro e.
  destruct s; cbn in e; [reflexivity|contradiction].
Qed.

Lemma deep_normal_whnf_sort_type {Γ t n S nS s'} :
  deep_normal_whnf Σ Γ t n (tSort S) nS s' -> deep_type_whnf Σ Γ t n S.
Proof.
  intro h. unfold deep_normal_whnf in h.
  remember (tSort S) as A eqn:eA. depelim h; try discriminate eA.
  - (* a sort *) noconf eA. eapply dn_type_sort; eassumption.
  - (* a product *) noconf eA. eapply dn_type_prod; eassumption.
  - (* an applied inductive *) noconf eA. eapply dn_type_ind; eassumption.
  - (* a neutral.  Its expected type normalizes to its own sort, so the
       recorded normal form is a sort, and then so is the normal form of the
       type the neutral was inferred at. *)
    noconf eA.
    match goal with hty : certified_derivation Σ (nj_type_whnf _ (tSort _) _ _) |- _ =>
      pose proof hty as hty'; depelim hty'
    end.
    2:{ exfalso. match goal with
        | hw : certified_derivation Σ (nj_whne _ (tSort _)) |- _ =>
            exact (deep_whne_not_sort Σ _ _ hw) end. }
    destruct nA'; cbn in e0; try discriminate e0.
    unfold deep_type in h3. depelim h3.
    depelim h3_2.
    all: try (exfalso; match goal with H : nfSort _ = _ |- _ => discriminate H end).
    2:{ exfalso.
        match goal with hn : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
          pose proof (normal_derivation_neutral_nf Σ _ hn) as hnf end.
        cbn in hnf. discriminate hnf. }
    eapply dn_type_neutral.
    + exact t1.
    + exact (normal_derivation_neutral_whne wfΣ h2).
    + eapply dn_neutral_red; eassumption.
    + match goal with H : nfSort _ = nfSort _ |- _ => injection H as <- end.
      eassumption.
    + (* the sort of the sort the neutral stands at, which [dn_type_sort]
         carries for that very type *)
      eassumption.
Qed.

Lemma deep_normal_sort_type {Γ t n S nS s'} :
  deep_normal Σ Γ t n (tSort S) nS s' -> deep_type Σ Γ t n S.
Proof.
  intro h. unfold deep_normal in h.
  remember (tSort S) as A eqn:eA. depelim h.
  - (* read through the head: the reduction out of a sort is the empty one,
       so the term's own reduction is a reduction OF A TYPE at that sort *)
    subst A.
    depelim h1.
    pose proof (red_from_sort h1_1) as ->.
    depelim h2.
    eapply dn_type_red.
    + eapply dn_red_type; eassumption.
    + exact (deep_normal_whnf_sort_type h3).
  - (* a proof: its type would be a sort living in [sProp], and none does *)
    exfalso. subst A.
    unfold deep_type in h. depelim h.
    depelim h1.
    pose proof (red_from_sort h1_1) as ->.
    depelim h2.
    2:{ exact (deep_whne_not_sort Σ _ _ h2_1). }
    pose proof (normal_sort_eqb_prop_l e) as ep.
    destruct S; discriminate ep.
Qed.

(** The type layer of the comparison, which is what the machine's guards and
    the type-level congruences read.  It follows from the term layer at a
    sort by normalizing both sides there and bridging. *)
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
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A (tSort s)
    (Sort.super s) hA hS) as [mS [m hm]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ B (tSort s)
    (Sort.super s) hB hS) as [mS' [m' hm']].
  pose proof (ea := (deep_type_unique wfΣ hNorm hInj h
    (deep_normal_sort_type hm)).1).
  pose proof (eb := (deep_type_unique wfΣ hNorm hInj
    (deep_normal_sort_type hm') h').1).
  exact (normal_form_eqb_trans _ _ _ _ ea
    (normal_form_eqb_trans _ _ _ _ (hc _ _ _ _ _ _ hm hm') eb)).
Qed.

(** And its instance at a conversion, which is the form every type-level case
    consumes: the rule's own premise supplies the two typings. *)
Lemma type_comparison_complete_of_conv {Γ A B s} :
  cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
  ComparisonCompleteAt Γ A B (tSort s) -> TypeComparisonCompleteAt Γ A B.
Proof.
  intro hconv. pose proof (cumul_typing wfΣ Γ Conv A B (tSort s) hconv) as [hA hB].
  exact (type_comparison_complete_at hA hB).
Qed.

(** * The cases of the induction, in the shape the principle consumes

    [ComparisonCompleteAt] is the motive. The goal is stated at [Conv], so
    [convSpec0_ind_all] supplies exactly its recursive premises, including
    the comparison of the two types in [cumul_Cumul]. The current spec uses
    universe equality at both comparison modes. *)
Lemma rule_Trans : forall Γ t u v A,
  on_free_vars_ctx xpred0 Γ ->
  cumulSpec0 typing Σ Γ Conv t u A -> ComparisonCompleteAt Γ t u A ->
  cumulSpec0 typing Σ Γ Conv u v A -> ComparisonCompleteAt Γ u v A ->
  ComparisonCompleteAt Γ t v A.
Proof.
  intros Γ t u v A _ htu ihtu _ ihuv.
  exact (comparison_complete_trans Γ t u v A htu ihtu ihuv).
Qed.

Lemma rule_Sym : forall Γ t u A,
  cumulSpec0 typing Σ Γ Conv t u A -> ComparisonCompleteAt Γ t u A ->
  ComparisonCompleteAt Γ u t A.
Proof. intros Γ t u A _ ih. exact (comparison_complete_sym Γ t u A ih). Qed.

Lemma rule_Refl : forall Γ t A,
  typing Σ Γ t A -> ComparisonCompleteAt Γ t t A.
Proof. intros Γ t A _. exact (comparison_complete_refl Γ t A). Qed.

(** Two sorts, read as types by the bridge. *)
Lemma rule_Sort : forall Γ s s',
  All_local_env (lift_typing1 (typing Σ)) Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  compare_sort Σ Conv s s' ->
  ComparisonCompleteAt Γ (tSort s) (tSort s') (tSort (Sort.super s')).
Proof.
  intros Γ s s' _ _ _ e n m nA mA σ σ' hn hm.
  exact (complete_sort_case e (deep_normal_sort_type hn)
    (deep_normal_sort_type hm)).
Qed.

(** Proof irrelevance: the type's sort is a proposition on both readings. *)
Lemma irrelevant_sort_is_prop {s : sort} :
  isSortRel s Irrelevant -> Sort.is_prop s = true.
Proof. destruct s; cbn; [reflexivity|intro e; discriminate e]. Qed.

Lemma rule_PI : forall Γ t u A,
  typing Σ Γ t A -> typing Σ Γ u A -> is_irrelevant typing Σ Γ A ->
  ComparisonCompleteAt Γ t u A.
Proof.
  intros Γ t u A ht hu [s [hs hr]] n m nA mA σ σ' hn hm.
  pose proof (hAn := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hAm := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (ep := irrelevant_sort_is_prop hr).
  apply (complete_proof_case wfΣ hNorm hInj
    (eq_trans (sort_is_prop_unique wfΣ hNorm hInj hAn hs) ep)
    (eq_trans (sort_is_prop_unique wfΣ hNorm hInj hAm hs) ep) hn hm).
Qed.

(** The ten reductions.  Each builds its own rule to feed
    [comparison_complete_step] and then is the case lemma proved above. *)
Lemma rule_beta : forall Γ na A t a B sA sB,
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  typing Σ (Γ ,, vass na sA A) t B ->
  typing Σ Γ a A ->
  ComparisonCompleteAt Γ (tApp na sA sB A B (tLambda na sA sB A B t) a)
    (t {0 := a}) (B {0 := a}).
Proof.
  intros Γ na A t a B sA sB hj hB ht ha.
  apply complete_beta_case. eapply cumul_beta; eassumption.
Qed.

Lemma rule_zeta : forall Γ na A t a B sA sB,
  lift_typing typing Σ Γ
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  typing Σ (Γ ,, vdef na sA a A) t B ->
  typing Σ (Γ ,, vdef na sA a A) B (tSort sB) ->
  ComparisonCompleteAt Γ (tLetIn na sA a A t B) (t {0 := a}) (B {0 := a}).
Proof.
  intros Γ na A t a B sA sB hj ht hB.
  apply complete_zeta_case. eapply cumul_zeta; eassumption.
Qed.

Lemma rule_rel : forall Γ i body decl,
  All_local_env (lift_typing1 (typing Σ)) Γ ->
  nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
  ComparisonCompleteAt Γ (tRel i) (lift0 (S i) body)
    (lift0 (S i) decl.(decl_type)).
Proof.
  intros Γ i body decl hw hn hb.
  eapply complete_rel_case; [exact hn|exact hb|].
  eapply cumul_rel; eassumption.
Qed.

Lemma rule_iota_rel : forall Γ ci mdecl idecl cdecl c u args p ps brs br indices,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := case_motive predctx p in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) u p.(puinst) ->
  idecl.(ind_relevance) = Relevant ->
  typing Σ Γ (tConstruct ci.(ci_ind) c u args)
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  is_relevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  nth_error idecl.(ind_ctors) c = Some cdecl ->
  ctx_inst (typing Σ) Γ args
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
  cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
    = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  typing Σ Γ
    (case_type predctx p indices (tConstruct ci.(ci_ind) c u args)) (tSort ps) ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  ComparisonCompleteAt Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
    (iota_red ci.(ci_npar) p args br)
    (case_type predctx p indices (tConstruct ci.(ci_ind) c u args)).
Proof.
  intros Γ ci mdecl idecl cdecl c u args p ps brs br indices predctx ptm
    hd hui hrel hc hirr hcd hcargs hnode hret hside hbrs hres hbr hlen.
  eapply complete_iota_rel_case;
    [exact hd|exact hrel|exact hc| |exact hbr|exact hlen|].
  - exact (type_Case Σ Γ ci p (tConstruct ci.(ci_ind) c u args) brs indices ps
             mdecl idecl hd hret hc hside hbrs hres).
  - eapply cumul_iota_rel; eassumption.
Qed.

Lemma rule_iota_irrel : forall Γ ci mdecl idecl cdecl indices c p ps brs br s,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := case_motive predctx p in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
  nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
  nth_error brs 0 = Some br ->
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
  cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
    (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
  ComparisonCompleteAt (Γ ,,, cbty.1)
    (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices)
                      p.(puinst) p.(pcontext)
                      (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                      cbty.1 cbty.1) in
  ComparisonCompleteAt Γ (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
    (case_type predctx p indices c).
Proof.
  intros Γ ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
    hd hr hel hc hirr hret hside hbrs hres hcd hbr cbty hguard ihguard
    ci_br get_proj.
  (* the guard's two endpoints, normalized at the sort the rule reads them
     at and bridged to the type layer the machine's rule wants *)
  destruct (cumul_typing wfΣ (Γ ,,, cbty.1) Conv _ _ (tSort s) hguard)
    as [hL hR].
  pose proof (hS := type_Sort Σ (Γ ,,, cbty.1) s (typing_wf_local hL)
    (typing_wf_sort wfΣ hL)).
  destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,,, cbty.1) _ (tSort s)
    (Sort.super s) hL hS) as [nLS [nl hnl]].
  destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,,, cbty.1) _ (tSort s)
    (Sort.super s) hR hS) as [nRS [nr hnr]].
  eapply (complete_iota_irrel_case (nl := nl) (nr := nr));
    [exact hd|exact hr|exact hel|exact hc|exact hirr|exact hret|exact hside
    |exact hbrs|exact hres|exact hcd|exact hbr
    |exact (deep_normal_sort_type hnl)|exact (deep_normal_sort_type hnr)
    |exact (ihguard _ _ _ _ _ _ hnl hnr)|].
  eapply cumul_iota_irrel; eassumption.
Qed.

Lemma rule_fix : forall Γ mfix idx args narg fn arg Targ T,
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  typing Σ Γ arg.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  ComparisonCompleteAt Γ (mkApps (tFix mfix idx) args) (mkApps fn args) T.
Proof.
  intros Γ mfix idx args narg fn arg Targ T ht he hc hn ha hr.
  eapply complete_fix_case; [exact ht|exact he|exact hc|exact hn|exact ha
    |exact hr|].
  eapply cumul_fix; eassumption.
Qed.

Lemma rule_cofix_proj : forall Γ p u pars s mfix idx args narg fn T,
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  ComparisonCompleteAt Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros Γ p u pars s mfix idx args narg fn T h1 h2 he.
  eapply complete_cofix_proj_case; [exact h1|exact h2|exact he|].
  eapply cumul_cofix_proj; eassumption.
Qed.

Lemma rule_delta : forall Γ c decl body (isdecl : declared_constant Σ c decl) u,
  typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
  decl.(cst_body) = Some body ->
  ComparisonCompleteAt Γ (tConst c u) (body@[u]) (decl.(cst_type)@[u]).
Proof.
  intros Γ c decl body isdecl u ht hb.
  eapply complete_delta_case; [exact isdecl|exact hb|].
  eapply cumul_delta; eassumption.
Qed.

Lemma rule_proj : forall Γ p u pars s mdecl idecl cdecl pdecl args u' arg T,
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  ctx_inst (typing Σ) Γ args
    (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
  cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
  ComparisonCompleteAt Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args))
    arg T.
Proof.
  intros Γ p u pars s mdecl idecl cdecl pdecl args u' arg T h1 h2 hn hd hci he.
  eapply complete_proj_case; [exact h1|exact h2|exact hn|exact hd|exact hci
    |exact he|].
  eapply cumul_proj; eassumption.
Qed.

(** * Stability of a type's normal form under a conversion of the context

    This is the one thing the BINDING congruences need that nothing here
    supplies.  [dn_type_prod] hands over its codomain derivation in the
    context the product itself binds, so the two products of [cumul_Prod]
    hand over theirs in two DIFFERENT contexts, while the rule's induction
    hypothesis lives in the left one alone.  Normalizing the right codomain in
    the left context recovers a derivation the hypothesis can speak about, and
    what is then missing is exactly that the two normal forms of that one term
    in the two contexts agree.

    It is stated for one declaration, which is all a binder changes, and it is
    what [cumul_Lambda], [cumul_LetIn] and the two fixpoint congruences will
    ask for as well.  Neither normalization nor Property 1 supplies it here:
    moving a derivation moves the weak head steps inside it, and among those
    is [dn_iota_irrel], whose guard has to be shown to keep its verdict in the
    moved context.  The same statement was an explicit assumption of the
    development for the unannotated syntax, where the only proof of it went
    through completeness of the type comparison, which is what this induction
    is establishing. *)
(* The two declarations record sorts that the congruences now only COMPARE,
   so the move is stated at two sorts, and so is the codomain's: a binding
   congruence hands over exactly this. *)
Definition DeepTypeVassMove : Type :=
  forall Γ na na' s s' A A' B n m sB sB',
    eq_binder_annot na na' ->
    compare_sort Σ Conv s s' -> compare_sort Σ Conv sB sB' ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
    deep_type Σ (Γ ,, vass na s A) B n sB ->
    deep_type Σ (Γ ,, vass na' s' A') B m sB' ->
    normal_form_eqb Σ n m = true.

(** The move is not WEAKER than the case it serves.  Reading the two contexts
    as the domains of two PRODUCTS over one common codomain turns it into the
    comparison of those two products, whose codomain premise is reflexivity.
    With [rule_Prod] below, which goes the other way, the two are therefore
    inter-derivable: isolating the move names the content of the binding
    congruences, and lets five of them share one statement, but it does not
    reduce the problem to anything weaker than the theorem itself. *)
Lemma deep_type_vass_move_of_prod :
  (forall Γ na na' s s' sB sB' A A' B,
     TypeComparisonCompleteAt Γ (tProd na s sB A B) (tProd na' s' sB' A' B)) ->
  DeepTypeVassMove.
Proof.
  intros hprod Γ na na' s s' A A' B n m sB sB' ena es esB hconv h g.
  destruct (cumul_typing wfΣ Γ Conv A A' (tSort s) hconv) as [hA _].
  pose proof (hB := deep_type_has_type Σ _ _ _ _ h).
  pose proof (hB' := deep_type_has_type Σ _ _ _ _ g).
  (* the two declarations are well formed, which is what [type_Prod] wants *)
  pose proof (hwf := typing_wf_local hB).
  pose proof (hwf' := typing_wf_local hB').
  depelim hwf. depelim hwf'.
  pose proof (hP := type_Prod Σ Γ na A B s sB l hB).
  pose proof (hP' := type_Prod Σ Γ na' A' B s' sB' l0 hB').
  (* the right domain is typed at the sort ITS declaration records *)
  pose proof (hA' := unlift_TypUniv l0).
  pose proof (hS := type_Sort Σ Γ s (typing_wf_local hA)
    (typing_wf_sort wfΣ hA)).
  pose proof (hS' := type_Sort Σ Γ s' (typing_wf_local hA')
    (typing_wf_sort wfΣ hA')).
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A (tSort s)
    (Sort.super s) hA hS) as [nAS [nA hnA]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A' (tSort s')
    (Sort.super s') hA' hS') as [mAS [mA hmA]].
  (* each product is in weak head normal form already, so its type normal
     form is the shape rule applied to the domain and to the codomain, and
     the codomain's is the derivation the move was asked about *)
  assert (dP : deep_type Σ Γ (tProd na s sB A B)
                 (nfProd na.(binder_relevance) s sB nA n)
                 (Sort.sort_of_product s sB)).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hP|apply dn_red_refl|apply dn_whnf_prod|].
      now apply cumul_Refl.
    - eapply dn_type_prod; [exact hP|apply normal_sort_eqb_refl
        |exact (deep_normal_sort_type hnA)|exact h]. }
  assert (dP' : deep_type Σ Γ (tProd na' s' sB' A' B)
                 (nfProd na'.(binder_relevance) s' sB' mA m)
                 (Sort.sort_of_product s' sB')).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hP'|apply dn_red_refl|apply dn_whnf_prod|].
      now apply cumul_Refl.
    - eapply dn_type_prod; [exact hP'|apply normal_sort_eqb_refl
        |exact (deep_normal_sort_type hmA)|exact g]. }
  pose proof (e := hprod Γ na na' s s' sB sB' A A' B _ _ _ _ dP dP').
  cbn in e. move/andP: e => [] _ e. exact e.
Qed.

Lemma rule_Prod (hmove : DeepTypeVassMove) :
  forall Γ na na' a a' b b' s1 s1' s2 s2',
  eq_binder_annot na na' ->
  compare_sort Σ Conv s1 s1' -> wf_sort Σ s1' ->
  compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
  lift_typing typing Σ Γ (j_vass_s na a s1) ->
  cumulSpec0 typing Σ Γ Conv a a' (tSort s1) ->
  ComparisonCompleteAt Γ a a' (tSort s1) ->
  cumulSpec0 typing Σ (Γ ,, vass na s1 a) Conv b b' (tSort s2) ->
  ComparisonCompleteAt (Γ ,, vass na s1 a) b b' (tSort s2) ->
  ComparisonCompleteAt Γ (tProd na s1 s2 a b) (tProd na' s1' s2' a' b')
    (tSort (Sort.sort_of_product s1 s2)).
Proof.
  intros Γ na na' a a' b b' s1 s1' s2 s2' ena es1 ws1 es2 ws2 _
         hca ihca hcb ihcb n m nA mA σ σ' hn hm.
  (* the two products, read as types *)
  pose proof (ha := deep_normal_sort_type hn).
  pose proof (hb := deep_normal_sort_type hm).
  (* the two comparisons the induction supplies, at the type level *)
  pose proof (ta := type_comparison_complete_of_conv hca ihca).
  pose proof (tb := type_comparison_complete_of_conv hcb ihcb).
  destruct (deep_type_product_form ha) as [n1 [n2 [en [h1 h2]]]].
  destruct (deep_type_product_form hb) as [m1 [m2 [em [g1 g2]]]].
  (* a third derivation of the RIGHT codomain, in the LEFT context, which is
     the only context the codomain hypothesis speaks about *)
  destruct (cumul_typing wfΣ (Γ ,, vass na s1 a) Conv b b' (tSort s2) hcb)
    as [_ hb'].
  pose proof (hS := type_Sort Σ (Γ ,, vass na s1 a) s2 (typing_wf_local hb')
    (typing_wf_sort wfΣ hb')).
  destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,, vass na s1 a) b'
    (tSort s2) (Sort.super s2) hb' hS) as [nb'S [m2' hm2']].
  pose proof (g2' := deep_normal_sort_type hm2').
  eapply (complete_product_case (sA := s1) (sA' := s1') (sB := s2) (sB' := s2')
            wfΣ hNorm hInj);
    [exact ena|now apply normal_sort_eqb_spec|now apply normal_sort_eqb_spec
    |exact h1|exact g1|exact (ta _ _ _ _ h1 g1)
    |exact h2|exact g2
    |exact (normal_form_eqb_trans _ _ _ _ (tb _ _ _ _ h2 g2')
              (hmove Γ na na' s1 s1' a a' b' m2' m2 s2 s2'
                     ena es1 es2 hca g2' g2))
    |exact ha|exact hb].
Qed.

(** * Reading a comparison at another type

    [cumul_Cumul] is the one case that is not a congruence: it moves a
    comparison from [A] to a convertible [B], so what it needs is that the
    normal forms the two sides have at [B] are the ones they have at [A].
    That holds as soon as a term's deep normal form does not depend on WHICH
    of two convertible types it is read at, which is the statement below.

    It is the type-change half of what the binding congruences meet as
    [DeepTypeVassMove]: there the CONTEXT a judgement is read in changes,
    here the TYPE does.  Both are stated rather than proved, for the same
    reason: a derivation at one type is rebuilt at the other by following the
    two type reductions to their weak-head forms, and at a product that walk
    goes under a binder, which is where the context change appears.  So the
    two statements meet, and neither is weaker than the congruence it
    serves. *)
Definition DeepNormalRetype : Type :=
  forall Γ t A B r n m nA nB s s',
    cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ t m B nB s' ->
    normal_form_eqb Σ n m = true.

(** The [cumul_Cumul] case.  Both sides are normalized afresh at the OLD type,
    where the rule's own induction hypothesis compares them, and each is
    carried to the new type by the statement above.  The type-level hypothesis
    the case also carries is not needed: the rule hands over the conversion
    between the two types outright, which is what the retyping reads. *)
Lemma rule_Cumul (hretype : DeepNormalRetype) :
  forall Γ t u A B s,
    cumulSpec0 typing Σ Γ Conv t u A -> ComparisonCompleteAt Γ t u A ->
    typing Σ Γ B (tSort s) ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
    ComparisonCompleteAt Γ A B (tSort s) ->
    ComparisonCompleteAt Γ t u B.
Proof.
  intros Γ t u A B s hc ih hB hAB _ n m nB mB S S' ht hu.
  destruct (cumul_typing wfΣ Γ Conv t u A hc) as [htA huA].
  destruct (cumul_typing wfΣ Γ Conv A B (tSort s) hAB) as [hAs _].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ t A s htA hAs)
    as [nA [n0 hn0]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ u A s huA hAs)
    as [mA [m0 hm0]].
  exact (normal_form_eqb_trans _ _ _ _
    (normal_form_eqb_sym _ _ _ (hretype Γ t A B s n0 n nA nB s S hAB hn0 ht))
    (normal_form_eqb_trans _ _ _ _ (ih _ _ _ _ _ _ hn0 hm0)
      (hretype Γ u A B s m0 m mA mB s S' hAB hm0 hu))).
Qed.

(** * The induction

    Sixteen of the twenty-eight cases are the lemmas above.  The other twelve
    are the parameters, and their statements are the ones [convSpec0_ind_all]
    prescribes, read off the application rather than restated here, so that
    what is outstanding cannot drift from what the induction needs. *)
Definition comparison_complete_all (hmove : DeepTypeVassMove)
    (hretype : DeepNormalRetype)
    Xind Xconstruct Xconst Xapp Xlambda Xletin Xcase Xproj
    Xfix Xcofix Xetafun Xetarecord :=
  convSpec0_ind_all typing Σ ComparisonCompleteAt
    rule_Trans rule_Sym rule_Refl (rule_Cumul hretype) Xind Xconstruct
    rule_Sort Xconst Xapp Xlambda (rule_Prod hmove) Xletin Xcase Xproj
    Xfix Xcofix
    rule_beta rule_zeta rule_rel rule_iota_rel rule_iota_irrel rule_fix
    rule_cofix_proj rule_delta rule_proj rule_PI
    Xetafun Xetarecord.

End ComparisonStructuralRules.

(** Function eta comparison at weak-head normal endpoints. *)
Section FunctionEtaComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma whred_from_whnf {Γ t u} :
  whred Σ Γ t u -> whnf Σ Γ t -> u = t.
Proof.
  intros r hw. unfold whred in r. depelim r; [reflexivity|].
  exfalso. exact (deep_whnf_nostep wfΣ hNorm hInj hw r1).
Qed.

Lemma deep_normal_function_form {Γ f n na sA sB A B nP S} :
  deep_normal Σ Γ f n (tProd na sA sB A B) nP S ->
  whnf Σ Γ f -> Sort.is_prop S = false ->
  ∑ nA nB nf,
    n = nfLambda na.(binder_relevance) sA sB nA nB nf ×
    deep_type Σ Γ A nA sA ×
    deep_type Σ (Γ ,, vass na sA A) B nB sB ×
    deep_normal Σ (Γ ,, vass na sA A)
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      nf B nB sB.
Proof.
  intros h hw hp. unfold deep_normal in h. depelim h.
  - unfold deep_red_type in h1. depelim h1.
    pose proof (red_from_value_former Γ (tProd na sA sB A B) A'
      eq_refl h1_1) as eA. subst A'.
    unfold deep_red_term in h2. depelim h2.
    pose proof (whred_from_whnf h2_1 hw) as ef. subst t'.
    depelim h3.
    + do 3 eexists. repeat split; try reflexivity; eassumption.
    + contradiction.
  - discriminate hp.
Qed.
Lemma complete_function_eta_whnf {Γ na sA sB A B f g} :
  whnf Σ Γ f -> whnf Σ Γ g ->
  @ComparisonCompleteAt cf Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 g) (tRel 0)) B ->
  @ComparisonCompleteAt cf Σ Γ f g (tProd na sA sB A B).
Proof.
  intros hwf hwg hc n m nP mP S S' hn hm.
  pose proof (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)) as hP.
  pose proof (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)) as hP'.
  pose proof (sort_is_prop_unique wfΣ hNorm hInj hP hP') as eprop.
  destruct (Sort.is_prop S) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - destruct (deep_normal_function_form hn hwf hp)
      as [nA [nB [nf [-> [hA [hB hf]]]]]].
    destruct (deep_normal_function_form hm hwg (eq_sym eprop))
      as [mA [mB [ng [-> [gA [gB hg]]]]]].
    pose proof (deep_type_unique wfΣ hNorm hInj hA gA).1 as ea.
    pose proof (deep_type_unique wfΣ hNorm hInj hB gB).1 as eb.
    pose proof (hc _ _ _ _ _ _ hf hg) as ec.
    cbn [normal_form_eqb].
    rw !eqb_refl !normal_sort_eqb_refl ea eb ec. reflexivity.
Qed.
End FunctionEtaComparison.

(** Changing between expected types that reduce to sorts. *)
Section SortTypeChange.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma whnf_reduct_unique {Γ t u v} :
  whred Σ Γ t u -> whnf Σ Γ u ->
  whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof.
  intros r hu r' hv.
  exact (normal_derivation_determinism wfΣ hNorm hInj _ r v
    (fun w hw => deep_whnf_nostep wfΣ hNorm hInj hu hw) r' hv).
Qed.

Lemma deep_normal_sort_reduct_type {Γ t n A nA S s} :
  whred Σ Γ A (tSort s) -> deep_normal Σ Γ t n A nA S ->
  deep_type Σ Γ t n s.
Proof.
  intros r h. unfold deep_normal in h. depelim h.
  - unfold deep_red_type in h1. depelim h1.
    pose proof (whnf_reduct_unique r (dn_whnf_sort Σ Γ s) h1_1 h1_2) as eA.
    subst A'.
    unfold deep_red_term in h2. depelim h2.
    eapply dn_type_red.
    + eapply dn_red_type; eassumption.
    + exact (deep_normal_whnf_sort_type wfΣ h3).
  - unfold deep_type in h. depelim h.
    unfold deep_red_type in h1. depelim h1.
    pose proof (whnf_reduct_unique r (dn_whnf_sort Σ Γ s) h1_1 h1_2) as eA.
    subst A'. depelim h2.
    + pose proof (normal_sort_eqb_prop_l e) as es.
      destruct s; discriminate es.
    + exfalso. exact (deep_whne_not_sort Σ _ _ h2_1).
Qed.

Lemma type_comparison_of_sort_reduct {Γ t u A s r} :
  whred Σ Γ A (tSort s) ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  typing Σ Γ A (tSort r) ->
  @ComparisonCompleteAt cf Σ Γ t u A ->
  @TypeComparisonCompleteAt cf Σ Γ t u.
Proof.
  intros rA hc hA ih n m S S' ht hu.
  destruct (cumul_typing wfΣ Γ Conv t u A hc) as [htt huu].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ t A r htt hA)
    as [ntA [nt hnt]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ u A r huu hA)
    as [nuA [nu hnu]].
  pose proof (deep_type_unique wfΣ hNorm hInj ht
    (deep_normal_sort_reduct_type rA hnt)).1 as et.
  pose proof (deep_type_unique wfΣ hNorm hInj
    (deep_normal_sort_reduct_type rA hnu) hu).1 as eu.
  exact (normal_form_eqb_trans _ _ _ _ et
    (normal_form_eqb_trans _ _ _ _ (ih _ _ _ _ _ _ hnt hnu) eu)).
Qed.

Lemma comparison_complete_cumul_sort_reducts {Γ t u A B sA sB r} :
  whred Σ Γ A (tSort sA) -> whred Σ Γ B (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  @ComparisonCompleteAt cf Σ Γ t u A ->
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  @ComparisonCompleteAt cf Σ Γ t u B.
Proof.
  intros rA rB hc ih hAB n m nB mB S S' ht hu.
  pose proof (cumul_typing wfΣ Γ Conv A B (tSort r) hAB).1 as hA.
  exact (type_comparison_of_sort_reduct rA hc hA ih _ _ _ _
    (deep_normal_sort_reduct_type rB ht)
    (deep_normal_sort_reduct_type rB hu)).
Qed.
Lemma sort_reduct_of_conversion {Γ A B r sB} :
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  whred Σ Γ B (tSort sB) -> ∑ sA, whred Σ Γ A (tSort sA).
Proof.
  intros hc rB.
  destruct (cumul_typing wfΣ Γ Conv A B (tSort r) hc) as [hA hB].
  pose proof (type_Sort Σ Γ r (typing_wf_local hA)
    (typing_wf_sort wfΣ hA)) as hR.
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A (tSort r)
    (Sort.super r) hA hR) as [nAS [nA hnA]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ B (tSort r)
    (Sort.super r) hB hR) as [nBS [nB hnB]].
  destruct (deep_type_reduction_certificate Σ Γ A nA r
    (deep_normal_sort_type wfΣ hnA)) as [X [drA hwA]].
  destruct (deep_type_reduction_certificate Σ Γ B nB r
    (deep_normal_sort_type wfΣ hnB)) as [Y [drB hwB]].
  unfold deep_red_type in drA, drB. depelim drA. depelim drB.
  pose proof (whnf_reduct_unique rB (dn_whnf_sort Σ Γ sB) drB1 drB2) as eY.
  subst Y.
  assert (hBX : cumulSpec0 typing Σ Γ Conv B X (tSort r)).
  { eapply cumul_Trans; [exact (typing_closed_context hA)| |exact c].
    now apply cumul_Sym. }
  assert (hSX : cumulSpec0 typing Σ Γ Conv (tSort sB) X (tSort r)).
  { eapply cumul_Trans; [exact (typing_closed_context hA)| |exact hBX].
    now apply cumul_Sym. }
  destruct (whnf_conv_sort wfΣ hInj drA2 hSX) as [sA [eX _]].
  subst X. exists sA. exact drA1.
Qed.

Lemma comparison_complete_cumul_at_sort {Γ t u A B r sB} :
  whred Σ Γ B (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  @ComparisonCompleteAt cf Σ Γ t u A ->
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  @ComparisonCompleteAt cf Σ Γ t u B.
Proof.
  intros rB hc ih hAB.
  destruct (sort_reduct_of_conversion hAB rB) as [sA rA].
  exact (comparison_complete_cumul_sort_reducts rA rB hc ih hAB).
Qed.

End SortTypeChange.
