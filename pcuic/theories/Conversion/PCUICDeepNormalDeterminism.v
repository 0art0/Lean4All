(* Distributed under the terms of the MIT license. *)
(** Determinism of the COMPUTATIONAL weak head step.

    [PCUICNormalComplete] proves the same facts for the typing-certified
    relation.  Its proofs read a certificate's typing premises in one place
    only, the relevance of a fixpoint's recursive argument; the computational
    rules record that relevance on the ANNOTATION instead, so everything here
    is syntactic.  No typing judgment appears, and [wf] is needed only where
    two declarations of one inductive have to be identified.

    This is the first of the two facts the irrelevant iota guard of
    [PCUICComputationalNormalSound] needs: with it, the normal form a
    computational rule records is the one normalization produces, and the
    certified comparison soundness transfers.  See [TO_REVIEW.md].

    Two layers are here, the step and the reduction to a weak head normal
    form.  What remains of the port is the simultaneous uniqueness induction,
    which is where [DeepNormalizationIn] and [DeepTypeCtorInjStatement] enter even on the
    certificate side.

    [value_former], [head_cofix], the two tactics, [relevance_absurd] and the
    [irrelevant_case_data] uniqueness lemmas are stated here AND in
    [PCUICNormalComplete].  They are about the syntax and the declarations, not
    about either relation, and they sit inside that file's certificate section,
    so sharing them now would mean editing it in several places for no gain.
    The right moment to remove the duplication is when the port is finished,
    because the certificate facts will then follow from the computational ones
    and far more than this will go. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalFormEquality
  PCUICDeepNormal.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Values do not step

    Every case of the determinism analysis needs to know that a contraction
    rule and a congruence rule cannot both apply, and each time the reason is
    the same: the congruence asks a subterm to step, and the subterm the
    contraction matched on is a value. *)

Ltac unfold_prim_type H :=
  first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
        | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac].

Ltac prim_type_absurd H :=
  first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
        | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac];
  cbn zeta in H; discriminate H.

Section StepValues.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

Definition step_head_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step _ t _ => head_cofix t = false
  | _ => unit
  end.

Lemma normal_derivation_step_head_not_cofix j (h : normal_derivation Σ j) :
  step_head_property j.
Proof.
  induction h; cbn [step_head_property] in *; try exact tt.
  all: unfold head_cofix in *.
  all: rw ?head_tapp ?head_mkApps; try reflexivity.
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

(** A weak-head neutral satisfies the same two facts as a term that steps. *)
Definition whne_value_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne _ t => (value_former t = false) * (head_cofix t = false)
  | _ => unit
  end.

Lemma normal_derivation_whne_value j (h : normal_derivation Σ j) :
  whne_value_property j.
Proof.
  induction h; cbn [whne_value_property] in *; try exact tt.
  all: unfold head_cofix in *.
  all: split; [try reflexivity|].
  all: rw ?head_tapp ?head_mkApps; try reflexivity.
  all: try apply value_former_mkApps_fix.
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

    Nothing stops [dn_step_app] from stepping the function of a fixpoint
    application, so a fix redex with a nonempty spine steps both by
    contracting the whole spine and by contracting the shorter one and
    reapplying the last argument.  The two reducts agree, but only through
    [mkApps f (l ++ [x]) = mkApp x (mkApps f l)], so this is a computation and
    not a discrimination.  The same induction yields the fact that makes the
    recursion terminate: the spine is always longer than [narg]. *)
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

Lemma normal_derivation_step_fix j (h : normal_derivation Σ j) :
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

(** The companion statement for the other fixpoint rule.  Uniqueness of the
    inner step is taken as a hypothesis: in the determinism proof below it is
    exactly the induction hypothesis. *)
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

Lemma normal_derivation_step_fix_arg j (h : normal_derivation Σ j) :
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
    + exfalso.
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
    application congruence hides the rule one spine down, so the premises that
    tell the two apart have to be propagated out of it; this is what lets a
    stuck fixpoint be told apart from a reducible one.  The certificate version
    returns a typing and [is_relevant] here, because its rules carry those; the
    computational rules carry the ANNOTATION's relevance instead, so the whole
    statement stays syntactic. *)
Definition fix_cases_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t _ =>
      forall mfix idx args narg fn,
        t = mkApps (tFix mfix idx) args ->
        unfold_fix mfix idx = Some (narg, fn) ->
        ∑ a, (nth_error args narg = Some a) *
          (isSortRel a.(aa_sdom) Relevant *
           ((is_constructor narg (map aa_arg args) = true)
            + (∑ a', whred1 Σ Γ a.(aa_arg) a')))
  | _ => unit
  end.

Lemma normal_derivation_step_fix_cases j (h : normal_derivation Σ j) :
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
    exists a. split; [exact e1|]. split; [eassumption|]. left. exact e0.
  - (* the argument congruence names the step *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    exists a. split.
    + rw nth_error_app_ge; [lia|].
      replace (narg' - #|pre|) with 0 by lia. reflexivity.
    + split; [eassumption|]. right. exists a'. exact h.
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
    fired, or that node steps.  The declaration is identified through the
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
            * (isSortRel a.(aa_sdom) Relevant)
            * ((∑ mk u' decl' m1 m2 m3,
                  declared_constant Σ mk decl' * (decl'.(cst_quot) = Some QuotMk)
                  * (a.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3])
                  * (m = 4 -> principal_annotsb decl'.(cst_type)@[u'] [m1; m2; m3] = true))
               + (∑ a', whred1 Σ Γ a.(aa_arg) a'))
  | _ => unit
  end.

Lemma normal_derivation_step_quot j (h : normal_derivation Σ j) :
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
    exists n6. split; [split; [reflexivity|eassumption]|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; try eassumption. discriminate.
  - (* the lift argument step *)
    exists 5. split; [left; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n6. split; [split; [reflexivity|eassumption]|].
    right. exists q'. exact h.
  - (* the ind contraction *)
    exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [split; [reflexivity|eassumption]|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; try eassumption. intros _; assumption.
  - (* the ind argument step *)
    exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [split; [reflexivity|eassumption]|].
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

(** A contraction and the congruence below it never both apply: the congruence
    asks the very subterm the contraction matched on to step, and that subterm
    is a value, or a cofixpoint applied to a spine. *)
Ltac step_absurd :=
  exfalso;
  match goal with
  | H : normal_derivation _ (nj_step _ (mkApps (tCoFix _ _) _) _) |- _ =>
      exact (step_not_mkApps_cofix _ _ _ _ _ H)
  | H : normal_derivation _ (nj_step _ _ _) |- _ =>
      pose proof (step_not_value_former _ _ _ H) as hvf; discriminate hvf
  end.

Section Determinism.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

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

(** An [irrelevant_case_data] is not a proposition, but the four components the
    record derives everything from are a function of the node. *)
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
  assert (eBr : ic_branch d = ic_branch d')
    by (pose proof (eq_trans (eq_sym eb) eb') as ee; now injection ee).
  now repeat split.
Qed.

Lemma ic_reduct_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_reduct d = ic_reduct d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_reduct. rw eMd eCd eBr. reflexivity.
Qed.

(** The two case contractions never both apply. *)
Ltac close_el_eqb :=
  repeat match goal with
  | h : normal_form_eqb ?p ?x ?y = true |- context [el_gen _ ?p ?s ?x ?s ?y] =>
      rw (normal_form_eqb_el p x y s s h (normal_sort_eqb_refl p s))
  | h : normal_form_eqb ?p ?x ?y = true |- context [branches_el_gen _ ?p ?s ?x ?s ?y] =>
      rw (branches_el_gen_of_eqb p x y s s h (normal_sort_eqb_refl p s))
  | h : normal_form_eqb ?p ?x ?y = true |- context [list_el_gen _ ?p ?s ?x ?s ?y] =>
      rw (list_el_gen_of_eqb p x y s s h (normal_sort_eqb_refl p s))
  | h : normal_form_eqb ?p ?x ?y = true |- context [normal_form_eqb ?p ?x ?y] => rw h
  end.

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
  | normal_derivation ?S (nj_step ?G ?t ?v) =>
      let r := spine_of t in
      lazymatch r with
      | (?c, ?u, ?l) =>
          let l' := eval cbv [app] in l in
          change (normal_derivation S (nj_step G (mkApps (tConst c u) l') v)) in H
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
    |- normal_derivation ?S (nj_whne ?G ?t) =>
      let r := spine_of t in
      lazymatch r with
      | (c, ?u, ?l) =>
          let l' := eval cbv [app] in l in
          change (normal_derivation S (nj_whne G (mkApps (tConst c u) l')));
          exact (quot_spine_whne G c u decl _ l' D K ltac:(cbn; lia))
      end
  end.

Ltac quot_stuck_absurd :=
  exfalso;
  repeat match goal with
  | H : normal_derivation _ (nj_step _ ?t _), E : ?t = mkApps (tConst _ _) _ |- _ =>
      rw E in H
  end;
  match goal with
  | H : normal_derivation _ (nj_step _ _ _),
    d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some _ |- _ =>
      quot_spine_in H;
      lazymatch type of H with
      | normal_derivation _ (nj_step _ (mkApps (tConst c ?u) ?l) _) =>
          destruct (normal_derivation_step_quot _ H c u l decl eq_refl d
                      (fun d' hd' => declared_constant_unique d hd')
                      (quot_constant_body d e))
            as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]];
          subst m; cbn in hnth; first [discriminate hnth | congruence]
      end
  end.

(** * A weak head step is deterministic *)
Definition step_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => forall v, whred1 Σ Γ t v -> u = v
  | _ => unit
  end.

(** An arity lift is never weak head neutral. *)
Lemma whne_not_upA {Γ T s' f} :
  normal_derivation Σ (nj_whne Γ (tUpA T s' f)) -> False.
Proof.
  enough (H : forall j, normal_derivation Σ j ->
    match j with nj_whne _ t => match t with tUpA _ _ _ => False | _ => True end
    | _ => True end) by exact (H _).
  intros j h0. destruct h0; cbn; try exact I.
  all: match goal with |- context [mkApps ?hd ?l] =>
    let l' := fresh "l" in generalize l; intros l';
    destruct l' as [|x l' _] using rev_ind; [cbn; exact I|rw mkApps_app; cbn; exact I] end.
Qed.

(** The head of a weak head neutral is never an arity lift, nor is the head
    of an applied weak head normal form: an applied arity lift steps. *)
Definition isUpA (t : term) : bool :=
  match t with tUpA _ _ _ => true | _ => false end.

Lemma whnf_head_not_upA_all j : normal_derivation Σ j ->
  match j with
  | nj_whne _ t => isUpA (head t) = false
  | nj_whnf _ t => isApp t = true -> isUpA (head t) = false
  | _ => True end.
Proof.
  intros h0. induction h0; cbn [isApp]; try exact I; try (intros; reflexivity).
  all: try (intros _; exact IHh0).
  all: try (match goal with |- isUpA (head (tApp ?na ?sA ?sB ?A ?B ?f ?a)) = _ =>
    change (tApp na sA sB A B f a) with (mkApp (mk_app_annot na sA sB A B a) f);
    rw head_tapp; assumption end).
  all: try (intros; rw head_mkApps; reflexivity).
  all: try (rw head_mkApps; reflexivity).
  all: intro hf; discriminate hf.
Qed.

Lemma upA_app_not_whnf {Γ na sA sB A B T s' f a} :
  normal_derivation Σ (nj_whnf Γ (tApp na sA sB A B (tUpA T s' f) a)) -> False.
Proof.
  intro h. pose proof (whnf_head_not_upA_all _ h eq_refl) as e.
  change (tApp na sA sB A B (tUpA T s' f) a) with
    (mkApp (mk_app_annot na sA sB A B a) (tUpA T s' f)) in e.
  rw head_tapp in e. discriminate e.
Qed.



(** * Weak head reduction to a normal form is deterministic

    Stated over the assumption that a weak head normal form does not step,
    because that assumption is not available at this stage: it is proved by the
    simultaneous uniqueness induction, which in turn uses this lemma.  On a
    value former the assumption is already discharged by
    [step_not_value_former], so what it really asks about is a neutral. *)
Definition whne_no_step : Type :=
  forall Γ t u, whne Σ Γ t -> whred1 Σ Γ t u -> False.

Definition whnf_no_step : Type :=
  forall Γ t u, whnf Σ Γ t -> whred1 Σ Γ t u -> False.

(** A lift is never weak head neutral: no [nj_whne] rule concludes on it. *)
Lemma whne_not_up Γ s s' A : whne Σ Γ (tUp s s' A) -> False.
Proof.
  unfold whne. intros h. inversion h.
  all: match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end.
Qed.

(** A weak head normal lift has distinct sorts and a body that is neither a
    lift nor a product. *)
Lemma whnf_up_whnf_body Γ s s' A : whnf Σ Γ (tUp s s' A) -> whnf Σ Γ A.
Proof.
  unfold whnf. intros h. inversion h; subst.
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
  unfold whnf. intros h. inversion h; try assumption.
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
  unfold whnf. intros h. inversion h; subst; try exact I.
  all: try (exfalso; eapply whne_not_up; eassumption).
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: match goal with H : normal_derivation _ (nj_whne _ ?B) |- _ =>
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
  unfold whred1. intros h. inversion h; subst.
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: first [left; left; assumption | left; right; exact I
             | right; eexists; eassumption].
Qed.

(** An arity lift steps inside its lifted function only. *)
Lemma whred1_upA_inv Γ T s' f u : whred1 Σ Γ (tUpA T s' f) u ->
  {f' & whred1 Σ Γ f f' × u = tUpA T s' f'}.
Proof.
  unfold whred1. intros h. inversion h; subst.
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  eexists; split; [eassumption|reflexivity].
Qed.

Lemma whnf_no_step_of_whne : whne_no_step -> whnf_no_step.
Proof.
  intros hne Γ t. induction t; intros u0 h hs.
  (* an arity lift is weak head normal when its function is, and it steps
     only under the lift *)
  18:{ depelim h; try solve [exfalso; eapply whne_not_upA; eassumption];
       try solve [exfalso; match goal with
         | H : mkApps _ ?l = _ |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         | H : _ = mkApps _ ?l |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         end].
       depelim hs;
       try (match goal with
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
  all: try (match goal with h : normal_derivation _ (nj_whne _ (tUp _ _ _)) |- _ => inversion h end).
  all: try (match goal with h : normal_derivation _ (nj_whne _ (tProd _ _ _ _ _)) |- _ => inversion h end).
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
    | hs : normal_derivation _ (nj_step _ (tInd _ _ _) _) |- _ => inversion hs
    | hs : normal_derivation _ (nj_step _ (tSort _) _) |- _ => inversion hs
    end).
  all: try (match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
Qed.



(** * The per-judgement uniqueness properties

    Each judgement of the relation that carries a normal form gets its own
    uniqueness statement, and each is a short induction CONDITIONAL on the
    uniqueness of what its premises normalize.  The simultaneous induction that
    discharges those hypotheses comes last; stating them separately is what
    keeps it readable, and it is how the certificate development is staged. *)

Lemma red_from_value_former Γ t u :
  value_former t = true -> whred Σ Γ t u -> u = t.
Proof.
  intros hv h. depelim h; [reflexivity|].
  exfalso. pose proof (step_not_value_former _ _ _ h1) as hs.
  congruence.
Qed.

Lemma red_from_sort {Γ s X} : whred Σ Γ (tSort s) X -> X = tSort s.
Proof.
  intro h. exact (red_from_value_former Γ (tSort s) X eq_refl h).
Qed.

(** A term has at most one deep normal form, and a type at most one, up to the
    comparison.  These are the two hypotheses the properties below rest on. *)
Definition DeepNormalUnique : Type :=
  forall Γ t A n m nA mA s s',
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t m A mA s' ->
    normal_form_eqb Σ n m = true.

Definition TypeNormalUnique : Type :=
  forall Γ A nA mA s s',
    deep_type Σ Γ A nA s -> deep_type Σ Γ A mA s' ->
    normal_form_eqb Σ nA mA = true.

(** The three type formers, each settled by its own rule being the only one
    that applies: a value former is not weak head neutral. *)
Lemma type_whnf_sort_unique Γ s n m S S' :
  deep_type_whnf Σ Γ (tSort s) n S -> deep_type_whnf Σ Γ (tSort s) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try apply normal_form_eqb_refl.
  all: try (match goal with
       | H : normal_derivation Σ (nj_whne _ (tSort _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
       end).
Qed.

Lemma type_sort_unique Γ s n m S S' :
  deep_type Σ Γ (tSort s) n S -> deep_type Σ Γ (tSort s) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_sort h1_1) as ->.
  pose proof (red_from_sort h'1_1) as ->.
  exact (type_whnf_sort_unique _ _ _ _ _ _ h2 h'2).
Qed.

Lemma type_whnf_product_unique (htype : TypeNormalUnique)
    Γ na sA sB A B n m S S' :
  deep_type_whnf Σ Γ (tProd na sA sB A B) n S ->
  deep_type_whnf Σ Γ (tProd na sA sB A B) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : normal_derivation Σ (nj_whne _ (tProd _ _ _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
       end).
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h1 h'1)
    (normal_sort_eqb_refl _ _)).
  rw (normal_form_eqb_el _ _ _ _ _ (htype _ _ _ _ _ _ h2 h'2)
    (normal_sort_eqb_refl _ _)).
  reflexivity.
Qed.

Lemma type_product_unique (htype : TypeNormalUnique)
    Γ na sA sB A B n m S S' :
  deep_type Σ Γ (tProd na sA sB A B) n S ->
  deep_type Σ Γ (tProd na sA sB A B) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) A' eq_refl h1_1) as ->.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) A'0 eq_refl h'1_1) as ->.
  exact (type_whnf_product_unique htype _ _ _ _ _ _ _ _ _ _ h2 h'2).
Qed.

(** The argument walk. *)
Definition ArgsNormalUnique : Type :=
  forall Γ args Δ n m,
    deep_args Σ Γ args Δ n -> deep_args Σ Γ args Δ m ->
    normal_form_eqb Σ n m = true.

Definition args_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args Δ n =>
      forall m, deep_args Σ Γ args Δ m -> normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_args_unique (hterm : DeepNormalUnique) j
    (h : normal_derivation Σ j) : args_unique_property j.
Proof.
  induction h; cbn [args_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw (hterm _ _ _ _ _ _ _ _ _ h2 hm2) (IHh3 _ hm3). reflexivity.
  - intros m hm. depelim hm. exact (IHh _ hm).
Qed.

Lemma args_unique_of_term_unique (hterm : DeepNormalUnique) : ArgsNormalUnique.
Proof.
  intros Γ args Δ n m h hm.
  exact (normal_derivation_args_unique hterm _ h m hm).
Qed.

(** The context walk. *)
Definition ContextNormalUnique : Type :=
  forall Γ Δ n m,
    deep_context Σ Γ Δ n -> deep_context Σ Γ Δ m ->
    normal_form_eqb Σ n m = true.

Definition context_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_context Γ Δ n =>
      forall m, deep_context Σ Γ Δ m -> normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_context_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : normal_derivation Σ j) : context_unique_property j.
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
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) : ContextNormalUnique.
Proof.
  intros Γ Δ n m h hm.
  exact (normal_derivation_context_unique htype hterm _ h m hm).
Qed.

(** The branches walk. *)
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
    (hctx : ContextNormalUnique) j (h : normal_derivation Σ j) :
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
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) : BranchesNormalUnique.
Proof.
  intros Γ ci md id p k ctors brs n m h hm.
  exact (normal_derivation_branches_unique htype hterm
    (context_unique_of_type_term_unique htype hterm) _ h m hm).
Qed.

(** The fixpoint block walk. *)
Definition MfixNormalUnique : Type :=
  forall Γ Ξ defs n m,
    deep_mfix Σ Γ Ξ defs n -> deep_mfix Σ Γ Ξ defs m ->
    normal_form_eqb Σ n m = true.

Definition mfix_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      forall m, deep_mfix Σ Γ Ξ defs m -> normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_mfix_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : normal_derivation Σ j) : mfix_unique_property j.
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

(** The last type former, which reads its arguments off the walk above. *)
Lemma type_whnf_ind_unique (hargs : ArgsNormalUnique) Γ i u args n m S S' :
  deep_type_whnf Σ Γ (tInd i u args) n S ->
  deep_type_whnf Σ Γ (tInd i u args) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : normal_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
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

Lemma type_ind_unique (hargs : ArgsNormalUnique) Γ i u args n m S S' :
  deep_type Σ Γ (tInd i u args) n S ->
  deep_type Σ Γ (tInd i u args) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_value_former Γ (tInd i u args) A' eq_refl h1_1) as ->.
  pose proof (red_from_value_former Γ (tInd i u args) A'0 eq_refl h'1_1) as ->.
  exact (type_whnf_ind_unique hargs _ _ _ _ _ _ _ _ h2 h'2).
Qed.


(** Everything the two contractions of an irrelevant case compare agrees. *)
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

(** A neutral has at most one form.  Stated here because the type level needs
    it: a neutral TYPE is normalized by the neutral rule alone. *)
Definition NeutralNormalUnique : Type :=
  forall Γ t A B n m s s',
    deep_neutral Σ Γ t n A s -> deep_neutral Σ Γ t m B s' ->
    normal_form_eqb Σ n m = true.

Lemma type_whnf_neutral_unique (hneutral : NeutralNormalUnique)
    Γ A n m s s' :
  whne Σ Γ A -> deep_type_whnf Σ Γ A n s -> deep_type_whnf Σ Γ A m s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hw h h'. depelim h; depelim h'.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv).
  all: try (exfalso; eapply whne_not_up; exact hw).
  exact (hneutral _ _ _ _ _ _ _ _ h3 h'3).
Qed.

(** * The irrelevant case guard is consistent

    The one overlap the value argument does not settle: [dn_whne_case_irrel]
    records unequal branch type forms while [dn_iota_irrel] contracts when they
    compare equal, and the two rules carry different normalizations of the same
    two types.  Uniqueness of type normal forms is exactly what makes the two
    answers agree. *)
Lemma irrelevant_case_guard_unique_local
    {Γ ci p c brs} (d d' : irrelevant_case_data Σ Γ ci p c brs)
    nl nr nl' nr' :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  deep_type Σ (ic_context d') (ic_left d') nl' p.(psort) ->
  deep_type Σ (ic_context d') (ic_right d') nr' p.(psort) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = normal_case_guard Σ (ic_cdecl d') nl' nr'.
Proof.
  intros luniq runiq hl' hr'.
  rw (ic_context_unique d' d) (ic_left_unique d' d) in hl'.
  rw (ic_context_unique d' d) (ic_right_unique d' d) in hr'.
  apply normal_case_guard_compat.
  - destruct (ic_components_unique d d') as [[[emd eid] ecd] ebr]. now rw ecd.
  - exact (normal_form_eqb_compat _ _ _ _ _ (luniq _ _ hl') (runiq _ _ hr')).
Qed.

Definition IrrelevantCaseGuardConsistent : Type :=
  forall Γ ci p c brs
    (d d' : irrelevant_case_data Σ Γ ci p c brs) nl nr nl' nr',
    deep_type Σ (ic_context d) (ic_left d) nl p.(psort) ->
    deep_type Σ (ic_context d) (ic_right d) nr p.(psort) ->
    deep_type Σ (ic_context d') (ic_left d') nl' p.(psort) ->
    deep_type Σ (ic_context d') (ic_right d') nr' p.(psort) ->
    normal_case_guard Σ (ic_cdecl d) nl nr = normal_case_guard Σ (ic_cdecl d') nl' nr'.

Lemma irrelevant_case_guard_unique (htype : TypeNormalUnique) :
    IrrelevantCaseGuardConsistent.
Proof.
  intros Γ ci p c brs d d' nl nr nl' nr' hl hr hl' hr'.
  eapply irrelevant_case_guard_unique_local; [| |exact hl'|exact hr'];
    intros m s' hm; eapply htype; eassumption.
Qed.

(** * A weak head neutral does not step

    With the guard consistent, every overlap between a neutral and a
    contraction is settled syntactically.  The computational relation needs no
    typing here at all: where the certificate rules carry a typing and
    [is_relevant] of the recursive argument, these carry [isSortRel] of the
    annotation, so the stuck fixpoint and the reducible one clash on
    [Relevant = Irrelevant] directly. *)
Definition whne_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall u, whred1 Σ Γ t u -> False
  | _ => unit
  end.

Lemma normal_derivation_whne_no_step
    (hguard : IrrelevantCaseGuardConsistent) j
    (h : normal_derivation Σ j) : whne_step_property j.
Proof.
  induction h; cbn [whne_step_property] in *; try exact tt.
  all: intros w hu.
  (* the three fixpoint neutrals are settled BEFORE the inversion, because the
     application congruence hides the fixpoint rule one spine down and carries
     none of its premises *)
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
        as [a0 [hnth [hrel _]]].
      rw e0 in hnth. noconf hnth. congruence. }
  (* the four quotient neutrals likewise: the step names the matched node,
     which is the one the neutral rule holds stuck or irrelevant *)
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
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [noconf hnth|congruence]. congruence. }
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
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [congruence|noconf hnth]. congruence. }
  all: depelim hu.
  all: try quot_eliminator_absurd.
  all: try (exfalso; match goal with
    | W : normal_derivation Σ (nj_whne _ _) |- _ =>
        pose proof (whne_not_value_former _ _ W) as hw; discriminate hw
    end).
  all: try relevance_clash.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try congruence.
  all: try (now eapply IHh; eassumption).
  all: try head_absurd.
  all: try solve [exfalso; eapply whne_not_upA; eassumption].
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
    pose proof (hguard _ _ _ _ _ d0 d _ _ _ _ hu1 hu2 h1 h2) as hg.
    congruence.
Qed.

Corollary whne_no_step_of_guard (hguard : IrrelevantCaseGuardConsistent) :
  whne_no_step.
Proof.
  intros Γ t u h hs.
  exact (normal_derivation_whne_no_step hguard _ h u hs).
Qed.

Lemma red_from_whnf_of_guard (hguard : IrrelevantCaseGuardConsistent) Γ t u :
  whnf Σ Γ t -> whred Σ Γ t u -> u = t.
Proof.
  intros hw hr. depelim hr; [reflexivity|].
  exfalso.
  exact (whnf_no_step_of_whne (whne_no_step_of_guard hguard) _ _ _ hw hr1).
Qed.

Corollary whne_no_step_of_unique (htype : TypeNormalUnique) : whne_no_step.
Proof. exact (whne_no_step_of_guard (irrelevant_case_guard_unique htype)). Qed.


(** A spine of no arguments records no forms, which the simultaneous induction
    needs where a neutral's spine is empty. *)
Definition spine_nil_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine _ _ _ [] n _ => n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_spine_nil_form j (h : normal_derivation Σ j) :
    spine_nil_form_property j.
Proof.
  induction h; cbn [spine_nil_form_property] in *; try exact tt.
  reflexivity.
Qed.


(** * A contraction's redex is not weak head normal

    One lemma per contraction rule, each a short inversion of [whnf] against
    the node the rule matched.  The two fixpoint ones are where the certificate
    development needs a typing: it compares the relevance of the recursive
    argument's TYPE, and reads [term_relevance_unique] to do so.  Here the
    relevance sits on the annotation, so the stuck rule and the contraction
    clash on [Relevant = Irrelevant] and nothing else is needed. *)
Lemma irrelevant_iota_not_whne_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = true ->
  whne Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros luniq runiq eguard hw. depelim hw.
  all: try (exact (relevance_absurd d0 (ic_declared d) e (ic_relevance d))).
  all: try (pose proof (ic_one_branch d) as eb; congruence).
  all: try head_absurd.
  pose proof (irrelevant_case_guard_unique_local d d0 nl nr nl0 nr0
    luniq runiq hw1 hw2) as eg.
  congruence.
Qed.

Lemma irrelevant_iota_not_whnf_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = true ->
  whnf Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros luniq runiq eguard hw. depelim hw.
  all: try head_absurd.
  exact (irrelevant_iota_not_whne_local d nl nr luniq runiq eguard hw).
Qed.

Lemma irrelevant_case_stuck_no_step_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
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
  pose proof (irrelevant_case_guard_unique_local d d0 nl nr nl0 nr0
    luniq runiq hs1 hs2) as eg.
  congruence.
Qed.

Lemma relevant_iota_not_whnf Γ ci p k u args brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  whnf Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) -> False.
Proof.
  intros hd hr hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv).
  all: try (exact (relevance_absurd hd (ic_declared d) hr (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try head_absurd.
Qed.

Lemma constructor_projection_not_whnf Γ p u pars s u' args :
  whnf Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) -> False.
Proof.
  intro hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv).
  all: try head_absurd.
Qed.

Lemma cofix_projection_not_whnf Γ p u pars s mfix idx args :
  whnf Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) -> False.
Proof.
  intro hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try head_absurd.
Qed.

Lemma relevant_cofix_case_not_whnf Γ ci p mfix idx args brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  whnf Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) -> False.
Proof.
  intros hd hr hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try (exact (relevance_absurd hd (ic_declared d) hr (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try head_absurd.
Qed.

Lemma relevant_case_not_whnf_of_scrutinee Γ ci p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  (whnf Σ Γ c -> False) -> whnf Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros hd hr hc hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try (exact (relevance_absurd hd (ic_declared d) hr (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try (exact (hc (dn_whnf_ne Σ Γ c hw))).
  all: try head_absurd.
Qed.

Lemma projection_not_whnf_of_scrutinee Γ p u pars s c :
  (whnf Σ Γ c -> False) -> whnf Σ Γ (tProj p u pars s c) -> False.
Proof.
  intros hc hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try (exact (hc (dn_whnf_ne Σ Γ c hw))).
  all: try head_absurd.
Qed.

Lemma beta_not_whnf Γ na sa sb A B na' sa' sb' A' B' b a :
  whnf Σ Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a) -> False.
Proof.
  intro hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv).
  all: try head_absurd.
Qed.

Lemma zeta_not_whnf Γ na sb b B t T :
  whnf Σ Γ (tLetIn na sb b B t T) -> False.
Proof.
  intro hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try head_absurd.
Qed.

Lemma application_whnf_function Γ na sa sb A B f a :
  whnf Σ Γ (tApp na sa sb A B f a) -> whnf Σ Γ f.
Proof.
  intro hw. depelim hw.
  2:{ (* an application whose head is a cofixpoint block: so is its function *)
      pose proof (mkApps_tApp_inj (tCoFix mfix idx) args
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
  (whnf Σ Γ f -> False) -> whnf Σ Γ (tApp na sa sb A B f a) -> False.
Proof.
  intros hf hw. exact (hf (application_whnf_function _ _ _ _ _ _ _ _ hw)).
Qed.

Lemma delta_not_whnf Γ c u decl body :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  whnf Σ Γ (tConst c u) -> False.
Proof.
  intros hd hb hw. depelim hw.
  all: try head_absurd.
  depelim hw.
  all: try head_absurd.
  pose proof hd as dg. pose proof d as dg0.
  unshelve eapply declared_constant_to_gen in dg, dg0; tea.
  rw (declared_constant_inj _ _ dg dg0) in hb. congruence.
Qed.

Lemma fix_contraction_not_whnf Γ mfix idx args narg fn a :
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant ->
  whnf Σ Γ (mkApps (tFix mfix idx) args) -> False.
Proof.
  intros hunf hcon hnth hrel hw. depelim hw.
  all: try (depelim hw).
  all: try head_absurd.
  all: try discriminate.
  - apply (f_equal head) in H.
    rw head_mkApps (head_tapp (mk_app_annot na sA sB A B a0) f) in H.
    unfold isFixApp in e. rw -H in e. discriminate e.
  - replace (tFix mfix0 idx0) with (mkApps (tFix mfix0 idx0) []) in H
      by reflexivity.
    apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    noconf he. subst args. rw nth_error_nil in hnth. discriminate hnth.
  - apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw nth_error_map hnth in e0. discriminate e0.
  - apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw nth_error_map hnth in e0. noconf e0.
    unfold is_constructor in hcon. rw nth_error_map hnth in hcon.
    cbn in hcon.
    pose proof (whne_not_value_former _ _ hw) as hv.
    pose proof (isConstruct_app_value_former _ hcon) as hc.
    congruence.
  - apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw hnth in e0. noconf e0. congruence.
Qed.

Lemma fix_argument_not_whnf Γ mfix idx pre a suffix narg fn :
  unfold_fix mfix idx = Some (narg, fn) ->
  #|pre| = narg -> isSortRel a.(aa_sdom) Relevant ->
  (whnf Σ Γ a.(aa_arg) -> False) ->
  whnf Σ Γ (mkApps (tFix mfix idx) (pre ++ a :: suffix)) -> False.
Proof.
  intros hunf hpre hrel hstep hw. depelim hw.
  all: try (depelim hw).
  all: try head_absurd.
  all: try discriminate.
  - apply (f_equal head) in H.
    rw head_mkApps (head_tapp (mk_app_annot na sA sB A B a0) f) in H.
    unfold isFixApp in e. rw -H in e. discriminate e.
  - replace (tFix mfix0 idx0) with (mkApps (tFix mfix0 idx0) []) in H
      by reflexivity.
    apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    destruct pre; discriminate ha.
  - apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg)
      with (Some a.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    discriminate e0.
  - apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg)
      with (Some a.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    noconf e0. exact (hstep (dn_whnf_ne Σ Γ _ hw)).
  - apply mkApps_notApp_inj in H as [he ha]; [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (pre ++ a :: suffix) narg) with (Some a) in e0.
    2:{ rw nth_error_app_ge; [lia|]. rw hpre Nat.sub_diag. reflexivity. }
    noconf e0. congruence.
Qed.

(** The quotient counterparts: a weak head normal form of the redex would be
    a neutral by the application congruence, which the side condition stops,
    or by one of the quotient neutral rules, which hold the matched node stuck
    or irrelevant where the step has it a [Quot.mk] spine, or stepping, and
    relevant. *)
Ltac quot_spine_not_whnf hw :=
  depelim hw; try (depelim hw); try head_absurd; try discriminate;
  annot_eta; try quot_eliminator_absurd; try congruence.

Lemma quot_lift_contraction_not_whnf Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6
    m1 m2 m3 :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  isSortRel n6.(aa_sdom) Relevant ->
  whnf Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) -> False.
Proof.
  intros d hk dmk hmk hspine hrel hw. quot_spine_not_whnf hw.
  rw hspine (quot_mk_spineb_true dmk hmk) in e0. discriminate e0.
Qed.

Lemma quot_lift_argument_not_whnf Γ lift u decl n1 n2 n3 n4 n5 n6 :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  isSortRel n6.(aa_sdom) Relevant ->
  (whnf Σ Γ n6.(aa_arg) -> False) ->
  whnf Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) -> False.
Proof.
  intros d hk hrel hstep hw. quot_spine_not_whnf hw.
  exact (hstep (dn_whnf_ne _ _ _ hw)).
Qed.

Lemma quot_ind_contraction_not_whnf Γ ind u decl mk u' decl' n1 n2 n3 n4 n5
    m1 m2 m3 :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  principal_annotsb decl'.(cst_type)@[u'] [m1; m2; m3] = true ->
  isSortRel n5.(aa_sdom) Relevant ->
  whnf Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) -> False.
Proof.
  intros d hk dmk hmk hspine hprin hrel hw. quot_spine_not_whnf hw.
  rw hspine (quot_mk_principal_spineb_eq dmk hmk) hprin in e0. discriminate e0.
Qed.

Lemma quot_ind_argument_not_whnf Γ ind u decl n1 n2 n3 n4 n5 :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  isSortRel n5.(aa_sdom) Relevant ->
  (whnf Σ Γ n5.(aa_arg) -> False) ->
  whnf Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) -> False.
Proof.
  intros d hk hrel hstep hw. quot_spine_not_whnf hw.
  exact (hstep (dn_whnf_ne _ _ _ hw)).
Qed.

(** A neutral is weak head neutral, hence not a value former. *)
Definition neutral_whne_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ _ _ => normal_derivation Σ (nj_whne Γ t)
  | _ => unit
  end.

Lemma normal_derivation_neutral_whne {j} (h : normal_derivation Σ j) :
  neutral_whne_property j.
Proof.
  induction h; cbn [neutral_whne_property] in *; try exact tt; try assumption.
  2:{ eapply dn_whne_case_empty; try eassumption; reflexivity. }
  eapply dn_whne_case_irrel; eassumption.
Qed.

Lemma neutral_not_value_former Γ t n A s :
  deep_neutral Σ Γ t n A s -> value_former t = false.
Proof.
  intro h. exact (whne_not_value_former _ _ (normal_derivation_neutral_whne h)).
Qed.

(** * Joinability of two weak head reductions

    The relation the neutral and spine cases of the induction carry instead of
    an equality of types: two types a neutral is read at reduce to one term. *)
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



(** Two sorts that compare equal are both propositions or neither is.  This is
    what tells the proof rule from the reduction rule: the certificate relation
    reads the two sorts off typing premises and uses unicity of typing, while
    here they are the annotations the two derivations record for the TYPE. *)
Lemma normal_sort_eqb_is_prop s s' :
  normal_sort_eqb Σ s s' = true -> Sort.is_sprop s = Sort.is_sprop s'.
Proof.
  intro e. apply normal_sort_eqb_spec in e.
  destruct s, s'; cbn in e |- *; try now idtac.
Qed.

(** Every weak head normal form of a term carries the weak head normalization
    of its type, built from the parts where the eta rule does not store it. *)
Definition normal_whnf_type_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal_whnf Γ t n A nA s => normal_derivation Σ (nj_type_whnf Γ A nA s)
  | _ => unit
  end.

Lemma normal_derivation_normal_whnf_type {j} (h : normal_derivation Σ j) :
  normal_whnf_type_property j.
Proof.
  induction h; cbn [normal_whnf_type_property] in *; try exact tt;
    try assumption.
  all: first [eapply dn_type_prod; eassumption | eapply dn_type_up; eassumption].
Qed.

(** Inversions for the lift rules: a lifted type, a lifted code and a term at
    a lifted type each have one rule. *)
Lemma type_whnf_up_inv {Γ s s' A m S} :
  deep_type_whnf Σ Γ (tUp s s' A) m S ->
  {nA' & ((m = nf_up s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_type_whnf Σ Γ A nA' s}.
Proof.
  unfold deep_type_whnf. intros h. depelim h.
  all: try (exfalso; eapply whne_not_up; eassumption).
  eexists; split; [split; [reflexivity|assumption]|assumption].
Qed.

Lemma normal_whnf_up_inv {Γ s s' A m S mA U} :
  deep_normal_whnf Σ Γ (tUp s s' A) m (tSort S) mA U ->
  {nA' & ((m = nf_up s s' nA') × (mA = nfSort S))
    × (deep_type_whnf Σ Γ (tSort S) (nfSort S) U × deep_type_whnf Σ Γ A nA' s)}.
Proof.
  unfold deep_normal_whnf. intros h. depelim h.
  all: try (exfalso; match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    exact (whne_not_up _ _ _ _ (normal_derivation_neutral_whne H)) end).
  eexists; split; [split; reflexivity|split; assumption].
Qed.

Lemma normal_whnf_at_up_inv {Γ t n s s' A mA S} :
  deep_normal_whnf Σ Γ t n (tUp s s' A) mA S ->
  {nA' & ((mA = nf_up s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_normal_whnf Σ Γ t n A nA' s}.
Proof.
  unfold deep_normal_whnf. intros h. depelim h.
  all: try (cbn in *; contradiction).
  all: try (exfalso; match goal with H : _ = prim_type _ _ |- _ => prim_type_absurd H end).
  eexists; split; [split; [reflexivity|assumption]|assumption].
Qed.

(** A neutral's normal form is neither a sort nor a lift. *)
Definition neutral_not_sort_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ _ n _ _ =>
      match n with nfSort _ | nfUp _ _ _ => False | _ => True end
  | _ => unit
  end.

Lemma normal_derivation_neutral_not_sort j (h : normal_derivation Σ j) :
  neutral_not_sort_property j.
Proof. induction h; cbn in *; first [exact tt|exact I|assumption]. Qed.

(** Two normal types that are sorts up to lifts and compare equal record
    equal sorts. *)
Lemma el_sort_eqb_trans u u' s s' sx x sy y :
  normal_type_el_eqb Σ u (nfSort s) sx x = true ->
  normal_type_el_eqb Σ u' (nfSort s') sy y = true ->
  normal_form_eqb Σ x y = true -> normal_sort_eqb Σ s s' = true.
Proof.
  induction x in sx, sy, y |- *; destruct y; intros h1 h2 h3.
  all: rw ?normal_type_el_eqb_up_r in h1, h2.
  all: cbn [normal_form_eqb] in h3; try discriminate h3.
  all: try (cbn in h1; apply andb_true_iff in h1; destruct h1 as [_ h1]; discriminate h1).
  all: try (cbn in h2; apply andb_true_iff in h2; destruct h2 as [_ h2]; discriminate h2).
  - cbn in h1, h2.
    apply andb_true_iff in h1; destruct h1 as [_ h1].
    apply andb_true_iff in h2; destruct h2 as [_ h2].
    eapply normal_sort_eqb_trans; [exact h1|].
    eapply normal_sort_eqb_trans; [exact h3|].
    now apply normal_sort_eqb_sym.
  - repeat (apply andb_true_iff in h3 as [h3 ?]).
    eapply IHx; eassumption.
Qed.

(** A weak head normal type whose normal form is a sort up to lifts takes no
    step: it is a sort or a stuck lift of a sort. *)
Lemma whnf_sort_type_no_step Γ W n S s u :
  whnf Σ Γ W -> deep_type_whnf Σ Γ W n S ->
  normal_type_el_eqb Σ (Sort.super s) (nfSort s) S n = true ->
  whred1 Σ Γ W u -> False.
Proof.
  unfold deep_type_whnf. intros hw ht he hs. depelim ht.
  all: try (cbn in he; apply andb_true_iff in he; destruct he as [_ he]; discriminate he).
  all: try (pose proof (step_not_value_former _ _ _ hs) as hv; discriminate hv).
  - match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_not_sort _ H) as hn end.
    cbn in hn. match type of hn with match ?x with _ => _ end => destruct x end;
      cbn in hn; try contradiction; cbn in he;
      apply andb_true_iff in he; destruct he as [_ he]; discriminate he.
  - rw el_gen_nf_up_r in he.
    pose proof (whnf_up_body _ _ _ _ hw) as hb'.
    destruct (whred1_up_inv _ _ _ _ _ hs) as [[e'|hb]|[A' hA]].
    + congruence.
    + destruct A; cbn in hb, hb'; contradiction.
    + depelim ht; cbn in hb'; try contradiction.
      all: try (cbn in he; apply andb_true_iff in he; destruct he as [_ he]; discriminate he).
      all: try (pose proof (step_not_value_former _ _ _ hA) as hv;
        discriminate hv).
      match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        pose proof (normal_derivation_neutral_not_sort _ H) as hn end.
      cbn in hn. match type of hn with match ?x with _ => _ end => destruct x end;
        cbn in hn; try contradiction; cbn in he;
        apply andb_true_iff in he; destruct he as [_ he]; discriminate he.
Qed.
(** Such a type is neither an inductive nor a lift of one, so a term equal to
    it up to [strip_ind_up] is the type itself. *)
Lemma whnf_sort_type_strip Γ W n S s C :
  deep_type_whnf Σ Γ W n S ->
  normal_type_el_eqb Σ (Sort.super s) (nfSort s) S n = true ->
  strip_ind_up C = strip_ind_up W -> C = W.
Proof.
  intros ht he e.
  assert (hI : forall S' n' i u args,
    deep_type_whnf Σ Γ (tInd i u args) n' S' ->
    normal_type_el_eqb Σ (Sort.super s) (nfSort s) S' n' = true -> False).
  { clear. intros S' n' i u args h he'. unfold deep_type_whnf in h. depelim h.
    all: try (cbn in he'; apply andb_true_iff in he'; destruct he' as [_ he'];
      discriminate he').
    all: try (match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_not_value_former _ _ _ _ _ H) as hv; discriminate hv end). }
  destruct (strip_ind_up_cases W) as [(a & b & i & u & args & ->)|eW].
  - exfalso. clear e. unfold deep_type_whnf in ht. depelim ht.
    all: try (match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_whne H) as hw;
      exact (whne_not_up _ _ _ _ hw) end).
    rw el_gen_nf_up_r in he. exact (hI _ _ _ _ _ ht he).
  - rw eW in e. destruct (strip_ind_up_cases C) as [(a & b & i & u & args & ->)|eC].
    + cbn in e. subst W. exfalso. exact (hI _ _ _ _ _ ht he).
    + rw eC in e. exact e.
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
      × (forall v, whred Σ Γ t v -> whred Σ Γ v u + whred Σ Γ u v)
  | nj_red_type Γ A A' _ =>
      (forall A'' s', deep_red_type Σ Γ A A'' s' -> A' = A'')
      × (forall v, whred Σ Γ A v -> whred Σ Γ v A' + whred Σ Γ A' v)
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
        normal_form_eqb Σ n m = true × neutral_types_related Γ A B
  | nj_spine Γ h T args n U =>
      forall m V, deep_spine Σ Γ h T args m V ->
        normal_form_eqb Σ n m = true × U = V
  | nj_args Γ args Δ n =>
      forall m, deep_args Σ Γ args Δ m -> normal_form_eqb Σ n m = true
  | nj_prims Γ A nA s values n =>
      forall mA s' m, deep_prims Σ Γ A mA s' values m -> normal_form_eqb Σ n m = true
  | nj_context Γ Δ n =>
      forall m, deep_context Σ Γ Δ m -> normal_form_eqb Σ n m = true
  | nj_branches Γ ci md id p k ctors brs n =>
      forall m, deep_branches Σ Γ ci md id p k ctors brs m ->
        normal_form_eqb Σ n m = true
  | nj_mfix Γ Ξ defs n =>
      forall m, deep_mfix Σ Γ Ξ defs m -> normal_form_eqb Σ n m = true
  end.


Theorem normal_derivation_determinism j
    (h : normal_derivation Σ j) : determinism_property j.
Proof.
  induction h; cbn [determinism_property] in *; try exact tt.
  (* The step and reduction judgements carry a second component: a step of the
     derivation at hand is the only one of its source, and a reduction of the
     derivation at hand is comparable with every reduction of its source.
     They are set aside here and proved at the end, so that the rest of the
     proof reads the first components under their usual names. *)
  all: repeat match goal with
    | IH : (_ -> False) × (forall v, _ -> _ = v) |- _ =>
        let u := fresh IH "u" in destruct IH as [IH u]
    | IH : (forall v, (forall w, _ -> False) -> _ -> _ -> _ = v) × _ |- _ =>
        let u := fresh IH "p" in destruct IH as [IH u]
    | IH : (forall A'' s', _ -> _ = A'') × _ |- _ =>
        let u := fresh IH "p" in destruct IH as [IH u]
    end.
  all: try match goal with
    | |- (_ -> False) × (forall v, _ -> _ = v) => split; [|shelve]
    | |- (forall v, (forall w, _ -> False) -> _ -> _ -> _ = v) × _ =>
        split; [|shelve]
    | |- (forall A'' s', _ -> _ = A'') × _ => split; [|shelve]
    end.
  all: try solve [intro hw; eapply beta_not_whnf; exact hw].
  all: try solve [intro hw; eapply zeta_not_whnf; exact hw].
  all: try solve [intro hw; eapply delta_not_whnf; eassumption].
  all: try solve [intro hw; eapply (fix_contraction_not_whnf);
    eassumption].
  all: try solve [intro hw; eapply (fix_argument_not_whnf);
    eassumption].
  all: try solve [intro hw; eapply quot_lift_contraction_not_whnf;
    [| | | | | |exact hw]; [| | | |eassumption|]; eassumption].
  all: try solve [intro hw; eapply quot_ind_contraction_not_whnf;
    [| | | | | | |exact hw]; [| | | |eassumption| |]; eassumption].
  all: try solve [intro hw; eapply quot_lift_argument_not_whnf;
    [eassumption|eassumption|eassumption|exact IHh|exact hw]].
  all: try solve [intro hw; eapply quot_ind_argument_not_whnf;
    [eassumption|eassumption|eassumption|exact IHh|exact hw]].
  all: try solve [intro hw; eapply relevant_iota_not_whnf; eassumption].
  all: try solve [intro hw; eapply (irrelevant_iota_not_whnf_local);
    eassumption].
  all: try solve [intro hw;
    eapply (irrelevant_iota_not_whnf_local d nl nr);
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
  all: try solve [intro hw; depelim hw; try head_absurd; depelim hw;
    try head_absurd; congruence].
  (* the rule that makes a cofixpoint application weak head normal has no
     certificate counterpart, so it leaves one goal of its own *)
  all: try solve [intros u hu; exact (step_not_mkApps_cofix _ _ _ _ _ hu)].
  all: try solve [intros u hu;
    pose proof (step_not_value_former _ _ _ hu) as hv;
    discriminate hv].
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
    eapply (irrelevant_case_stuck_no_step_local);
    eassumption].
  all: try solve [intros w hu;
    eapply (irrelevant_case_stuck_no_step_local d nl nr);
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
      all: try quot_eliminator_absurd.
      all: try solve [exfalso; eapply whne_not_upA; eassumption].
      all: apply (f_equal head) in H;
        rw (head_tapp (mk_app_annot na sA sB A B a) f) head_mkApps in H;
        unfold isFixApp in e; rw H in e; discriminate e. }
  1:{ intros w hu; depelim hu; try relevance_clash;
      try head_absurd; try congruence;
      try (exfalso; eapply IHh; eassumption).
      all: try (pose proof (whne_not_value_former _ _ h) as hv;
        discriminate hv).
      all: try (exfalso; eapply whne_not_mkApps_cofix; eassumption).
      all: try (exfalso; eapply IHh; eassumption).
      all: try (exact (relevance_absurd d (ic_declared d0) e
        (ic_relevance d0))). }
  1:{ intros w hu; depelim hu; try head_absurd;
      try congruence; try relevance_clash.
      all: try (match goal with
        | D : irrelevant_case_data _ _ _ _ _ ?brs,
          E : ?brs = [] |- _ =>
            pose proof (ic_one_branch D) as eb; congruence
        end).
      all: exact (relevance_absurd d0 d e2 e). }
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
        as [a0 [hnth [hrel _]]].
      rw e0 in hnth. noconf hnth. congruence. }
  (* the four quotient neutrals, as in [normal_derivation_whne_no_step] *)
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [noconf hnth|congruence].
      destruct hcase as [[mk [u' [decl' [m1 [m2 [m3 [[[dmk hmk] hspine] hprin]]]]]]]|[a' hstep]];
        [|exact (IHh _ hstep)].
      rw hspine (quot_mk_spineb_true dmk hmk) in e0. discriminate e0. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [noconf hnth|congruence]. congruence. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [congruence|noconf hnth].
      destruct hcase as [[mk [u' [decl' [m1 [m2 [m3 [[[dmk hmk] hspine] hprin]]]]]]]|[a' hstep]];
        [|exact (IHh _ hstep)].
      rw hspine (quot_mk_principal_spineb_eq dmk hmk) (hprin eq_refl) in e0. discriminate e0. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_quot _ hu _ _ _ _ eq_refl d
                  (fun d' hd' => declared_constant_unique d hd')
                  (quot_constant_body d e))
        as [m [[[hk hm]|[hk hm]] [a [[hnth hrel] hcase]]]]; subst m; cbn in hnth;
        [congruence|noconf hnth]. congruence. }
  1: exact IHh.
  1:{ intros A'' s' hr. depelim hr.
      eapply IHh1; [exact IHh2|eassumption|eassumption]. }
  1:{ intros t'' s' hr. depelim hr.
      eapply IHh1; [exact IHh2|eassumption|eassumption]. }
  1:{ intros m s' hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      assert (A' = A'0) as -> by (eapply IHh1; eassumption).
      eapply IHh2; eassumption. }
  1:{ intros m s' hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      - split; [apply normal_form_eqb_refl|].
        eapply normal_sort_eqb_trans;
          [eassumption|apply normal_sort_eqb_sym; eassumption].
      - exfalso.
        match goal with
        | H : normal_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s' hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      - destruct (IHh1 _ _ hm1) as [ea _].
        destruct (IHh2 _ _ hm2) as [eb _].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
          reflexivity.
        + eapply normal_sort_eqb_trans;
            [eassumption|apply normal_sort_eqb_sym; eassumption].
      - exfalso.
        match goal with
        | H : normal_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s' hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      all: try (exfalso;
        match goal with
        | H : normal_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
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
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      all: try (exfalso;
        match goal with
        | H : normal_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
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
      try (pose proof (whne_not_value_former _ _ h2) as hv;
        discriminate hv);
      try (exfalso; eapply whne_not_up; exact h2).
      destruct (IHh3 _ _ _ hm3) as [en ej].
      split; [exact en|].
      (* the competitor's inferred type reduces to a whnf [W0] that is a
         sort up to lifts, hence takes no step; the joint reduct [C] of the
         two inferred types is then [W0] or reduces to it *)
      depelim hm1. depelim hm1_1.
      rename hm1_1_1 into hr0, hm1_1_2 into hw0, hm1_2 into ht0.
      assert (hA' : whred Σ Γ A' A'1).
      { destruct (ej _ hr0) as (C & D & hC1 & hD & eCD).
        depelim hD.
        - rw -(whnf_sort_type_strip _ _ _ _ _ _ ht0 e0 eCD). exact hC1.
        - exfalso. eapply whnf_sort_type_no_step; eassumption. }
      destruct (IHh1 _ _ (dn_type_red Σ _ _ _ _ _
        (dn_red_type Σ _ _ _ _ hA' hw0) ht0)) as [eA _].
      exact (el_sort_eqb_trans _ _ _ _ _ _ _ _ e e0 eA). }
  1:{ (* the type's own normalization is what tells the proof rule from this
         one: the certificate relation reads it off a typing premise, here it
         is the sort the two derivations record for the TYPE *)
      assert (hsnd : forall mA s', deep_type Σ Γ A mA s' ->
        normal_form_eqb Σ nA mA = true × normal_sort_eqb Σ s s' = true).
      { intros mA s' hm. depelim hm.
        all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
        assert (A' = A'0) as ea by (eapply IHh1; eassumption).
        subst A'0. exact (snd IHh3 _ _ hm2). }
      split; [|exact hsnd].
      intros m mA s' hm. depelim hm.
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      - assert (A' = A'0) as ea by (eapply IHh1; eassumption).
        subst A'0.
        assert (t' = t'0) as et by (eapply IHh2; eassumption).
        subst t'0.
        exact (fst IHh3 _ _ _ hm3).
      - exfalso.
        pose proof (normal_sort_eqb_is_prop _ _ (snd (hsnd _ _ hm))) as eip.
        cbn in eip. congruence. }
  1:{ split.
      - intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
        + exfalso.
          pose proof (normal_derivation_normal_whnf_type hm3) as htw.
          cbn [normal_whnf_type_property] in htw.
          pose proof (IHh _ _ (dn_type_red Σ Γ A _ mA s' hm1 htw)) as ep.
          pose proof (normal_sort_eqb_is_prop _ _ (snd ep)) as eip.
          cbn in eip. congruence.
        + destruct (IHh _ _ hm) as [en es].
          cbn [normal_form_eqb].
          split; [exact en|split; [exact en|apply normal_sort_eqb_refl]].
      - intros mA s' hm. exact (IHh _ _ hm). }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      - destruct (IHh _ _ hm) as [_ es].
        split; [apply normal_form_eqb_refl|].
        split; [apply normal_form_eqb_refl|exact es].
      - exfalso.
        match goal with
        | H : normal_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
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
        | H : normal_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  (* function eta.  The computational rule asks the function to be weak head
     normal where the certificate one asks for its typing, so every induction
     hypothesis and every premise of the other derivation is one further
     along. *)
  1:{ split.
      - intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
        + destruct (IHh2 _ _ hm2) as [ea _].
          destruct (IHh3 _ _ hm3) as [eb _].
          destruct (fst IHh4 _ _ _ hm4) as [ef _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) ef
              (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
            reflexivity.
          * split.
            -- cbn [normal_form_eqb].
               rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
               reflexivity.
            -- eapply normal_sort_eqb_trans;
                 [eassumption|apply normal_sort_eqb_sym; eassumption].
        + exfalso. exact y.
      - (* here the other derivation is the PRODUCT's own normalization, whose
           premises are not shifted *)
        intros mA s' hm. depelim hm.
        all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
        + destruct (IHh2 _ _ hm1) as [ea _].
          destruct (IHh3 _ _ hm2) as [eb _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
            reflexivity.
          * eapply normal_sort_eqb_trans;
              [eassumption|apply normal_sort_eqb_sym; eassumption].
        + exfalso.
          match goal with
          | H : normal_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
            pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
            discriminate hv
          end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      all: try (exfalso;
        match goal with
        | H : normal_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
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
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      all: try (exfalso;
        match goal with
        | H : normal_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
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
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
        all: try (match goal with h1 : primitive_constant _ ?t = Some ?c, h2 : primitive_constant _ ?t = Some ?c0 |- _ => assert (c = c0) by congruence; subst c0 end).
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
        | H : normal_derivation Σ (nj_neutral _ (tConstruct _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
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
        | H : normal_derivation Σ (nj_neutral _ (tConstruct _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = prim_type _ _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (neutral_not_value_former _ _ _ _ _ H) as hv; cbn in hv; discriminate hv
          | H : normal_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : normal_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              unfold_prim_type H; injection H as H; try subst c0
          end).
        all: try (match goal with h1 : primitive_constant _ ?t = Some ?c, h2 : primitive_constant _ ?t = Some ?c0 |- _ => assert (c = c0) by congruence; subst c0 end).
        destruct (IHh _ _ hm) as [en es]. cbn [normal_form_eqb].
        first [rw eqb_refl|rw prim_string_eqb_refl]. rw en es. repeat split. }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = prim_type _ _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (neutral_not_value_former _ _ _ _ _ H) as hv; cbn in hv; discriminate hv
          | H : normal_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : normal_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              unfold_prim_type H; injection H as H; try subst c0
          end).
        all: try (match goal with h1 : primitive_constant _ ?t = Some ?c, h2 : primitive_constant _ ?t = Some ?c0 |- _ => assert (c = c0) by congruence; subst c0 end).
        destruct (IHh _ _ hm) as [en es]. cbn [normal_form_eqb].
        first [rw eqb_refl|rw prim_string_eqb_refl]. rw en es. repeat split. }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = prim_type _ _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (neutral_not_value_former _ _ _ _ _ H) as hv; cbn in hv; discriminate hv
          | H : normal_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : normal_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              unfold_prim_type H; injection H as H; try subst c0
          end).
        all: try (match goal with h1 : primitive_constant _ ?t = Some ?c, h2 : primitive_constant _ ?t = Some ?c0 |- _ => assert (c = c0) by congruence; subst c0 end).
        destruct (IHh _ _ hm) as [en es]. cbn [normal_form_eqb].
        first [rw eqb_refl|rw prim_string_eqb_refl]. rw en es. repeat split. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
        all: try (exfalso; match goal with
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              first [pose proof (normal_derivation_neutral_whne H) as hw
                    |pose proof (normal_derivation_neutral_whne _ H) as hw
                    |pose proof (normal_derivation_neutral_whne Σ _ H) as hw
                    |pose proof (normal_derivation_neutral_whne wfΣ H) as hw];
              pose proof (whne_not_value_former _ _ hw) as hv; cbn in hv; discriminate hv
          end).
        all: try (exfalso; match goal with
          | H : prim_type _ _ = _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = prim_type _ _ |- _ => unfold_prim_type H; discriminate H
          | H : _ = tPrim _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : tPrim _ = _ |- _ => (apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H) || discriminate H
          | H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
              pose proof (neutral_not_value_former _ _ _ _ _ H) as hv; cbn in hv; discriminate hv
          | H : normal_derivation _ (nj_whne _ _) |- _ =>
              pose proof (whne_not_value_former _ _ H) as hv; discriminate hv
          | H : normal_derivation _ (nj_neutral _ _ _ _) |- _ =>
              pose proof (normal_derivation_neutral_whne H) as hw;
              pose proof (whne_not_value_former _ _ hw) as hv; discriminate hv
          end).
        all: try (match goal with
          | H : prim_type _ ?c = prim_type _ ?c0 |- _ =>
              unfold_prim_type H; injection H as H; try subst c0
          end).
        all: try (match goal with h1 : primitive_constant _ ?t = Some ?c, h2 : primitive_constant _ ?t = Some ?c0 |- _ => assert (c = c0) by congruence; subst c0 end).
        destruct (IHh1 _ _ hm1) as [en es].
        destruct (IHh2 _ _ hm2) as [et _].
        destruct (fst IHh3 _ _ _ hm3) as [ed _].
        pose proof (IHh4 _ _ _ hm4) as ev.
        cbn [normal_form_eqb].
        change (normal_universe_eqb Σ (array_universe a) (array_universe a))
          with (normal_form_eqb Σ (nfUniverse (array_universe a)) (nfUniverse (array_universe a))).
        rw (normal_form_eqb_refl _ (nfUniverse (array_universe a))) et ed ev en es. repeat split. }
  (* record eta.  As at function eta, the computational rule asks the term to
     be weak head normal where the certificate one asks for its typing, so the
     hypotheses of BOTH derivations are one further along. *)
  1:{ split; [|exact IHh2].
      intros m mA s' hm. depelim hm.
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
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
        destruct (IHh2 _ _ hm2) as [en es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh3 _ hm3).
        + split; assumption.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - (* the neutral rule forbids a record type, which this one has.  The
           premise is picked by its shape: the computational rule orders its
           equations differently from the certificate one. *)
        exfalso.
        match goal with
        | H : forall i0 u0 args0 md0 id0,
            _ = tInd i0 u0 args0 -> _ -> eta_record _ = false |- _ =>
          specialize (H ind u params mdecl idecl eq_refl
            (declared_constructor_inductive' d))
        end.
        congruence. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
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
        all: try (match goal with h1 : primitive_constant _ ?t = Some ?c, h2 : primitive_constant _ ?t = Some ?c0 |- _ => assert (c = c0) by congruence; subst c0 end).
        destruct (IHh1 _ _ hm1) as [en es].
        pose proof (IHh2 _ hm2) as ends.
        destruct (IHh3 _ _ hm3) as [ens _].
        split.
        + cbn [normal_form_eqb]. rw !eqb_refl ends ens.
          reflexivity.
        + split; assumption.
      - exfalso.
        pose proof (normal_derivation_neutral_whne hm2) as hw.
        exact (whne_not_mkApps_cofix _ _ _ _ hw). }
  1:{ split; [|exact IHh1].
      intros m mA s'' hm. depelim hm; try contradiction;
        try (pose proof (neutral_not_value_former _ _ _ _ _ h2)
          as hv; discriminate hv).
      - exfalso.
        match goal with
        | H : forall i0 u0 args0 md0 id0,
            _ = tInd i0 u0 args0 -> _ -> eta_record _ = false |- _ =>
          specialize (H ind u params mdecl idecl eq_refl
            (declared_constructor_inductive' d))
        end.
        congruence.
      - exfalso.
        pose proof (normal_derivation_neutral_whne h2) as hw.
        exact (whne_not_mkApps_cofix _ _ _ _ hw).
      - destruct (IHh2 _ _ _ hm2) as [en _].
        destruct (IHh1 _ _ hm1) as [eA es].
        split; [exact en|split; assumption].
      - exfalso. eapply whne_not_up.
        exact (normal_derivation_neutral_whne h2). }
  1:{ intros m B s' hm.
      unfold deep_neutral in hm.
      remember (nj_neutral Γ (tRel i) m B s') as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - (* both derivations read the SAME declaration out of the context *)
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
      - (* the computational rule also normalizes the HEAD's type, so each of
           the other derivation's premises is one further along *)
        destruct (IHh2 _ _ _ hm2) as [ef ej].
        destruct (IHh4 _ _ hm4) as [ea _].
        destruct (IHh5 _ _ hm5) as [eb _].
        destruct (fst IHh6 _ _ _ hm6) as [earg _].
        (* both heads' types are products, which do not reduce, so the two
           products, hence the two result types, are the same term *)
        pose proof (neutral_types_related_value_former ej eq_refl eq_refl) as same.
        noconf same.
        split; [|apply neutral_types_related_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl ?normal_sort_eqb_refl ef (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) earg
          (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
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
        rw !eqb_refl !normal_sort_eqb_refl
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
        cbn [normal_form_eqb].
        rw !eqb_refl (normal_form_eqb_refl _ (normal_instance (puinst p))).
        close_el_eqb. cbn [list_el_gen]. close_el_eqb. rw ?andb_true_r. reflexivity.
      - exfalso.
        exact (relevance_absurd d (ic_declared d0) e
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
        exact (relevance_absurd d0 (ic_declared d) e0
          (ic_relevance d)).
      - destruct (ic_components_unique d d0)
          as [[[emd eid] ecd] ebr].
        rw emd eid in hm3, hm4, hm5.
        rw emd eid ecd ebr in hm6.
        rw -(ic_context_unique d d0)
          -(ic_left_unique d d0) in hm1.
        rw -(ic_context_unique d d0)
          -(ic_right_unique d d0) in hm2.
        pose proof (fst (IHh1 _ _ hm1)) as el.
        pose proof (fst (IHh2 _ _ hm2)) as er.
        pose proof (IHh3 _ hm3) as ep.
        pose proof (IHh4 _ hm4) as ecx.
        pose proof (fst (IHh5 _ _ hm5)) as eret.
        pose proof (IHh6 _ hm6) as ebs.
        pose proof (fst (fst IHh7 _ _ _ hm7)) as escr.
        rw emd eid.
        split; [|apply neutral_types_related_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl (normal_form_eqb_refl _ (normal_instance (puinst p))).
        close_el_eqb. cbn [list_el_gen]. close_el_eqb. rw ?andb_true_r. reflexivity.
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
        exact (relevance_absurd d0 d e1 e0).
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
        cbn [normal_form_eqb].
        rw !eqb_refl (normal_form_eqb_refl _ (normal_instance (puinst p))).
        close_el_eqb. cbn [list_el_gen]. close_el_eqb. rw ?andb_true_r. reflexivity.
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
      - (* the other derivation reads the node as an application, whose own side
           condition forbids a fixpoint head.  Both the node's parts and the
           side condition are picked by shape: the computational rules carry
           more premises than the certificate ones, so the generated names
           differ. *)
        exfalso.
        match goal with
        | H' : tApp ?na0 ?sa0 ?sb0 ?dA0 ?dB0 ?ff ?aa = _,
          hfa : isFixApp ?ff = false |- _ =>
            apply (f_equal head) in H';
            rw (head_tapp (mk_app_annot na0 sa0 sb0 dA0 dB0 aa) ff)
              head_mkApps in H';
            unfold isFixApp in hfa; rw H' in hfa; discriminate hfa
        | H' : _ = tApp ?na0 ?sa0 ?sb0 ?dA0 ?dB0 ?ff ?aa,
          hfa : isFixApp ?ff = false |- _ =>
            symmetry in H'; apply (f_equal head) in H';
            rw (head_tapp (mk_app_annot na0 sa0 sb0 dA0 dB0 aa) ff)
              head_mkApps in H';
            unfold isFixApp in hfa; rw H' in hfa; discriminate hfa
        end.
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
      exact (neutral_types_related_red_l IHh2p ej). }
  (* [dn_spine_nil]: the other walk on an empty list is the same rule, so the
     two results are the incoming type itself. *)
  1:{ intros m V hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      split; [apply normal_form_eqb_refl|reflexivity]. }
  (* [dn_spine_cons]: the two walks consume the same annotation, since they
     consume the same list, and continue at the same product, the weak-head
     normal form the incoming type reduces to. *)
  1:{ intros m V hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      destruct (IHh2 _ _ hm2) as [ea _].
      destruct (IHh3 _ _ hm3) as [eb _].
      destruct (fst IHh4 _ _ _ hm4) as [earg _].
      pose proof (IHh5 _ _ hm5) as same. noconf same.
      destruct (IHh8 _ _ hm8) as [es ej].
      split; [|exact ej].
      cbn [normal_form_eqb].
      rw !eqb_refl ?normal_sort_eqb_refl (normal_form_eqb_el _ _ _ _ _ ea (normal_sort_eqb_refl _ _)) earg es
        (normal_form_eqb_el _ _ _ _ _ eb (normal_sort_eqb_refl _ _)).
      reflexivity. }
  all: try solve [intros m hm; depelim hm;
    apply normal_form_eqb_refl].
  1:{ intros m hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      destruct (fst IHh2 _ _ _ hm2) as [ea _].
      pose proof (IHh3 _ hm3) as es.
      cbn [normal_form_eqb]. rw ea es. reflexivity. }
  (* Definitions continue the walk after substitution. *)
  1:{ intros m hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      exact (IHh _ hm). }
  all: try solve [intros mA s' m hm; depelim hm; try discriminate; apply normal_form_eqb_refl].
  1:{ intros mA s' m hm. depelim hm. cbn [normal_form_eqb].
      destruct (fst IHh1 _ _ _ hm1) as [e1 _]. rw e1.
      rw (IHh2 _ _ _ hm2). reflexivity. }
  1:{ intros m hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ea _].
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ea ecx.
      reflexivity. }
  1:{ intros m hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ea _].
      destruct (fst IHh3 _ _ _ hm3) as [eb _].
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ea eb ecx.
      reflexivity. }
  1:{ intros m hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ety _].
      destruct (fst IHh3 _ _ _ hm3) as [eb _].
      pose proof (IHh4 _ hm4) as ebs.
      cbn [normal_form_eqb].
      rw ecx ety eb ebs. reflexivity. }
  1:{ intros m hm. depelim hm.
  all: try (exfalso; match goal with | H : _ = prim_type _ _ |- _ => prim_type_absurd H | H : prim_type _ _ = _ |- _ => prim_type_absurd H | H : _ = tPrim _ |- _ => discriminate H | H : tPrim _ = _ |- _ => discriminate H end).
      destruct (IHh1 _ _ hm1) as [ety _].
      destruct (fst IHh2 _ _ _ hm2) as [eb _].
      pose proof (IHh3 _ hm3) as eds.
      cbn [normal_form_eqb].
      rw !eqb_refl. close_el_eqb. reflexivity. }
  (* Primitive value lists. *)
  all: try solve [intros mA s' m hm; depelim hm; apply normal_form_eqb_refl].
  all: try solve [intros mA s' m hm; depelim hm; cbn [normal_form_eqb];
    match goal with ih1 : forall m mA s', deep_normal _ _ _ m _ mA s' -> _ |- _ =>
      destruct (ih1 _ _ _ ltac:(eassumption)) as [e1 _] end;
    match goal with ih2 : forall mA s' m, deep_prims _ _ _ mA s' _ m -> _ |- _ =>
      rw e1 (ih2 _ _ _ ltac:(eassumption)) end; reflexivity].
  (* The lift rules. *)
  all: try solve [intros hw; pose proof (whnf_up_sorts _ _ _ _ hw); congruence].
  all: try solve [intros hw; pose proof (whnf_up_body _ _ _ _ hw) as hb;
    cbn in hb; exact hb].
  all: try solve [intros u0 hu;
    destruct (whred1_up_inv _ _ _ _ _ hu) as [[he|hb]|[A' hA]];
    [congruence
    |try (match goal with H : normal_derivation _ (nj_whne _ ?B) |- _ =>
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
  all: try solve [intro hw; exact (upA_app_not_whnf hw)].
  (* a step under an arity lift: the lifted function is not weak head normal *)
  all: intro hw; depelim hw;
    first [exfalso; eapply whne_not_upA; eassumption
          |exact (IHh ltac:(eassumption))
          |exfalso; match goal with
      | H : mkApps _ ?l = _ |- _ =>
          destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
      | H : _ = mkApps _ ?l |- _ =>
          destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
      end].
  (* The components set aside at the start. *)
  Unshelve.
  (* a reduction is comparable with every reduction of its source *)
  all: try solve [intros v hr; right; exact hr].
  all: try solve [intros v0 hr; depelim hr;
    [left; eapply dn_red_step; eassumption
    |pose proof (IHh1u _ hr1) as ->; exact (IHh2p _ hr2)]].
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
    match goal with H : normal_derivation _ (nj_step _ (tUpA _ _ _) _) |- _ =>
      destruct (whred1_upA_inv _ _ _ _ _ H) as [? [? _]] end;
    match goal with IH : forall u, _ -> False |- _ =>
      eapply IH; eassumption end].
  all: try head_absurd.
  all: try step_absurd.
  all: try relevance_clash.
  all: try (now f_equal; congruence).
  all: try (now f_equal; eauto).
  all: try (now apply ic_reduct_unique).
  all: try (now cofix_spine_inj; f_equal; congruence).
  all: annot_eta.
  all: try quot_stuck_absurd.
  all: try (now quot_mk_spine_inj; quot_decls_unique; f_equal; congruence).
  all: try (now repeat f_equal; eauto).
  - (* two unfoldings of one constant *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_constant_to_gen in dg, dg0; tea.
    rw (declared_constant_inj _ _ dg dg0) in e. rw e in e0. now noconf e0.
  - (* the application congruence against the fixpoint contraction *)
    assert (hfull : whred1 Σ Γ (tApp na sA sB A B f a)
        (tApp na sA sB A B f' a)) by now constructor.
    exact (snd (normal_derivation_step_fix _ hfull _ _ _ _ _ H e) e0).
  - (* the application congruence against the argument congruence *)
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

(** * The consequences, with no assumption beyond a well-formed environment

    The certificate counterparts of these take [DeepNormalizationIn] and
    [DeepTypeCtorInjStatement], because that development reads its sorts off typing premises
    and needs unicity of typing to compare them.  Here every sort is an
    annotation the rules compare for themselves, so nothing is assumed. *)
Theorem deep_type_unique {Γ A n m s s'} :
  deep_type Σ Γ A n s -> deep_type Σ Γ A m s' ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intros h h'. exact (normal_derivation_determinism _ h _ _ h').
Qed.

Theorem deep_normal_unique {Γ t n m A nA mA s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t m A mA s' ->
  normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
    × normal_sort_eqb Σ s s' = true.
Proof.
  intros h h'. exact ((normal_derivation_determinism _ h).1 _ _ _ h').
Qed.

Theorem deep_whnf_nostep {Γ t u} :
  whnf Σ Γ t -> whred1 Σ Γ t u -> False.
Proof.
  intros h. exact (normal_derivation_determinism _ h u).
Qed.

(** A weak head step is deterministic.  The statement is a component of the
    simultaneous induction: an applied arity lift pushes only once the lifted
    function is weak head normal (TO_REVIEW note 94), so that the push and the
    step of the function exclude each other is the statement that a weak head
    normal form does not step. *)
Theorem weak_head_step_unique Γ t u v :
  whred1 Σ Γ t u -> whred1 Σ Γ t v -> u = v.
Proof. intro h. exact ((normal_derivation_determinism _ h).2 v). Qed.

Definition red_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u =>
      whnf Σ Γ u -> forall v, whred Σ Γ t v -> whnf Σ Γ v -> u = v
  | _ => unit
  end.

Lemma normal_derivation_red_whnf (hnf : whnf_no_step) j
    (h : normal_derivation Σ j) : red_whnf_property j.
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
  whred Σ Γ t u -> whnf Σ Γ u -> whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof.
  intros h hw h' hw'.
  exact (normal_derivation_red_whnf hnf _ h hw v h' hw').
Qed.

(** The local form the simultaneous uniqueness induction needs: it knows that
    its own two endpoints cannot step, before [whnf_no_step] holds of every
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
    (h : normal_derivation Σ j) : red_unique_local_property j.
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
  whred Σ Γ t u -> (forall w, whred1 Σ Γ u w -> False) ->
  whred Σ Γ t v -> (forall w, whred1 Σ Γ v w -> False) -> u = v.
Proof.
  intros h hu hv hnv.
  exact (normal_derivation_red_unique_local _ h hu v hv hnv).
Qed.

Lemma red_type_representative_unique_local Γ A X Y s s' :
  deep_red_type Σ Γ A X s -> (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_type Σ Γ A Y s' -> (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_term_representative_unique_local Γ t X Y A B s s' :
  deep_red_term Σ Γ t X A s -> (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_term Σ Γ t Y B s' -> (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_type_representative_unique_of_no_step (hnf : whnf_no_step)
    Γ A X Y s s' :
  deep_red_type Σ Γ A X s -> deep_red_type Σ Γ A Y s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique; eassumption.
Qed.

Corollary red_whnf_unique_of_unique (htype : TypeNormalUnique) Γ t u v :
  whred Σ Γ t u -> whnf Σ Γ u -> whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof.
  exact (red_whnf_unique (whnf_no_step_of_whne (whne_no_step_of_unique htype))
    Γ t u v).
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
  whred Σ Γ A A' -> whred_joinable Γ A B -> whred_joinable Γ A' B.
Proof.
  intros r [C [h1 h2]]. destruct (whred_prefix r h1) as [h|h].
  - exists C. split; assumption.
  - exists A'. split; [apply dn_red_refl|exact (whred_trans h2 h)].
Qed.

Lemma whred_joinable_red_r {Γ A B B'} :
  whred Σ Γ B B' -> whred_joinable Γ A B -> whred_joinable Γ A B'.
Proof.
  intros r h. apply whred_joinable_sym.
  apply (whred_joinable_red_l r). now apply whred_joinable_sym.
Qed.

Theorem deep_red_whnf_unique {Γ t u v} :
  whred Σ Γ t u -> whnf Σ Γ u -> whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof.
  exact (red_whnf_unique (fun Γ0 t0 u0 => deep_whnf_nostep) Γ t u v).
Qed.

(** The two statements the per-judgement properties were conditional on are
    therefore theorems. *)
Corollary type_normal_unique : TypeNormalUnique.
Proof. intros Γ A nA mA s s' h h'. exact (deep_type_unique h h').1. Qed.

Corollary deep_normal_form_unique : DeepNormalUnique.
Proof. intros Γ t A n m nA mA s s' h h'. exact (deep_normal_unique h h').1. Qed.

End Determinism.

End AbstractPositivity.

Set Default Goal Selector "!".

Ltac step_absurd :=
  exfalso;
  match goal with
  | H : normal_derivation _ (nj_step _ (mkApps (tCoFix _ _) _) _) |- _ =>
      exact (step_not_mkApps_cofix _ _ _ _ _ H)
  | H : normal_derivation _ (nj_step _ _ _) |- _ =>
      pose proof (step_not_value_former _ _ _ H) as hvf; discriminate hvf
  end.
