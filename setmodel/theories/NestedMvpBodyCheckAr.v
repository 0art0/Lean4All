(** * Run 134 (T1, D133-1 (c), layer 2b): body checks only see the arities
    of the declared block

    [nested_body_check Σ source target md ...] reads the declared block [md]
    through [arities_env Σ target md], its universes, its finiteness and the
    validity of the fields; validity only looks up bodies for their
    [ind_realargs].  All of these are functions of [arities_decl md].  So a
    body check transfers between two blocks with the same arities; with
    [mvp_bshare_ix_arities] (NestedMvpBornArIx.v) every body check proved
    over the block of the OLD originals and the G2 copies holds over the G2
    block, which differs only in the constructors of its originals.
    Additive. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking.
Set Default Goal Selector "!".

Section ArTransfer.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.
Context (md1 md2 : mutual_inductive_body) (h : arities_decl md1 = arities_decl md2).

Lemma ar_universes : md1.(ind_universes) = md2.(ind_universes).
Proof. exact (f_equal ind_universes h). Qed.

Lemma ar_finite : md1.(ind_finite) = md2.(ind_finite).
Proof. exact (f_equal ind_finite h). Qed.

Lemma ar_abstract_instance : abstract_ind_instance md1 = abstract_ind_instance md2.
Proof. unfold abstract_ind_instance. now rewrite ar_universes. Qed.

Lemma ar_env (Σ : global_env_ext) target : arities_env Σ target md1 = arities_env Σ target md2.
Proof. unfold arities_env. now rewrite h. Qed.

Lemma ar_nth i : option_map arities_body (nth_error md1.(ind_bodies) i) =
  option_map arities_body (nth_error md2.(ind_bodies) i).
Proof. rewrite <- !nth_error_map. exact (f_equal (fun l => nth_error l i) (f_equal ind_bodies h)). Qed.

Lemma ar_nth_some i b1 : nth_error md1.(ind_bodies) i = Some b1 ->
  ∑ b2, nth_error md2.(ind_bodies) i = Some b2 × ind_realargs b2 = ind_realargs b1.
Proof.
  intros e. pose proof (ar_nth i) as hn. rewrite e in hn.
  destruct (nth_error md2.(ind_bodies) i) as [b2|]; [|discriminate].
  exists b2. split; [reflexivity|].
  cbn in hn. assert (hb : ind_type b1 = ind_type b2) by (injection hn; intros; congruence).
  unfold ind_realargs. now rewrite hb.
Qed.

Lemma ar_field_valid source target o Γ v :
  nested_field_valid source target md1 o Γ v -> nested_field_valid source target md2 o Γ v.
Proof.
  induction 1 as [Γ t ht | Γ i args body hi lookup len args_ok |
   Γ ind v parameters captures indices copy body foreign lookup len args_ok |
   Γ na sA sB A body hA valid IH].
  - now constructor.
  - destruct (ar_nth_some _ _ lookup) as [b2 [e2 er]].
    econstructor; [exact hi|exact e2|now rewrite er|exact args_ok].
  - destruct (ar_nth_some _ _ lookup) as [b2 [e2 er]].
    econstructor; [exact foreign|exact e2|now rewrite er|exact args_ok].
  - now constructor.
Qed.

Lemma ar_constructor_valid source target o Γ v :
  nested_constructor_valid source target md1 o Γ v -> nested_constructor_valid source target md2 o Γ v.
Proof.
  induction 1 as [Γ args hargs | Γ na sA sB field rest hf hr IH].
  - now constructor.
  - constructor; [now apply ar_field_valid|]. rewrite <- ar_abstract_instance. exact IH.
Qed.

Lemma ar_constructor_check Σ source target o params result view ctor :
  nested_constructor_check Σ source target md1 o params result view ctor ->
  nested_constructor_check Σ source target md2 o params result view ctor.
Proof.
  intros [cv cu ct ci]. constructor.
  - now apply ar_constructor_valid.
  - rewrite <- ar_abstract_instance. exact cu.
  - rewrite <- ar_abstract_instance, <- ar_env. exact ct.
  - rewrite <- ar_abstract_instance, <- ar_env. exact ci.
Qed.

Theorem ar_body_check Σ source target o params result view :
  nested_body_check Σ source target md1 o params result view ->
  nested_body_check Σ source target md2 o params result view.
Proof.
  intros [ba bc bs br]. constructor.
  - rewrite <- ar_abstract_instance. exact ba.
  - eapply All_impl; [exact bc|]. intros ctor. apply ar_constructor_check.
  - rewrite <- ar_abstract_instance, <- ar_finite. exact bs.
  - exact br.
Qed.

Theorem ar_body_checks Σ source target o params l k :
  Alli (nested_body_check Σ source target md1 o params) k l ->
  Alli (nested_body_check Σ source target md2 o params) k l.
Proof.
  intros ha. eapply Alli_impl; [exact ha|]. intros n x. apply ar_body_check.
Qed.

End ArTransfer.
