(* Distributed under the terms of the MIT license. *)
(** Concrete structural laws for the ordinary nested positivity criterion.
    The abstract interface lives in Common.EnvironmentTyping and is re-exported
    by PCUICAst. No normalization or semantic positivity claim is made here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Export PCUICNestedPositivity.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From MetaRocq.PCUIC Require Import PCUICInduction PCUICAstUtils.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma positivity_step_lookup (Σ Σ' : global_env) φ Γ t u :
  lookup_agree Σ Σ' ->
  positivity_step (Σ, φ) Γ t u -> positivity_step (Σ', φ) Γ t u.
Proof.
  intros agreement step.
  destruct agreement as [_ lookup _ _].
  assert (inductive : forall ind md id, lookup_inductive Σ ind = Some (md, id) ->
    lookup_inductive Σ' ind = Some (md, id)).
  { intros ind md idecl. unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
    destruct (lookup_env Σ (inductive_mind ind)) as [d|] eqn:found; [|discriminate].
    rw (lookup _ _ found). exact (fun h => h). }
  induction step.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; [|eassumption..]. now apply lookup.
  - eapply pos_iota; [|eassumption..]. now apply inductive.
  - eapply pos_cofix_proj; eassumption.
  - eapply pos_proj; eassumption.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; eassumption.
  - apply pos_up_app.
  - eapply pos_up_case; [|eassumption..]. now apply inductive.
  - apply pos_up_proj.
  - eapply pos_up_fix_arg; eassumption.
  - now apply pos_step_app.
  - eapply pos_step_case; [|eassumption..]. now apply inductive.
  - now apply pos_step_proj.
  - now apply pos_step_upA.
  - eapply pos_upA_beta; eassumption.
  - eapply pos_upA_app; eassumption.
  - eapply pos_upA_case; [|eassumption..]. now apply inductive.
  - now apply pos_upA_proj.
  - eapply pos_upA_fix_arg; eassumption.
  - apply pos_upA_up.
  - eapply pos_upA_cofix; eassumption.
Qed.

Lemma positivity_reduction_lookup (Σ Σ' : global_env) φ Γ t u :
  lookup_agree Σ Σ' ->
  positivity_reduction (Σ, φ) Γ t u -> positivity_reduction (Σ', φ) Γ t u.
Proof.
  intros agreement red. induction red.
  - apply pos_red_refl.
  - eapply pos_red_step; [|eassumption].
    eapply positivity_step_lookup; eassumption.
Qed.

Local Ltac split_and :=
  repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end.

Lemma all_ind_occ_fwd_list P l :
  Forall (fun x => all_ind_occ P x = true -> forall name, P name = false -> no_ind_occ name x = true) l ->
  forallb (all_ind_occ P) l = true -> forall name, P name = false -> forallb (no_ind_occ name) l = true.
Proof.
  induction 1 as [|x xs p tail ih]; cbn; intros h name hn; [reflexivity|]. split_and.
  apply andb_true_intro; split; eauto.
Qed.
Lemma all_ind_occ_rev_list P l :
  Forall (fun x => (forall name, P name = false -> no_ind_occ name x = true) -> all_ind_occ P x = true) l ->
  (forall name, P name = false -> forallb (no_ind_occ name) l = true) -> forallb (all_ind_occ P) l = true.
Proof.
  induction 1 as [|x xs p tail ih]; cbn; intros h; [reflexivity|].
  apply andb_true_intro; split.
  - apply p. intros name hn. specialize (h name hn). now split_and.
  - apply ih. intros name hn. specialize (h name hn). now split_and.
Qed.
Lemma all_ind_occ_fwd_brs P brs :
  Forall (fun b => all_ind_occ P (bbody b) = true -> forall name, P name = false -> no_ind_occ name (bbody b) = true) brs ->
  forallb (fun b => all_ind_occ P (bbody b)) brs = true -> forall name, P name = false ->
  forallb (fun b => no_ind_occ name (bbody b)) brs = true.
Proof.
  induction 1 as [|x xs p tail ih]; cbn; intros h name hn; [reflexivity|]. split_and.
  apply andb_true_intro; split; eauto.
Qed.
Lemma all_ind_occ_rev_brs P brs :
  Forall (fun b => (forall name, P name = false -> no_ind_occ name (bbody b) = true) -> all_ind_occ P (bbody b) = true) brs ->
  (forall name, P name = false -> forallb (fun b => no_ind_occ name (bbody b)) brs = true) ->
  forallb (fun b => all_ind_occ P (bbody b)) brs = true.
Proof.
  induction 1 as [|x xs p tail ih]; cbn; intros h; [reflexivity|].
  apply andb_true_intro; split.
  - apply p. intros name hn. specialize (h name hn). now split_and.
  - apply ih. intros name hn. specialize (h name hn). now split_and.
Qed.
Lemma all_ind_occ_fwd_mfix P (m : mfixpoint) :
  Forall (fun d => (all_ind_occ P (dtype d) = true -> forall name, P name = false -> no_ind_occ name (dtype d) = true)
             /\ (all_ind_occ P (dbody d) = true -> forall name, P name = false -> no_ind_occ name (dbody d) = true)) m ->
  forallb (test_def (all_ind_occ P) (all_ind_occ P)) m = true -> forall name, P name = false ->
  forallb (test_def (no_ind_occ name) (no_ind_occ name)) m = true.
Proof.
  induction 1 as [|x xs p tail ih]; cbn; intros h name hn; [reflexivity|]. unfold test_def in *. split_and.
  destruct p as [p1 p2].
  repeat (apply andb_true_intro; split); eauto.
Qed.
Lemma all_ind_occ_rev_mfix P (m : mfixpoint) :
  Forall (fun d => ((forall name, P name = false -> no_ind_occ name (dtype d) = true) -> all_ind_occ P (dtype d) = true)
             /\ ((forall name, P name = false -> no_ind_occ name (dbody d) = true) -> all_ind_occ P (dbody d) = true)) m ->
  (forall name, P name = false -> forallb (test_def (no_ind_occ name) (no_ind_occ name)) m = true) ->
  forallb (test_def (all_ind_occ P) (all_ind_occ P)) m = true.
Proof.
  induction 1 as [|x xs p tail ih]; cbn; intros h; [reflexivity|]. unfold test_def in *. destruct p as [p1 p2].
  repeat (apply andb_true_intro; split).
  - apply p1. intros name hn. specialize (h name hn). now split_and.
  - apply p2. intros name hn. specialize (h name hn). now split_and.
  - apply ih. intros name hn. specialize (h name hn). now split_and.
Qed.

Lemma all_ind_occ_name_absent (P : kername -> bool) name m :
  P m = true -> P name = false -> negb (name == m) = true.
Proof.
  intros hm hn. destruct (eqb_spec name m) as [e|ne]; [exfalso; rw e in hn; congruence|reflexivity].
Qed.

Lemma all_ind_occ_names P t :
  all_ind_occ P t = true -> forall name, P name = false -> no_ind_occ name t = true.
Proof.
  induction t using term_forall_list_ind; cbn; intros h name hn; split_and; auto.
  all: unfold tCasePredProp, tCaseBrsProp, tFixProp, tPrimProp in *.
  all: repeat match goal with X : (_ * _)%type |- _ => destruct X end.
  all: repeat (apply andb_true_intro; split); auto.
  all: try solve [eapply all_ind_occ_name_absent; eassumption].
  all: try solve [match goal with X : All _ ?l, h' : forallb _ ?l = true |- forallb _ ?l = true =>
    first [exact (all_ind_occ_fwd_list _ l (All_Forall l (fun _ proof => proof) X) h' name hn)
          |exact (all_ind_occ_fwd_brs _ l (All_Forall l (fun _ proof => snd proof) X) h' name hn)
          |exact (all_ind_occ_fwd_mfix _ l (All_Forall l (fun _ proof => conj (fst proof) (snd proof)) X) h' name hn)] end].
  all: try solve [destruct p as [? []]; cbn in *; auto;
    repeat match goal with X : (_ * _)%type |- _ => destruct X end; split_and;
    repeat (apply andb_true_intro; split); eauto;
    match goal with X : All _ ?l, h' : forallb _ ?l = true |- forallb _ ?l = true =>
      exact (all_ind_occ_fwd_list _ l (All_Forall l (fun _ proof => proof) X) h' name hn) end].
Qed.

Lemma all_ind_occ_of_names P t :
  (forall name, P name = false -> no_ind_occ name t = true) -> all_ind_occ P t = true.
Proof.
  induction t using term_forall_list_ind; cbn; intros h; auto.
  all: unfold tCasePredProp, tCaseBrsProp, tFixProp, tPrimProp in *.
  all: repeat match goal with X : (_ * _)%type |- _ => destruct X end.
  all: repeat (apply andb_true_intro; split).
  all: try (match goal with |- ?Q ?m = true => destruct (Q m) eqn:hp; [reflexivity|exfalso];
    specialize (h _ hp); repeat (apply andb_true_iff in h as [h _]);
    rw eqb_refl in h; discriminate end).
  all: try solve [match goal with ih : _ -> all_ind_occ _ ?u = true |- all_ind_occ _ ?u = true =>
    apply ih; intros name hn; specialize (h name hn); split_and; assumption end].
  all: try solve [match goal with X : All _ ?l |- forallb _ ?l = true =>
    first [apply (all_ind_occ_rev_list _ l (All_Forall l (fun _ proof => proof) X)) | apply (all_ind_occ_rev_brs _ l (All_Forall l (fun _ proof => snd proof) X)) | apply (all_ind_occ_rev_mfix _ l (All_Forall l (fun _ proof => conj (fst proof) (snd proof)) X))];
    intros name hn; specialize (h name hn); split_and; assumption end].
  all: try solve [destruct p as [? []]; cbn in *; auto;
    repeat match goal with X : (_ * _)%type |- _ => destruct X end;
    repeat (apply andb_true_intro; split);
    first [ match goal with X : All _ ?l |- forallb _ ?l = true => apply (all_ind_occ_rev_list _ l (All_Forall l (fun _ proof => proof) X)) end
          | match goal with ih : _ -> all_ind_occ _ ?u = true |- all_ind_occ _ ?u = true => apply ih end ];
    intros name hn; specialize (h name hn); split_and; assumption].
  (* A string literal names its blocks outside its annotations. *)
  all: try reflexivity.
  all: match goal with |- ?Q ?k = true =>
    destruct (Q k) eqn:hp; [reflexivity|]; specialize (h k hp);
    rw eqb_refl in h; cbn in h; rw ?andb_false_r in h; discriminate end.
Qed.


Lemma all_ind_occ_spec P t :
 all_ind_occ P t <-> (forall name, P name = false -> no_ind_occ name t).
Proof. split; [apply all_ind_occ_names|apply all_ind_occ_of_names]. Qed.

Lemma all_ind_occ_ext P Q t (ext : forall name, P name = Q name) : all_ind_occ P t = all_ind_occ Q t.
Proof.
 induction t using term_forall_list_ind; cbn; autorewrite with map;
  unfold test_def in *; cbn in *; solve_all; try easy; repeat (f_equal; solve_all).
Qed.

Lemma all_ind_occ_impl (P Q : kername -> bool) t :
  (forall name, P name -> Q name) -> all_ind_occ P t -> all_ind_occ Q t.
Proof.
  intros impl h. apply (proj2 (all_ind_occ_spec Q t)). intros name absent.
  apply (proj1 (all_ind_occ_spec P t) h). destruct (P name) eqn:e; [|reflexivity].
  now rw (impl name e) in absent.
Qed.

(** Capture freedom only weakens when fewer binders are recursive. *)
Lemma nested_capture_free_flags_antitone flags flags' k t :
  Forall2 (fun b b' : bool => b' -> b) flags flags' ->
  nested_capture_free_flags flags k t -> nested_capture_free_flags flags' k t.
Proof.
  intro impl. induction impl as [|b b' flags flags' weaker _ ih] in k |- *; cbn; [trivial|].
  move=> /andP [here rest]. apply/andP. split; [|now apply ih].
  destruct b'; [|reflexivity]. now rw (weaker eq_refl) in here.
Qed.

(** Capture freedom transfers along an extension of the declared names:
    the recursive binders can only shrink. *)
Lemma nested_capture_free_lookup (Σ Σ' : global_env) Γ t :
  (forall name, lookup_env Σ' name = None -> lookup_env Σ name = None) ->
  nested_capture_free Σ Γ t -> nested_capture_free Σ' Γ t.
Proof.
  intros fresh. unfold nested_capture_free. apply nested_capture_free_flags_antitone.
  assert (occ : forall u, all_ind_occ (nested_declared Σ) u -> all_ind_occ (nested_declared Σ') u).
  { intros u. apply all_ind_occ_impl. intros name. unfold nested_declared.
    destruct (lookup_env Σ' name) eqn:found; [trivial|]. now rw (fresh _ found). }
  induction Γ as [|d Γ ih]; cbn; constructor; [|exact ih].
  unfold nested_rec_flag, nested_recursive_decl.
  move=> /orP [/orP [rec|captured]|body].
  - apply/orP; left; apply/orP; left.
    destruct (all_ind_occ (nested_declared Σ) (decl_type d)) eqn:e; [|reflexivity].
    now rw (occ _ e) in rec.
  - apply/orP; left; apply/orP; right.
    destruct (nested_capture_free_flags (nested_rec_flags Σ Γ) 0 (decl_type d)) eqn:e; [|reflexivity].
    now rw (nested_capture_free_flags_antitone _ _ _ _ ih e) in captured.
  - apply/orP; right. destruct (decl_body d) as [b|]; [|discriminate].
    move: body => /orP [rec|captured]; apply/orP.
    + left. destruct (all_ind_occ (nested_declared Σ) b) eqn:e; [|reflexivity].
      now rw (occ _ e) in rec.
    + right. destruct (nested_capture_free_flags (nested_rec_flags Σ Γ) 0 b) eqn:e; [|reflexivity].
      now rw (nested_capture_free_flags_antitone _ _ _ _ ih e) in captured.
Qed.

Lemma positivity_lookup_fresh (Σ Σ' : global_env) name :
  lookup_agree Σ Σ' -> lookup_env Σ' name = None -> lookup_env Σ name = None.
Proof.
  intros [_ lookup _ _] fresh.
  destruct (lookup_env Σ name) as [d|] eqn:found; [|reflexivity].
  pose proof (kept := lookup name d found). now rw fresh in kept.
Qed.

(** Opt-in, as every positivity instance is; import this module where the
    nested criterion is meant. *)
#[export] Instance nested_positivity_stable :
  @PositivityStable nested_positivity_criterion.
Proof.
  constructor.
  - intros Σ Σ' φ kn md i T agreement positive.
    eapply nested_positive_constructor_impl; [| | | |exact positive].
    + intros. now eapply positivity_reduction_lookup.
    + intros. now eapply lookup_agree_declared_inductive.
    + intros. now eapply positivity_lookup_fresh.
    + intros. eapply nested_capture_free_lookup; [|eassumption].
      intros. now eapply positivity_lookup_fresh.
  - intros Σ kn source target i T universes arities signature positive.
    eapply nested_positive_constructor_block_transport; eassumption.
Qed.
