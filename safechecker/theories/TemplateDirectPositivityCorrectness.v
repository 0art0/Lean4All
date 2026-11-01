(* Distributed under the terms of the MIT license. *)
(** Accepted raw positivity checks certify the kernel's positivity relation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction
  PCUICTelescopeWf PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateDirectPositivityReflection
  TemplateDirectPositivityTotal TemplateConversionSimulations TemplateConversionFoundations
  TemplateConversionEnvironmentModel PCUICPositivityTypedReduction PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).
Let worker := direct_positivity_body declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).

Lemma direct_positive_closed Γ t T (typed : typing Σ Γ t T) :
  template_no_ind_occ kn (trans t) = true -> no_block_occ kn Γ t.
Proof.
  intro free. unfold no_block_occ. apply/andP. split.
  - exact (subject_closed (wfΣ := wfΣ) typed).
  - now rw -no_ind_occ_trans.
Qed.

Lemma direct_positive_closed_arguments Γ args :
  forallb (template_no_ind_occ kn) (map trans args) = true ->
  forallb (closedn #|Γ|) args = true -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args.
Proof.
  induction args as [|a args ih]; cbn; intros free closed; [constructor|].
  move/andP: free => [free rest]. move/andP: closed => [closed others].
  constructor; [|exact (ih rest others)].
  constructor. unfold no_block_occ. rw -no_ind_occ_trans. now apply/andP.
Qed.

Lemma direct_positive_occurrence_sound Γ t T (typed : typing Σ Γ t T) :
  direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t) = true ->
  positive_cstr_arg Σ kn md Γ t.
Proof.
  unfold direct_positive_occurrence.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:spine.
  destruct head; try discriminate.
  move/andP => [identity remaining]. move/andP: identity => [name instance].
  apply eqb_eq in name. apply eqb_eq in instance.
  rw nth_error_map in remaining.
  destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [id|] eqn:found; [|discriminate].
  move/andP: remaining => [count free]. move/Nat.eqb_eq: count => count.
  destruct (template_trans_inductive_inv wfΣ hInj typed spine) as [source [shape erased]].
  subst t u args. rw length_map in count.
  eapply pos_arg_concl; [exact count| |now split].
  eapply direct_positive_closed_arguments; [exact free|].
  exact (subject_closed (wfΣ := wfΣ) typed).
Qed.

Lemma direct_positive_conclusion_sound i Γ t T (typed : typing Σ Γ t T) :
  direct_positive_conclusion kn (abstract_ind_instance md) i (trans t) = true ->
  positive_cstr Σ kn md i Γ t.
Proof.
  unfold direct_positive_conclusion.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:spine.
  destruct head; try discriminate.
  move/andP => [identity free]. move/andP: identity => [name instance].
  apply eqb_eq in name. apply eqb_eq in instance.
  destruct (template_trans_inductive_inv wfΣ hInj typed spine) as [source [shape erased]].
  subst t ind u args. apply pos_concl.
  eapply direct_positive_closed_arguments; [exact free|].
  exact (subject_closed (wfΣ := wfΣ) typed).
Qed.

Definition direct_positive_post (q : direct_positivity_request) (answer : bool) : Prop :=
  match q with
  | positive_argument_request raw => forall Γ t T, trans t = raw -> typing Σ Γ t T ->
      answer = true -> ∥ positive_cstr_arg Σ kn md Γ t ∥
  | positive_constructor_request i raw => forall Γ t T, trans t = raw -> typing Σ Γ t T ->
      answer = true -> ∥ positive_cstr Σ kn md i Γ t ∥
  end.

Lemma direct_positive_worker_sound : funind worker (fun _ => True) direct_positive_post.
Proof.
  intros q _. destruct q as [raw|i raw]; unfold worker; cbn [direct_positivity_body].
  - destruct (template_no_ind_occ kn raw) eqn:free.
    + cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed accepted.
      apply sq. apply pos_arg_closed. eapply direct_positive_closed; [exact typed|now rw erased].
    + assert (fallback : orec_ind_step (positive_argument_request raw) (fun _ => True) direct_positive_post
        (if direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) raw
         then o_ret true else match direct_positivity_reduct declarations raw with
         | Some next => o_rec (positive_argument_request next) o_ret | None => o_ret false end)).
      { destruct (direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) raw) eqn:occurs.
        - cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed accepted.
          apply sq. eapply direct_positive_occurrence_sound; [exact typed|now rw erased].
        - destruct (direct_positivity_reduct declarations raw) as [next|] eqn:reduces.
          + cbn [orec_ind_step]. split; [exact I|]. intros answer child.
            cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
            destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed ltac:(now rw erased))
              as [[result [step reflected]]].
            destruct (child Γ result T reflected (positivity_step_typing wfΣ hInj hHeads _ _ _ step _ typed).1 accepted) as [positive].
            apply sq. eapply pos_arg_red; [eapply pos_red_step; [exact step|apply pos_red_refl]|exact positive].
          + cbn [orec_ind_step direct_positive_post]. intros; discriminate. }
      destruct raw; try exact fallback.
      * destruct (template_no_ind_occ kn raw1) eqn:domain.
        -- cbn [orec_ind_step]. split; [exact I|]. intros answer child.
           cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
           destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]]. subst t.
           destruct (child _ B _ right (inversion_Prod_codom typed) accepted) as [positive].
           apply sq. apply pos_arg_ass; [|exact positive].
           eapply direct_positive_closed; [exact (unlift_TypUniv (annotated_prod_decl typed))|now rw left].
        -- cbn [orec_ind_step direct_positive_post]. intros; discriminate.
  - assert (conclusion : orec_ind_step (positive_constructor_request i raw) (fun _ => True) direct_positive_post
      (o_ret (direct_positive_conclusion kn (abstract_ind_instance md) i raw))).
    { cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed accepted.
      apply sq. eapply direct_positive_conclusion_sound; [exact typed|now rw erased]. }
    destruct raw; try exact conclusion.
    + cbn [orec_ind_step]. split; [exact I|]. intros domain argument.
      destruct domain; cbn [orec_ind_step].
      * split; [exact I|]. intros answer child.
        cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
        destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]]. subst t.
        destruct (argument Γ A _ left (unlift_TypUniv (annotated_prod_decl typed)) eq_refl) as [positiveA].
        destruct (child _ B _ right (inversion_Prod_codom typed) accepted) as [positiveB].
        apply sq. now apply pos_ass.
      * cbn [direct_positive_post]. intros; discriminate.
    + cbn [orec_ind_step]. split; [exact I|]. intros answer child.
      cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
      destruct (direct_positive_let_inv _ _ _ _ _ erased) as [s [b [A [body [B [[[shape values] types] bodies]]]]]]. subst t.
      assert (substituted : trans (subst0 [b] body) = Ast.subst0 [raw1] raw3).
      { rw trans_subst. cbn [map]. now rw values bodies. }
      destruct (child Γ _ T substituted
        (positivity_step_typing wfΣ hInj hHeads _ _ _ (pos_zeta Σ Γ na s b A body B) _ typed).1 accepted) as [positive].
      apply sq. now apply pos_let.
Qed.

Theorem direct_positive_argument_sound Γ t T (typed : typing Σ Γ t T) :
  graph worker (positive_argument_request (trans t)) true -> ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  intro execution.
  exact (funind_graph worker _ _ _ _ direct_positive_worker_sound I execution Γ t T eq_refl typed eq_refl).
Qed.

Theorem direct_positive_constructor_sound i Γ t T (typed : typing Σ Γ t T) :
  graph worker (positive_constructor_request i (trans t)) true -> ∥ positive_cstr Σ kn md i Γ t ∥.
Proof.
  intro execution.
  exact (funind_graph worker _ _ _ _ direct_positive_worker_sound I execution Γ t T eq_refl typed eq_refl).
Qed.
End Correctness.
