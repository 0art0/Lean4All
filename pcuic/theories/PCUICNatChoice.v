(* Distributed under the terms of the MIT license. *)
(** Data-valued branching with opaque proposition arguments.  The equations
    describe actual checked branch implementations; their proof arguments
    are passed to continuations and never reduced by this construction. *)
From Stdlib Require Import NArith ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosedTyp
 PCUICAnnotatedCumulTyping PCUICNatArithmetic PCUICNatLiteralSyntax PCUICNatBoolean.
Local Open Scope N_scope.

Definition arithmetic_proof_binder : aname :=
 {| binder_name := nAnon; binder_relevance := Irrelevant |}.
Definition arithmetic_continuation_type key proposition :=
 tProd arithmetic_proof_binder sSProp Sort.type1 proposition (literal_nat_type key).
Definition arithmetic_proof_apply key proposition function proof :=
 tApp arithmetic_proof_binder sSProp Sort.type1 proposition (literal_nat_type key) function proof.

Section Choice.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {Γ : context} (local : wf_local Σ Γ)
 (key : kername) (operation : natural_boolean_operation)
 (positive negative : N -> N -> term)
 (choice : N -> N -> term -> term -> term).

Definition choice_handlers a b yes no : Type :=
 typing Σ Γ yes (arithmetic_continuation_type key (positive a b)) *
 typing Σ Γ no (arithmetic_continuation_type key (negative a b)).
Definition choice_selected a b yes no : Type :=
 if natural_boolean_value operation (NatLit.of_N a) (NatLit.of_N b) then
  ∑ proof, typing Σ Γ proof (positive a b) *
   convSpec0 typing Σ Γ (choice a b yes no)
    (arithmetic_proof_apply key (positive a b) yes proof) (literal_nat_type key)
 else
  ∑ proof, typing Σ Γ proof (negative a b) *
   convSpec0 typing Σ Γ (choice a b yes no)
    (arithmetic_proof_apply key (negative a b) no proof) (literal_nat_type key).

Record arithmetic_choice_equations : Type := {
 choice_zero_zero : forall yes no, choice_handlers 0 0 yes no ->
   choice_selected 0 0 yes no;
 choice_zero_successor : forall b yes no, choice_handlers 0 (N.succ b) yes no ->
   choice_selected 0 (N.succ b) yes no;
 choice_successor_zero : forall a yes no, choice_handlers (N.succ a) 0 yes no ->
   choice_selected (N.succ a) 0 yes no;
 choice_successors : forall a b yes no,
   choice_handlers (N.succ a) (N.succ b) yes no ->
   ∑ yes' no', choice_handlers a b yes' no' *
    convSpec0 typing Σ Γ (choice (N.succ a) (N.succ b) yes no)
      (choice a b yes' no') (literal_nat_type key) *
    (forall proof, typing Σ Γ proof (positive a b) ->
      ∑ lifted, typing Σ Γ lifted (positive (N.succ a) (N.succ b)) *
       convSpec0 typing Σ Γ
        (arithmetic_proof_apply key (positive a b) yes' proof)
        (arithmetic_proof_apply key (positive (N.succ a) (N.succ b)) yes lifted)
        (literal_nat_type key)) *
    (forall proof, typing Σ Γ proof (negative a b) ->
      ∑ lifted, typing Σ Γ lifted (negative (N.succ a) (N.succ b)) *
       convSpec0 typing Σ Γ
        (arithmetic_proof_apply key (negative a b) no' proof)
        (arithmetic_proof_apply key (negative (N.succ a) (N.succ b)) no lifted)
        (literal_nat_type key))
}.

Theorem arithmetic_choice_correct (equations : arithmetic_choice_equations) :
 forall a b yes no, choice_handlers a b yes no -> choice_selected a b yes no.
Proof.
 refine (N.peano_rect (fun a => forall b yes no,
   choice_handlers a b yes no -> choice_selected a b yes no) _ _).
 - refine (N.peano_rect (fun b => forall yes no,
     choice_handlers 0 b yes no -> choice_selected 0 b yes no) _ _).
   + exact (choice_zero_zero equations).
   + intros b unused. exact (choice_zero_successor equations b).
 - intros a previous.
   refine (N.peano_rect (fun b => forall yes no,
     choice_handlers (N.succ a) b yes no -> choice_selected (N.succ a) b yes no) _ _).
   + exact (choice_successor_zero equations a).
   + intros b unused yes no handlers.
     destruct (choice_successors equations a b yes no handlers)
       as [yes' [no' [[[smaller first] lift_yes] lift_no]]].
     pose proof (previous b yes' no' smaller) as result.
     unfold choice_selected in result |- *.
     change (natural_boolean_value operation (NatLit.of_N (N.succ a))
       (NatLit.of_N (N.succ b))) with
       (natural_boolean_value operation (NatLit.succ (NatLit.of_N a))
        (NatLit.succ (NatLit.of_N b))) in *.
     rewrite natural_boolean_successors.
     destruct (natural_boolean_value operation (NatLit.of_N a) (NatLit.of_N b)).
     * destruct result as [proof [typed tail]].
       destruct (lift_yes proof typed) as [lifted [typed_lift last]].
       exists lifted. split; [exact typed_lift|].
       eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact first|].
       eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact tail|exact last].
     * destruct result as [proof [typed tail]].
       destruct (lift_no proof typed) as [lifted [typed_lift last]].
       exists lifted. split; [exact typed_lift|].
       eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact first|].
       eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact tail|exact last].
Qed.
End Choice.
