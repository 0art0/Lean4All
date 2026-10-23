(* Distributed under the terms of the MIT license. *)
(** Completeness of the head step: two weak head normal forms with their
    certificates are compared by [Untyped.head_step]. Sorts are proved here;
    products, functions (eta), the mismatches answered [false] and the
    default branch (records and neutrals) are the fields of
    [untyped_head_case_obligations], and [head_step_complete] dispatches
    on the shape of the two Template heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardCondition
  PCUICAnnotatedTypingBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalForms.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
  TemplateConversionHeadRanks TemplateConversionSimulations PartialFixpoint PartialFixpointGraph
  PCUICCertifiedComparisonOrder.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedCompleteness UntypedCompletenessSteps.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
Import TemplateConversionSyntactic.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Section Heads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation body := (Untyped.step declarations universes).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

(** The data of a head comparison: the two heads, their certificates, the
    induction hypothesis on the left certificate, and the typings. *)
Record head_input := {
 hi_Γ : context; hi_t : term; hi_u : term; hi_A : term; hi_A2 : term; hi_s : sort; hi_s' : sort;
 hi_n : normal_form; hi_n' : normal_form; hi_A' : term; hi_A'' : term;
 hi_nA : normal_form; hi_nA' : normal_form; hi_bound : nat;
 hi_certT : C.certified_derivation Σ (C.nj_normal_whnf hi_Γ hi_t hi_n hi_A' hi_nA hi_s);
 hi_certU : C.certified_derivation Σ (C.nj_normal_whnf hi_Γ hi_u hi_n' hi_A'' hi_nA' hi_s');
 hi_smaller : csize hi_certT < hi_bound;
 hi_ih : forall child, task_left child < hi_bound -> @task_progress cf gc Σ declarations child;
 hi_left : typing Σ hi_Γ hi_t hi_A; hi_right : typing Σ hi_Γ hi_u hi_A2;
 hi_sorted : typing Σ hi_Γ hi_A (tSort hi_s); hi_sorted' : typing Σ hi_Γ hi_A2 (tSort hi_s');
 hi_types : cumulSpec0 typing Σ hi_Γ Conv hi_A hi_A2 (tSort hi_s);
 hi_sprop : Sort.is_sprop hi_s = false }.

Definition head_answer (i : head_input) (tree : Untyped.action bool) : Prop :=
 exists answer, exec tree (Some answer) /\
   (∥ cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> answer = true).

(** The head pairs [head_step] answers [false] without comparing. *)
Definition head_mismatch (x y : Ast.term) : bool :=
 match x, y with
 | Ast.tSort _, Ast.tSort _ | Ast.tProd _ _ _, Ast.tProd _ _ _ => false
 | Ast.tLambda _ _ _, _ | _, Ast.tLambda _ _ _ => false
 | Ast.tSort _, _ | _, Ast.tSort _ | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _ => true
 | _, _ => false
 end.

(** The head pairs that reach the default branch. *)
Definition head_plain (x y : Ast.term) : bool :=
 match x, y with
 | Ast.tSort _, _ | _, Ast.tSort _ | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _
 | Ast.tLambda _ _ _, _ | _, Ast.tLambda _ _ _ => false
 | _, _ => true
 end.

Record untyped_head_case_obligations := {
 case_prods : forall i na A B nb A' B',
   trans i.(hi_t) = Ast.tProd na A B -> trans i.(hi_u) = Ast.tProd nb A' B' ->
   head_answer i (if eqb na.(binder_relevance) nb.(binder_relevance) then
     Untyped.and_then (Untyped.conv (trans_local i.(hi_Γ)) A A')
       (fun _ => Untyped.conv (Ast.Env.vass na A :: trans_local i.(hi_Γ)) B B')
     else Untyped.pure (Some false));
 case_lambda : forall i, Ast.isLambda (trans i.(hi_t)) || Ast.isLambda (trans i.(hi_u)) = true ->
   head_answer i (Untyped.head_step declarations universes (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u)));
 case_mismatch : forall i x y, trans i.(hi_t) = x -> trans i.(hi_u) = y -> head_mismatch x y = true ->
   ∥ cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> False;
 case_default : forall i x y, trans i.(hi_t) = x -> trans i.(hi_u) = y -> head_plain x y = true ->
   head_answer i (Untyped.bind (Untyped.record_projections declarations (trans_local i.(hi_Γ)) x)
     (fun projs => match projs with
      | Some projections => Untyped.all_conv (trans_local i.(hi_Γ)) (projections [] x) (projections [] y)
      | None => Untyped.neutral (trans_local i.(hi_Γ)) x y end)) }.

(** Two sorts are compared by the universe comparison. *)
Lemma sorts_complete i a b (et : trans i.(hi_t) = Ast.tSort a) (eu : trans i.(hi_u) = Ast.tSort b) :
 head_answer i (Untyped.pure (universes.(template_sort_compare) a b)).
Proof.
 destruct i as [Γ t u A A2 s s' n n' A' A'' nA nA' bound certT certU smaller ih left right sorted sorted' types sprop];
   cbn [hi_Γ hi_t hi_u hi_A] in *.
 apply template_trans_sort_inv in et, eu. subst t u.
 eexists. split; [constructor|]. intros [converted]. cbn. f_equal.
 apply normal_sort_eqb_spec.
 refine (property1_sort hInj Γ Conv a b _ _ _ (C.dn_whnf_sort _ _ _) (C.dn_whnf_sort _ _ _)
   (type_Sort _ _ _ (typing_wf_local left) (typing_sort_wf wfΣ left))
   (type_Sort _ _ _ (typing_wf_local right) (typing_sort_wf wfΣ right)) _).
 exact (conversion_retype wfΣ converted (type_Sort _ _ _ (typing_wf_local left) (typing_sort_wf wfΣ left))).
Qed.

Theorem head_step_complete (ho : untyped_head_case_obligations) :
 untyped_head_obligations (Σ := Σ) (declarations := declarations).
Proof.
 constructor. intros Γ t u A A2 s s' n n' A' A'' nA nA' bound certT certU smaller ih left right sorted sorted' types sprop.
 pose (i := {| hi_Γ := Γ; hi_t := t; hi_u := u; hi_A := A; hi_A2 := A2; hi_s := s; hi_s' := s'; hi_n := n; hi_n' := n';
   hi_A' := A'; hi_A'' := A''; hi_nA := nA; hi_nA' := nA'; hi_bound := bound;
   hi_certT := certT; hi_certU := certU; hi_smaller := smaller; hi_ih := ih;
   hi_left := left; hi_right := right; hi_sorted := sorted; hi_sorted' := sorted'; hi_types := types;
   hi_sprop := sprop |}).
 change (head_answer i (Untyped.head_step declarations universes (trans_local Γ) (trans t) (trans u))).
 destruct (Ast.isLambda (trans t) || Ast.isLambda (trans u)) eqn:lambda;
   [exact (ho.(case_lambda) i lambda)|].
 destruct (head_mismatch (trans t) (trans u)) eqn:mismatch.
 { exists false. split; [|intro converted; exfalso; exact (ho.(case_mismatch) i _ _ eq_refl eq_refl mismatch converted)].
   unfold Untyped.head_step. destruct (trans t); destruct (trans u);
     try discriminate lambda; try discriminate mismatch; constructor. }
 unfold Untyped.head_step.
 destruct (trans t) eqn:et; destruct (trans u) eqn:eu; try discriminate lambda; try discriminate mismatch.
 all: try exact (ho.(case_default) i _ _ et eu eq_refl).
 all: try exact (sorts_complete i _ _ et eu).
 all: exact (ho.(case_prods) i _ _ _ _ _ _ et eu).
Qed.
End Heads.
