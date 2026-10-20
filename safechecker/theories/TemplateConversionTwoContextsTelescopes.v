(* Distributed under the terms of the MIT license. *)
(** Dependent telescope comparison uses the certificates for each operand's
    instantiated arguments. Accumulated substitutions stay on their own side. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionPositive TemplateConversionRank
 TemplateConversionPartial TemplateConversionPartialOrder PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsRelevance PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_args_reindex {cf : checker_flags} {Σ : global_env_ext}
 Γ args tel tel' n (same : tel = tel') (cert : C.deep_args Σ Γ args tel n) :
 {cert' : C.deep_args Σ Γ args tel' n &
   certified_derivation_size _ cert' = certified_derivation_size _ cert}.
Proof. subst tel'. exists cert. reflexivity. Qed.

Definition template_split_telescope_relevances (tel : context) : Prop :=
 Forall (fun d => d.(decl_body) = None ->
   Sort.is_sprop (template_relevance_sort d.(decl_name).(binder_relevance)) =
     Sort.is_sprop d.(decl_sort)) tel.

Lemma template_split_telescope_relevances_typed {cf : checker_flags} {Σ : global_env_ext}
 tel : forall Γ, wf_local Σ (Γ ,,, List.rev tel) -> template_split_telescope_relevances tel.
Proof.
 induction tel as [|d tel ih]; intros Γ typed; [constructor|].
 cbn [List.rev] in typed. unfold app_context in typed. rw -app_assoc in typed.
 constructor.
 - intro assumption. destruct d as [na [b|] A s]; [discriminate|].
   exact (template_binder_relevance_sort
     (All_local_env_tip (All_local_env_app_inv typed).1).2).
 - exact (ih (Γ ,, d) typed).
Qed.

Section Walk.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (Γ Δ : context) (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Variable earlier_values : forall a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r),
 csize left + csize right < comparison_forest_size evidence.1 ->
 exists answer, graph body
   (split_compare (trans_local Γ) (trans A) s (trans_local Δ) (trans B) r
     (trans a) (trans b)) (Some answer).

Theorem template_split_certified_telescope_progress tel :
 forall tel' values values' args args' n m
 (left : C.deep_args Σ Γ args (subst_telescope values 0 tel) n)
 (right : C.deep_args Σ Δ args' (subst_telescope values' 0 tel') m),
 Forall2 (fun d e => option_map (fun _ : term => tt) d.(decl_body) = option_map (fun _ : term => tt) e.(decl_body)) tel tel' ->
 template_split_telescope_relevances tel -> template_split_telescope_relevances tel' ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.telescope (trans_local Γ) (trans_local Δ)
   (map trans values) (map trans values') (trans_local tel) (trans_local tel')
   (map trans args) (map trans args')) (Some answer).
Proof.
 induction tel as [|[na [value|] A s] tel ih];
   intros tel' values values' args args' n m left right shapes relL relR bounded;
   destruct tel' as [|[nb [value'|] B r] tel'].
 all: depelim shapes; try discriminate H.
 - depelim left. depelim right. exists true. constructor.
 - destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values 0 _ tel) left)
     as [sourceL sizeL].
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values' 0 _ tel') right)
     as [sourceR sizeR].
   cbn [map_decl] in sourceL, sourceR. depelim sourceL. depelim sourceR.
   change (S (csize sourceL) = csize left) in sizeL.
   change (S (csize sourceR) = csize right) in sizeR.
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values value] values 0 tel)) sourceL)
     as [tailL tailSizeL].
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values' value'] values' 0 tel')) sourceR)
     as [tailR tailSizeR].
   assert (tail_bound : csize tailL + csize tailR <= comparison_forest_size evidence.1).
   { rw tailSizeL tailSizeR.
     eapply Nat.le_trans; [|exact bounded]. rw -sizeL -sizeR. apply Nat.add_le_mono; apply Nat.le_succ_diag_r. }
   destruct (ih tel' (subst0 values value :: values) (subst0 values' value' :: values')
     args args' n m tailL tailR shapes (Forall_inv_tail relL) (Forall_inv_tail relR) tail_bound)
     as [answer continued].
   destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names.
   + exists answer. eapply template_split_telescope_def;
       [exact names|reflexivity|reflexivity|].
     cbn [trans_decl TemplateBasicAst.decl_body].
     rw -(trans_subst value values 0) -(trans_subst value' values' 0).
     exact continued.
   + exists false.
     cbn [trans_local map trans_decl TemplateSplit.telescope TemplateBasicAst.decl_name].
     rw names. constructor.
 - destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values 0 _ tel) left)
     as [sourceL sizeL].
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values' 0 _ tel') right)
     as [sourceR sizeR].
   cbn [map_decl] in sourceL, sourceR. depelim sourceL. depelim sourceR.
   change (S (csize sourceL1 + csize sourceL2 + csize sourceL3) = csize left) in sizeL.
   change (S (csize sourceR1 + csize sourceR2 + csize sourceR3) = csize right) in sizeR.
   destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names.
   2: {
     exists false. cbn [trans_local map trans_decl TemplateSplit.telescope TemplateBasicAst.decl_name].
     rw names. constructor. }
   assert (argument_lower : csize sourceL2 + csize sourceR2 < comparison_forest_size evidence.1).
   { eapply Nat.lt_le_trans; [|exact bounded]. rw -sizeL -sizeR.
     change (csize sourceL2 + csize sourceR2 <
       S (csize sourceL1 + csize sourceL2 + csize sourceL3) +
       S (csize sourceR1 + csize sourceR2 + csize sourceR3)). lia. }
   destruct (earlier_values _ _ _ _ _ _ _ _ _ _ sourceL2 sourceR2 argument_lower)
     as [answer compared].
   assert (argument : graph body (split_compare
     (trans_local Γ) (Ast.subst0 (map trans values) (trans A))
       (template_relevance_sort na.(binder_relevance))
     (trans_local Δ) (Ast.subst0 (map trans values') (trans B))
       (template_relevance_sort nb.(binder_relevance)) (trans a) (trans a0)) (Some answer)).
   { rw -(trans_subst A values 0) -(trans_subst B values' 0).
     eapply template_split_compare_relevance;
       [symmetry; exact (Forall_inv relL eq_refl)
       |symmetry; exact (Forall_inv relR eq_refl)
       |exact compared]. }
   destruct answer.
   + destruct (template_split_args_reindex _ _ _ _ _
       (eq_sym (subst_app_telescope [a] values 0 tel)) sourceL3)
       as [tailL tailSizeL].
     destruct (template_split_args_reindex _ _ _ _ _
       (eq_sym (subst_app_telescope [a0] values' 0 tel')) sourceR3)
       as [tailR tailSizeR].
     assert (tail_bound : csize tailL + csize tailR <= comparison_forest_size evidence.1).
     { rw tailSizeL tailSizeR. eapply Nat.le_trans; [|exact bounded]. rw -sizeL -sizeR.
       change (csize sourceL3 + csize sourceR3 <=
         S (csize sourceL1 + csize sourceL2 + csize sourceL3) +
         S (csize sourceR1 + csize sourceR2 + csize sourceR3)). lia. }
     destruct (ih tel' (a :: values) (a0 :: values') args0 args nargs nargs0 tailL tailR
       shapes (Forall_inv_tail relL) (Forall_inv_tail relR) tail_bound) as [last continued].
     exists last. eapply template_split_telescope_assum;
       [exact names|reflexivity|reflexivity|exact argument|exact continued].
   + exists false. eapply template_split_telescope_assum;
       [exact names|reflexivity|reflexivity|exact argument|constructor].
Qed.

Corollary template_split_certified_telescope_empty_progress tel tel' args args' n m
 (left : C.deep_args Σ Γ args tel n) (right : C.deep_args Σ Δ args' tel' m)
 (typedL : wf_local Σ (Γ ,,, List.rev tel))
 (typedR : wf_local Σ (Δ ,,, List.rev tel'))
 (shapes : Forall2 (fun d e =>
   option_map (fun _ : term => tt) d.(decl_body) =
   option_map (fun _ : term => tt) e.(decl_body)) tel tel')
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, exec (TemplateSplit.telescope (trans_local Γ) (trans_local Δ)
   [] [] (trans_local tel) (trans_local tel') (map trans args) (map trans args')) (Some answer).
Proof.
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 tel)) left)
   as [sourceL sizeL].
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 tel')) right)
   as [sourceR sizeR].
 apply (template_split_certified_telescope_progress tel tel' [] [] args args' n m sourceL sourceR shapes).
 - exact (template_split_telescope_relevances_typed tel Γ typedL).
 - exact (template_split_telescope_relevances_typed tel' Δ typedR).
 - rw sizeL sizeR. exact bounded.
Qed.
End Walk.
