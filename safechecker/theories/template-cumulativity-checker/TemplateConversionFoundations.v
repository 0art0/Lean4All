(* Distributed under the terms of the MIT license. *)
(** Translation, contexts, environment, inference, head reduction, matches and the comparison's correctness.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTranslation] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICInduction PCUICAstUtils.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion.
From Stdlib Require ssreflect ssrbool.
Module TemplateConversionTranslation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Erasure commutes with the syntactic operations used by direct reduction. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICInduction PCUICAstUtils.

Import PCUICToTemplate.
Import TemplateConversion.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma template_lift_mkApps n k f args :
  Ast.lift n k (Ast.mkApps f args) =
  Ast.mkApps (Ast.lift n k f) (map (Ast.lift n k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app.
Qed.

Lemma template_subst_mkApps σ k f args :
  Ast.subst σ k (Ast.mkApps f args) =
  Ast.mkApps (Ast.subst σ k f) (map (Ast.subst σ k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app -AstUtils.mkApps_app.
Qed.

Lemma trans_lift t n k : trans (lift n k t) = Ast.lift n k (trans t).
Proof.
  induction t in n, k |- * using term_forall_list_ind;
    cbn [lift trans Ast.lift];
    try rw template_lift_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma trans_subst t σ k :
  trans (subst σ k t) = Ast.subst (map trans σ) k (trans t).
Proof.
  induction t in σ, k |- * using term_forall_list_ind;
    cbn [subst trans Ast.subst];
    try rw template_subst_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - destruct (Nat.leb k n); cbn; [|reflexivity].
    rw nth_error_map. destruct (nth_error σ (n-k)); cbn.
    + apply trans_lift.
    + reflexivity.
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma template_subst_instance_mkApps u f args :
  subst_instance u (Ast.mkApps f args) =
  Ast.mkApps (subst_instance u f) (map (subst_instance u) args).
Proof.
  destruct args; [reflexivity|]. destruct f;
    cbn [Ast.mkApps subst_instance Ast.subst_instance_constr]; try reflexivity.
  now rw map_app.
Qed.

Lemma trans_subst_instance t u : trans (subst_instance u t) = subst_instance u (trans t).
Proof.
  induction t in u |- * using term_forall_list_ind;
    cbn [subst_instance PCUICAst.subst_instance_constr trans Ast.subst_instance_constr];
    try rw template_subst_instance_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.
End TemplateConversionTranslation.

(** * [TemplateConversionContexts] *)
From MetaRocq.Common Require config.
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICCases PCUICContextSubst PCUICCtxInst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From Stdlib Require Lia.
Module TemplateConversionContexts.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Context and recursive-block operations used by direct Template reduction. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCases PCUICContextSubst PCUICCtxInst PCUICTyping.

Import PCUICToTemplate.

Import TemplateConversion TemplateConversionTranslation PCUICFixArgumentRelevance.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma trans_local_assumption na s A Γ :
  trans_local (vass na s A :: Γ) = Ast.Env.vass na (trans A) :: trans_local Γ.
Proof. reflexivity. Qed.
Lemma trans_local_definition na s b A Γ :
  trans_local (vdef na s b A :: Γ) = Ast.Env.vdef na (trans b) (trans A) :: trans_local Γ.
Proof. reflexivity. Qed.

Lemma trans_decl_subst_instance u d :
  trans_decl (subst_instance u d) =
    TemplateBasicAst.map_decl (subst_instance u) (trans_decl d).
Proof.
  destruct d as [na [body|] A s];
    unfold trans_decl, PCUICEnvironment.subst_instance_decl,
      BasicAst.map_decl_su, TemplateBasicAst.map_decl; cbn;
    now rw !trans_subst_instance.
Qed.

Lemma trans_local_subst_instance u Γ :
  trans_local (subst_instance u Γ) =
    TemplateBasicAst.map_context (subst_instance u) (trans_local Γ).
Proof.
  change (map trans_decl (map (subst_instance u) Γ) =
    map (TemplateBasicAst.map_decl (subst_instance u)) (map trans_decl Γ)).
  rw !map_map. apply map_ext. intro d. apply trans_decl_subst_instance.
Qed.

Lemma template_context_names_trans names Γ : #|names| = #|Γ| ->
  template_context_names names (trans_local Γ) =
    Some (trans_local (map2 set_binder_name names Γ)).
Proof.
  induction names as [|na names ih] in Γ |- *; destruct Γ as [|d Γ];
    cbn [length]; intro same; try discriminate; [reflexivity|].
  cbn [trans_local map template_context_names map2].
  rw (ih Γ ltac:(lia)). destruct d as [old body A s]. reflexivity.
Qed.

Lemma trans_context_assumptions Γ :
  template_assumptions (trans_local Γ) = context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; cbn [trans_local trans_decl template_assumptions context_assumptions];
    cbn in *; now rw ?ih.
Qed.

Lemma trans_decl_subst σ k d :
  trans_decl (map_decl (subst σ k) d) =
  TemplateBasicAst.map_decl (Ast.subst (map trans σ) k) (trans_decl d).
Proof.
  destruct d as [na [b|] A s]; unfold trans_decl, map_decl, TemplateBasicAst.map_decl; cbn;
    now rw !trans_subst.
Qed.

Lemma trans_subst_context σ k Γ :
  trans_local (subst_context σ k Γ) = template_subst_context (map trans σ) k (trans_local Γ).
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  rw subst_context_snoc.
  change (trans_decl (subst_decl σ (#|Γ| + k) d) :: trans_local (subst_context σ k Γ) =
    TemplateBasicAst.map_decl (Ast.subst (map trans σ) (#|trans_local Γ| + k)) (trans_decl d) ::
      template_subst_context (map trans σ) k (trans_local Γ)).
  rw trans_local_length ih. f_equal. apply trans_decl_subst.
Qed.

Lemma trans_extended_subst Γ n :
  map trans (extended_subst Γ n) = template_extended_subst (trans_local Γ) n.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih] in n |- *;
    cbn [extended_subst trans_local trans_decl template_extended_subst]; cbn.
  - reflexivity.
  - rw trans_subst trans_lift ih trans_context_assumptions.
    rw -ih length_map. reflexivity.
  - now rw ih.
Qed.

Lemma trans_expand_lets Γ t :
  trans (expand_lets Γ t) = template_expand_lets (trans_local Γ) (trans t).
Proof.
  unfold expand_lets, expand_lets_k, template_expand_lets.
  rw trans_subst trans_lift trans_extended_subst trans_local_length trans_context_assumptions.
  reflexivity.
Qed.

Definition template_erased_definition (d : def sort term) : TemplateBasicAst.def Ast.term :=
 {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
    TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}.

Lemma trans_fix_context ds :
  trans_local (fix_context ds) = template_fix_context (map template_erased_definition ds).
Proof.
  unfold trans_local, fix_context, template_fix_context.
  rw map_rev map_mapi mapi_map. f_equal. apply mapi_ext. intros k d.
  unfold trans_decl, Ast.Env.vass. cbn. now rw trans_lift.
Qed.

Lemma trans_fix_subst ds :
  map trans (fix_subst ds) = template_recursive_subst false (map template_erased_definition ds).
Proof.
  unfold fix_subst, template_recursive_subst. rw length_map.
  generalize (List.length ds). intro n. induction n as [|n ih]; cbn; [reflexivity|].
  now rw ih.
Qed.

Lemma trans_cofix_subst ds :
  map trans (cofix_subst ds) = template_recursive_subst true (map template_erased_definition ds).
Proof.
  unfold cofix_subst, template_recursive_subst. rw length_map.
  generalize (List.length ds). intro n. induction n as [|n ih]; cbn; [reflexivity|].
  now rw ih.
Qed.

Lemma trans_unfold_fix ds idx :
  template_unfold false (map template_erased_definition ds) idx =
  option_map (fun result => (fst result, trans (snd result))) (unfold_fix ds idx).
Proof.
  unfold template_unfold, unfold_fix. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; [|reflexivity].
  cbn [option_map template_erased_definition]. now rw trans_subst trans_fix_subst.
Qed.

(** [trans] erases lifts, so the Template reading sees through a lift that
    stops the PCUIC one; the two agree wherever the PCUIC one finds a binder. *)
Lemma trans_telescope_binder k t na :
  telescope_binder k t = Some na -> template_telescope_binder k (trans t) = Some na.
Proof.
  induction t in k |- *; cbn; try discriminate; auto.
  destruct k; [trivial|auto].
Qed.

Lemma trans_strip_up t : trans (strip_up t) = trans t.
Proof. induction t; cbn; auto. Qed.

Lemma trans_fix_relevance ds idx d na :
  nth_error ds idx = Some d -> telescope_binder d.(rarg) d.(dtype) = Some na ->
  template_fix_relevance (map template_erased_definition ds) idx = Some na.(binder_relevance).
Proof.
  intros declared binder.
  unfold template_fix_relevance. rw nth_error_map declared /=.
  now rw (trans_telescope_binder _ _ _ binder).
Qed.

Lemma trans_unfold_cofix ds idx :
  template_unfold true (map template_erased_definition ds) idx =
  option_map (fun result => (fst result, trans (snd result))) (unfold_cofix ds idx).
Proof.
  unfold template_unfold, unfold_cofix. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; [|reflexivity].
  cbn [option_map template_erased_definition]. now rw trans_subst trans_cofix_subst.
Qed.

(** The value substitution used by raw iota and motive application is
    exactly the kernel's telescope substitution, including local definitions. *)
Lemma template_context_values_outer_trans Δ args acc :
  (match template_context_values_outer (trans_local Δ) (map trans acc) (map trans args) with
   | Some (values, []) => Some values
   | _ => None
   end) = option_map (map trans) (make_context_subst Δ args acc).
Proof.
  induction Δ as [|[na [body|] A s] Δ ih] in args, acc |- *.
  - destruct args; reflexivity.
  - cbn [trans_local trans_decl map template_context_values_outer make_context_subst].
    cbn. unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst. exact (ih args (subst0 acc body :: acc)).
  - destruct args as [|a args]; [reflexivity|].
    cbn [trans_local trans_decl map template_context_values_outer make_context_subst].
    exact (ih args (a :: acc)).
Qed.

Lemma template_context_values_trans Δ args :
  template_context_values (trans_local Δ) (map trans args) =
    option_map (map trans) (make_context_subst (List.rev Δ) args []).
Proof.
  unfold template_context_values.
  change ((match template_context_values_outer (List.rev (map trans_decl Δ)) [] (map trans args) with
    | Some (values, []) => Some values | _ => None end) =
    option_map (map trans) (make_context_subst (List.rev Δ) args [])).
  rw -map_rev. exact (template_context_values_outer_trans (List.rev Δ) args []).
Qed.

Lemma template_context_values_typed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ Δ args}
  (arguments : ctx_inst (typing Σ) Γ args (List.rev Δ)) :
  template_context_values (trans_local Δ) (map trans args) = Some (map trans (ctx_inst_sub arguments)).
Proof. rw template_context_values_trans (ctx_inst_sub_spec arguments). reflexivity. Qed.

Section TypedFixRelevance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : PCUICNormalInjectivity.DeepTypeCtorInjStatement Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).

(** The direct evaluator's relevance read agrees with the sort of the
    recursive argument's type, for every typed fixpoint application. *)
Lemma template_fix_relevance_typed {Γ ds idx args T narg body a Targ s} :
  typing Σ Γ (mkApps (tFix ds idx) args) T -> unfold_fix ds idx = Some (narg, body) ->
  nth_error args narg = Some a -> typing Σ Γ a.(aa_arg) Targ -> typing Σ Γ Targ (tSort s) ->
  template_fix_relevance (map template_erased_definition ds) idx = Some (relevance_of_sort s).
Proof.
  intros typed unfolded selected argument sorted.
  unfold unfold_fix in unfolded. destruct (nth_error ds idx) as [d|] eqn:declared; [|discriminate].
  injection unfolded as same _. subst narg.
  destruct (fix_argument_binder wfΣ hInj hNorm typed declared selected argument sorted) as [na [binder relevance]].
  rw (trans_fix_relevance ds idx d na declared binder). now rw relevance.
Qed.
End TypedFixRelevance.
End TemplateConversionContexts.

(** * [TemplateConversionInference] *)
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
Module TemplateConversionInference.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Equations for the bare type reader on erased binders and recursive blocks.
    Premises describe smaller-budget calls, so these lemmas can be used by
    simulation induction without assuming exact source annotation recovery. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A recursive block's type is the selected declaration's. *)
Lemma template_immediate_trans_fix declarations Γ ds idx d :
  nth_error ds idx = Some d ->
  template_immediate_type declarations (trans_local Γ) (trans (tFix ds idx)) = Some (trans d.(dtype)).
Proof. intro selected. rw /template_immediate_type /= nth_error_map selected. reflexivity. Qed.

Lemma template_immediate_trans_cofix declarations Γ ds idx d :
  nth_error ds idx = Some d ->
  template_immediate_type declarations (trans_local Γ) (trans (tCoFix ds idx)) = Some (trans d.(dtype)).
Proof. intro selected. rw /template_immediate_type /= nth_error_map selected. reflexivity. Qed.

End TemplateConversionInference.

(** * [TemplateConversionCorrectness] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module TemplateConversionCorrectness.
End TemplateConversionCorrectness.

(** * [TemplateConversionVariables] *)
Module TemplateConversionVariables.
End TemplateConversionVariables.

(** * [TemplateConversionInferenceSoundness] *)
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionBoundary PCUICSubstitution PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
From MetaRocq.SafeChecker Require TemplateInstanceMasks PCUICCertifiedHeadComputation.
From Equations.Prop Require DepElim.
Module TemplateConversionInferenceSoundness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Type-reader simulation cases for erased PCUIC sources. Retyping accounts
    for types that differ from the source's stored annotations. The smaller
    reader calls in the binder cases are premises for simulation induction. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionBoundary PCUICSubstitution PCUICAnnotatedTypingBoundary.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionInference TemplateConversionVariables TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ReaderLeaves.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A trailing type conversion does not prevent reading the canonical type
    fixed by the source node. Reversing its typed conversion chain retypes
    the original subject, so no new annotated subject is constructed. *)
Lemma template_source_head_typing {Γ t A B} :
  typing Σ Γ t A -> head_type Σ Γ t B -> typing Σ Γ t B.
Proof.
  intros typed canonical.
  destruct (typing_head_chain typed) as [C [source chain]].
  pose proof (head_type_unique wfΣ source canonical) as same. subst C.
  exact (type_chain_with_sortings (chain_sym chain)
    (chain_target_sortings_of wfΣ (chain_sym chain)) t typed).
Qed.

End ReaderLeaves.

Section ProductChains.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** A conversion of codomains is a conversion of products; the stored
    codomain sorts compare because both are sorts of the same type. *)
Lemma product_codomain_cstep {Γ na sA A B Y sB sY r}
    (judge : lift_typing typing Σ Γ (j_vass_s na A sA))
    (domain : typing Σ Γ A (tSort sA))
    (c : convSpec0 typing Σ (Γ ,, vass na sA A)  B Y (tSort r))
    (hB : typing Σ (Γ ,, vass na sA A) B (tSort sB))
    (hY : typing Σ (Γ ,, vass na sA A) Y (tSort sY)) :
  cstep Σ Γ (tProd na sA sB A B) (tProd na sA sY A Y).
Proof.
  pose proof (c' := conversion_retype wfΣ c hB).
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (conv_typing wfΣ _  _ _ _ c').2 hY).
  exists (Sort.sort_of_product sA sB).
  eapply conv_Prod; try eassumption; try reflexivity.
  - exact (typing_wf_sort wfΣ domain).
  - exact (typing_wf_sort wfΣ hY).
  - exact (conv_Refl typing Σ Γ  A (tSort sA) domain).
Qed.

(** Lifting a codomain is a chain between the products: raise the product
    to the sort of the lifted one, push the lift into the codomain, compose
    the lifts, pull the outer lift back out and drop it. *)
Lemma product_codomain_raise {Γ na sA A X s s'}
    (judge : lift_typing typing Σ Γ (j_vass_s na A sA))
    (domain : typing Σ Γ A (tSort sA))
    (hX : typing Σ (Γ ,, vass na sA A) X (tSort s))
    (w : wf_sort Σ s') (l : leq_sort (global_ext_constraints Σ) s s') :
  Chain Σ Γ (tProd na sA s A X) (tProd na sA s' A (tUp s s' X)).
Proof.
  pose proof (wA := typing_wf_sort wfΣ domain).
  pose proof (wU := wf_sort_product wA w).
  set (U := Sort.sort_of_product sA s').
  assert (lPU : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA s) U).
  { apply leq_sort_product_mon; [reflexivity|exact l]. }
  assert (lU : leq_sort (global_ext_constraints Σ) s' U) by apply leq_sort_product.
  pose proof (hP := type_Prod Σ Γ na A X sA s judge hX).
  pose proof (hY := type_Up Σ _ X s s' hX w l).
  pose proof (hQ := type_Prod Σ Γ na A (tUp s s' X) sA s' judge hY).
  apply (chain_raise hP wU lPU).
  apply (chain_cons (existT _ U (conv_up_Prod typing Σ Γ  na A X sA s U judge hX wU lPU))).
  unshelve eapply chain_cons; [exact (tProd na sA U A (tUp s' U (tUp s s' X)))| |].
  { exists (Sort.sort_of_product sA U).
    eapply conv_Prod; try eassumption; try reflexivity.
    - exact (conv_Refl typing Σ Γ  A (tSort sA) domain).
    - apply conv_Sym. exact (conv_up_up typing Σ _  X s s' U hX w wU l lU). }
  apply (chain_cons (existT _ U (conv_Sym typing Σ Γ  _ _ _
    (conv_up_Prod typing Σ Γ  na A (tUp s s' X) sA s' U judge hY wU ltac:(reflexivity))))).
  apply (chain_cons (existT _ U (conv_up_refl typing Σ Γ  _ U U hQ wU ltac:(reflexivity)))).
  apply chain_nil.
Qed.

(** Codomains related by a chain under the binder give products related by
    a chain, whatever the codomain sorts. *)
Lemma product_codomain_chain {Γ na sA A}
    (judge : lift_typing typing Σ Γ (j_vass_s na A sA))
    (domain : typing Σ Γ A (tSort sA)) {B C}
    (ch : Chain Σ (Γ ,, vass na sA A) B C) :
  forall sB sC, typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  typing Σ (Γ ,, vass na sA A) C (tSort sC) ->
  Chain Σ Γ (tProd na sA sB A B) (tProd na sA sC A C).
Proof.
  induction ch as [X|X Y Z [r c] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH];
    intros sB sC hB hC.
  - pose proof (st := product_codomain_cstep judge domain
      (conv_Refl typing Σ _  X (tSort sB) hB) hB hC).
    exact (chain_cons st (chain_nil _ _ _)).
  - pose proof (hY := (conv_typing wfΣ _  _ _ _ c).2).
    exact (chain_cons (product_codomain_cstep judge domain c hB hY) (IH r sC hY hC)).
  - pose proof (st := product_codomain_cstep judge domain
      (conv_Refl typing Σ _  X (tSort sB) hB) hB h).
    pose proof (hY := type_Up Σ _ X s s' h w l).
    exact (chain_cons st (chain_trans (product_codomain_raise judge domain h w l) (IH s' sC hY hC))).
  - pose proof (hY := type_Up Σ _ X s s' h w l).
    pose proof (st := product_codomain_cstep judge domain
      (conv_Refl typing Σ _  _ (tSort sB) hB) hB hY).
    exact (chain_cons st (chain_trans (chain_sym (product_codomain_raise judge domain h w l)) (IH s sC h hC))).
Qed.
End ProductChains.

Section Binders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_product_retyping {Γ na sA sB readA readB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (read_domain : typing Σ Γ A (tSort readA))
  (read_codomain : typing Σ (Γ ,, vass na sA A) B (tSort readB)) :
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product readA readB)).
Proof.
  assert (judge : lift_typing typing Σ Γ (j_vass_s na A sA)).
  { split; [exact tt|]. exists sA. split; [exact domain|now split]. }
  pose proof (wfΓ := typing_wf_local domain).
  pose proof (old_wf := wf_sort_product (typing_wf_sort wfΣ domain) (typing_wf_sort wfΣ codomain)).
  pose proof (new_wf := wf_sort_product (typing_wf_sort wfΣ read_domain) (typing_wf_sort wfΣ read_codomain)).
  pose proof (domain_sorts := sort_of_type_unique wfΣ hNorm hInj domain read_domain).
  pose proof (codomain_sorts := sort_of_type_unique wfΣ hNorm hInj codomain read_codomain).
  eapply type_Conv.
  - exact (type_Prod Σ Γ na A B sA sB judge codomain).
  - exact (type_Sort Σ Γ _ wfΓ new_wf).
  - apply conv_Sort; [exact wfΓ|exact old_wf|exact new_wf|].
    now apply compare_sort_product'.
Qed.

Lemma template_lambda_retyping {Γ na sA sB sC A B C body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B)
  (inferred : typing Σ (Γ ,, vass na sA A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vass na sA A) body C) :
  typing Σ Γ (tLambda na sA sB A B body) (tProd na sA sC A C).
Proof.
  assert (judge : lift_typing typing Σ Γ (j_vass_s na A sA)).
  { split; [exact tt|]. exists sA. split; [exact domain|now split]. }
  pose proof (chain := product_codomain_chain wfΣ hInj hNorm judge domain
    (typing_unique wfΣ _ body B C typed_body inferred_body) sB sC cached inferred).
  exact (type_chain_with_sortings chain (chain_target_sortings_of wfΣ chain) _
    (type_Lambda Σ Γ na A body B sA sB judge cached typed_body)).
Qed.

Lemma template_let_retyping {Γ na sA sB sC A B C a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B)
  (inferred : typing Σ (Γ ,, vdef na sA a A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vdef na sA a A) body C) :
  typing Σ Γ (tLetIn na sA a A body B) (subst0 [a] C).
Proof.
  assert (judge : lift_typing typing Σ Γ
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance)))).
  { split; [exact value|]. exists sA. split; [exact domain|now split]. }
  pose proof (subjects := reconstructed_let_conversion wfΣ hInj hNorm
    domain domain relevance (conv_Refl typing Σ Γ  A (tSort sA) domain)
    (conv_Refl typing Σ Γ  a A value) cached
    (conv_Refl typing Σ _  body B typed_body) inferred_body).
  pose proof (new_at_old := (conv_typing wfΣ _  _ _ _ subjects).2).
  pose proof (new_at_new := type_LetIn Σ Γ na a A body C sA sC judge inferred inferred_body).
  eapply typing_along_conv_path.
  - exact (typing_unique_path wfΣ _ _ _ _ new_at_old new_at_new).
  - exact (type_LetIn Σ Γ na a A body B sA sB judge cached typed_body).
Qed.

End Binders.

Section Applications.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Reading a different product for the same function changes the result
    type without changing the source application. Product injectivity supplies
    the cache comparisons; typing uniqueness transfers the resulting type. *)
Lemma template_application_retyping
  {Γ na na' sA sA' sB sB' A A' B B' f a}
  (old_head : typing Σ Γ f (tProd na sA sB A B))
  (argument : typing Σ Γ a A)
  (new_head : typing Σ Γ f (tProd na' sA' sB' A' B')) :
  typing Σ Γ (tApp na sA sB A B f a) (subst0 [a] B').
Proof.
  pose proof (agreed := reconstructed_application_conversion wfΣ hInj hNorm
    (conv_Refl typing Σ Γ  f _ old_head)
    (conv_Refl typing Σ Γ  a _ argument) new_head).
  destruct (conv_typing wfΣ Γ  _ _ _ agreed) as [old_at_old new_at_old].
  assert (new_at_new : typing Σ Γ (tApp na' sA' sB' A' B' f a) (subst0 [a] B')).
  { eapply template_source_head_typing; [exact wfΣ|exact new_at_old|constructor]. }
  eapply typing_along_conv_path; [|exact old_at_old].
  exact (typing_unique_path wfΣ _ _ _ _ new_at_old new_at_new).
Qed.
End Applications.

Section ReaderBounds.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_typed_rel_lookup {Γ i A} (typed : typing Σ Γ (tRel i) A) :
  {d : context_decl & nth_error Γ i = Some d}.
Proof.
  destruct (typing_head_chain typed) as [C [head chain]].
  depelim head. eexists; eassumption.
Qed.

Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

End ReaderBounds.

(** A head whose type is read without recursion has it read exactly. *)
Definition template_immediate_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
  declarations Γ t : Type :=
  {C : term & (typing Σ Γ t C) *
    (template_immediate_type declarations (trans_local Γ) (trans t) = Some (trans C))}.

Section StableReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Theorem template_rel_immediate_complete declarations {Γ i A}
  (typed : typing Σ Γ (tRel i) A) :
  template_immediate_complete Σ declarations Γ (tRel i).
Proof.
  destruct (template_typed_rel_lookup typed) as [d selected].
  exists (lift (S i) 0 d.(decl_type)). split.
  - eapply template_source_head_typing; [exact wfΣ|exact typed|]. now constructor.
  - change (option_map (fun d => Ast.lift (S i) 0 d.(TemplateBasicAst.decl_type))
      (nth_error (trans_local Γ) i) = Some (trans (lift (S i) 0 d.(decl_type)))).
    rw /trans_local nth_error_map selected /= /trans_decl /= TemplateConversionTranslation.trans_lift. reflexivity.
Qed.

Theorem template_sort_immediate_complete declarations {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  template_immediate_complete Σ declarations Γ (tSort s).
Proof.
  exists (tSort (Sort.super s)). split; [|reflexivity].
  eapply template_source_head_typing; [exact wfΣ|exact typed|constructor].
Qed.

Theorem template_fix_immediate_complete declarations {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  template_immediate_complete Σ declarations Γ (tFix ds idx).
Proof.
  destruct (inversion_tFix typed) as [d [context [guard [selected rest]]]].
  exists d.(dtype). split; [|exact (template_immediate_trans_fix declarations Γ ds idx d selected)].
  eapply template_source_head_typing; [exact wfΣ|exact typed|]. now constructor.
Qed.

Theorem template_cofix_immediate_complete declarations {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  template_immediate_complete Σ declarations Γ (tCoFix ds idx).
Proof.
  destruct (inversion_tCoFix typed) as [d [context [guard [selected rest]]]].
  exists d.(dtype). split; [|exact (template_immediate_trans_cofix declarations Γ ds idx d selected)].
  eapply template_source_head_typing; [exact wfΣ|exact typed|]. now constructor.
Qed.

Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

End StableReaders.
End TemplateConversionInferenceSoundness.

(** * [TemplateConversionEnvironment] *)
Module TemplateConversionEnvironment.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declaration lookup for the direct Template evaluator. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionInference TemplateConversionInferenceSoundness TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_lookup_translated ds raw kn :
  trans_global_decls ds = Some raw ->
  template_lookup raw kn =
    match lookup_global ds kn with
    | Some d => trans_global_decl kn d
    | None => None
    end.
Proof.
  induction ds as [|[name d] ds ih] in raw |- *.
  - cbn. intros same. inversion same. reflexivity.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name d) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros same. inversion same; subst raw. cbn [template_lookup template_shared_lookup template_equal_lookup template_lookup_list lookup_global].
    destruct (ReflectEq.eqb_spec name kn) as [same_name|different].
    + subst name. rw !ReflectEq.eqb_refl. exact (eq_sym decl).
    + assert (other : eqb kn name = false).
      { destruct (ReflectEq.eqb_spec kn name); [congruence|reflexivity]. }
      rw other. exact (ih rest tail).
Qed.

(** Quotient constants survive translation by name, so the names registered
    by [template_universes] cover every Template declaration carrying a
    quotient kind. *)
Lemma template_quots_translated ds raw :
  trans_global_decls ds = Some raw ->
  template_quots_of raw = pcuic_quots_of ds.
Proof.
  induction ds as [|[name d] ds ih] in raw |- *.
  - cbn. intros same. inversion same. reflexivity.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name d) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros same. inversion same; subst raw.
    unfold template_quots_of, pcuic_quots_of. cbn [filter snd].
    specialize (ih rest tail). unfold template_quots_of, pcuic_quots_of in ih.
    destruct d as [cb|md]; cbn [trans_global_decl] in decl.
    + injection decl as <-. cbn [trans_constant_body Ast.Env.cst_quot].
      destruct (cst_quot cb); cbn [map fst]; now rw ih.
    + destruct (trans_minductive_body name md); cbn [option_map] in decl; [|discriminate].
      injection decl as <-. exact ih.
Qed.

(** The masks survive translation: the Template test on a translated block
    is, by definition, the test [pcuic_masks_of] runs (TO_REVIEW note 160). *)
Lemma template_masks_translated ds raw :
  trans_global_decls ds = Some raw ->
  template_masks_of raw = pcuic_masks_of ds.
Proof.
  induction ds as [|[name d] ds ih] in raw |- *.
  - cbn. intros same. inversion same. reflexivity.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name d) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros same. inversion same; subst raw.
    specialize (ih rest tail).
    destruct d as [cb|md]; cbn [trans_global_decl] in decl.
    + injection decl as <-. cbn [template_masks_of pcuic_masks_of]. exact ih.
    + destruct (trans_minductive_body name md) as [md'|] eqn:block; cbn [option_map] in decl; [|discriminate].
      injection decl as <-. cbn [template_masks_of pcuic_masks_of].
      rw (PCUICToTemplateMovable.template_block_masks_trans _ _ _ block). now rw ih.
Qed.

Lemma template_summary_translated ds raw :
  trans_global_decls ds = Some raw ->
  template_summary_of raw = pcuic_summary_of ds.
Proof.
  intros translated. unfold template_summary_of, template_equal_summary, template_summary_reference, pcuic_summary_of.
  rw (template_quots_translated _ _ translated).
  now rw (template_masks_translated _ _ translated).
Qed.

Lemma template_quot_registered_of_names ds kn cb :
  template_lookup ds kn = Some (Ast.Env.ConstantDecl cb) -> cb.(Ast.Env.cst_quot) <> None ->
  existsb (fun c => eqb c kn) (template_quots_of ds) = true.
Proof.
  induction ds as [|[name d] ds ih]; cbn [template_lookup template_shared_lookup template_equal_lookup template_lookup_list]; [discriminate|].
  unfold template_quots_of. cbn [filter snd].
  destruct (eqb name kn) eqn:test.
  - apply ReflectEq.eqb_eq in test. subst name. intros found quot. injection found as ->.
    destruct (Ast.Env.cst_quot cb); [|contradiction]. cbn [map fst existsb].
    apply Bool.orb_true_iff. left. apply ReflectEq.eqb_refl.
  - intros found quot. specialize (ih found quot).
    unfold template_quots_of in ih.
    destruct d as [cb'|]; [destruct (Ast.Env.cst_quot cb')|]; cbn in ih |- *; try exact ih.
    rw ih. apply Bool.orb_true_r.
Qed.

Lemma pcuic_quot_registered_of_lookup ds kn d :
  lookup_global ds kn = Some (PCUICEnvironment.ConstantDecl d) -> d.(cst_quot) <> None ->
  existsb (fun c => eqb c kn) (pcuic_quots_of ds) = true.
Proof.
  induction ds as [|[name decl] ds ih]; cbn [lookup_global fst snd]; [discriminate|].
  unfold pcuic_quots_of. cbn [filter snd].
  destruct (eqb kn name) eqn:test.
  - apply ReflectEq.eqb_eq in test. subst name. intros found quot. injection found as ->.
    destruct (cst_quot d); [|contradiction]. cbn [map fst existsb].
    apply Bool.orb_true_iff. left. apply ReflectEq.eqb_refl.
  - intros found quot. specialize (ih found quot). unfold pcuic_quots_of in ih.
    destruct decl as [d'|]; [destruct (cst_quot d')|]; cbn in ih |- *; try exact ih.
    rw ih. apply Bool.orb_true_r.
Qed.

Definition template_quot_complete (ds : Ast.Env.global_declarations) (universes : template_universe_comparison) : Prop :=
  forall kn cb, template_lookup ds kn = Some (Ast.Env.ConstantDecl cb) -> cb.(Ast.Env.cst_quot) <> None ->
    template_quot_registered universes kn = true.

Lemma template_universes_quot_complete {cf : checker_flags} (Σ : global_env_ext) declarations :
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
  template_quot_complete declarations (template_universes Σ).
Proof.
  intros translated kn cb found quot. unfold template_quot_registered.
  change (template_quot_names (template_universes Σ))
    with (pcuic_quots_of Σ.1.(PCUICEnvironment.declarations)).
  rw -(template_quots_translated _ _ translated). exact (template_quot_registered_of_names _ _ _ found quot).
Qed.

Lemma template_lookup_translated_some ds raw kn d :
  trans_global_decls ds = Some raw -> lookup_global ds kn = Some d ->
  {rd : Ast.Env.global_decl &
    (trans_global_decl kn d = Some rd) * (template_lookup raw kn = Some rd)}.
Proof.
  induction ds as [|[name item] ds ih] in raw, d |- *.
  - cbn [lookup_global]. intros translated impossible. discriminate.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name item) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros translated. inversion translated; subst raw.
    cbn [lookup_global template_lookup template_shared_lookup template_equal_lookup template_lookup_list fst snd].
    destruct (eqb kn name) eqn:same.
    + apply ReflectEq.eqb_eq in same. subst name. rw ReflectEq.eqb_refl. intros selected. inversion selected; subst d.
      exists rd. exact (decl, eq_refl).
    + assert (other : eqb name kn = false).
      { destruct (ReflectEq.eqb_spec name kn); [subst name; now rw ReflectEq.eqb_refl in same|reflexivity]. }
      rw other. exact (ih rest d tail).
Qed.

Lemma template_translated_nth {X Y : Type} (f : X -> option Y) xs ys i x :
  map_option_out (map f xs) = Some ys -> nth_error xs i = Some x ->
  {y : Y & (nth_error ys i = Some y) * (f x = Some y)}.
Proof.
  induction xs as [|a xs ih] in ys, i |- *.
  - destruct i; cbn; intros translated impossible; discriminate.
  - cbn [map map_option_out]. destruct (f a) as [b|] eqn:first; [|discriminate].
    destruct (map_option_out (map f xs)) as [rest|] eqn:tail; [|discriminate].
    intros translated. inversion translated; subst ys.
    destruct i as [|i]; cbn [nth_error].
    + intros selected. inversion selected; subst x. exists b. split; [reflexivity|exact first].
    + exact (ih rest i eq_refl).
Qed.

Lemma template_inductive_translated ds raw ind md id :
  trans_global_decls ds = Some raw ->
  lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some id ->
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive raw ind = Some (rmd, rid))}}.
Proof.
  intros translated declared selected.
  destruct (template_lookup_translated_some _ _ _ _ translated declared) as [rd [body lookup]].
  cbn [trans_global_decl] in body.
  destruct (trans_minductive_body _ md) as [rmd|] eqn:block; [|discriminate].
  inversion body; subst rd.
  unfold trans_minductive_body in block.
  destruct (map_option_out _) as [bodies|] eqn:components; [|discriminate].
  inversion block; subst rmd.
  destruct (template_translated_nth _ _ _ _ _ components selected) as [rid [found one]].
  eexists; exists rid. split; [split; [exact block|exact one]|].
  unfold template_inductive. rw lookup. cbn. rw found. reflexivity.
Qed.

(** The quotient reductions of the Template step only read constants, so
    their lemmas are stated for any Template declarations that translate the
    constants of [Σ] in both directions. *)
Definition template_constants_translated {cf : checker_flags} (Σ : global_env_ext)
  (declarations : Ast.Env.global_declarations) : Type :=
  (forall c decl, declared_constant Σ c decl ->
     template_lookup declarations c = Some (Ast.Env.ConstantDecl (trans_constant_body decl)))
  × (forall c cb, template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
     ∑ decl, declared_constant Σ c decl × cb = trans_constant_body decl).

Section Constants.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_constant kn cb :
  declared_constant Σ kn cb ->
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb)).
Proof.
  intro declared. rw (template_lookup_translated _ _ _ translated).
  pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  change (lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some (ConstantDecl cb)) in found.
  rw found. reflexivity.
Qed.

Lemma template_constants_of_translation : template_constants_translated Σ declarations.
Proof.
  split; [exact template_declared_constant|].
  intros c cb lookup. rw (template_lookup_translated _ _ _ translated) in lookup.
  destruct (lookup_global _ c) as [[d|m]|] eqn:found.
  - cbn in lookup. injection lookup as <-. exists d. split; [|reflexivity].
    apply declared_constant_from_gen. exact found.
  - cbn in lookup. destruct (trans_minductive_body c m); discriminate lookup.
  - discriminate lookup.
Qed.

Theorem template_constant_immediate_complete {Γ kn inst A}
  (typed : typing Σ Γ (tConst kn inst) A) :
  template_immediate_complete Σ declarations Γ (tConst kn inst).
Proof.
  destruct (typing_head_chain typed) as [C [head chain]]. depelim head.
  match goal with declared : declared_constant _ _ ?cb |- _ =>
    exists (subst_instance inst cb.(cst_type)); split;
      [eapply template_source_head_typing; [exact wfΣ|exact typed|]; now constructor|];
    rw /template_immediate_type /= (template_declared_constant _ _ declared); cbn;
    now rw trans_subst_instance
  end.
Qed.

End Constants.

Lemma template_translated_inductive_type kn count params instance id rid :
  trans_one_ind_body kn count params instance id = Some rid ->
  rid.(Ast.Env.ind_type) = trans id.(ind_type).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.

Lemma template_translated_inductive_constructors kn count params instance id rid :
  trans_one_ind_body kn count params instance id = Some rid ->
  rid.(Ast.Env.ind_ctors) = map (trans_constructor_body kn count params instance) id.(ind_ctors).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.

Section Inductives.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_inductive {ind md id} (declared : declared_inductive Σ ind md id) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}}.
Proof.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  destruct found as [block selected].
  exact (template_inductive_translated _ _ _ _ _ translated block selected).
Qed.

Lemma template_declared_constructor {ind k md id cd}
  (declared : declared_constructor Σ (ind, k) md id cd) :
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_constructor declarations ind k = Some (rmd,
      trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd))}.
Proof.
  destruct declared as [inductive constructor].
  destruct (template_declared_inductive inductive) as [rmd [rid [[block body] lookup]]].
  exists rmd. split; [exact block|]. unfold template_constructor. rw lookup.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor.
  reflexivity.
Qed.

Lemma template_immediate_bare_inductive Γ ind inst md id :
  declared_inductive Σ ind md id ->
  template_immediate_type declarations (trans_local Γ) (Ast.tInd ind inst) =
    Some (trans (subst_instance inst id.(ind_type))).
Proof.
  intro declared. destruct (template_declared_inductive declared) as [rmd [rid [[block body] lookup]]].
  rw /template_immediate_type /= lookup /=.
  rw (template_translated_inductive_type _ _ _ _ _ _ body) trans_subst_instance. reflexivity.
Qed.

End Inductives.

End TemplateConversionEnvironment.

(** * [TemplateConversionBlock] *)
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require TemplateIndCheck TemplateBlockReadback.
Module TemplateConversionBlock.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Restoring the mutual inductive references in translated constructors. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICInduction PCUICAstUtils.
Import PCUICUnivSubstitutionConv.

Import PCUICToTemplate.
Import TemplateSyntaxEquality TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionEnvironment TemplateIndCheck TemplateBlockReadback.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition template_block_values {X : Type} kn u (bodies : list X) :=
  List.rev (mapi (fun i _ => Ast.tInd (mkInd kn i) u) bodies).

Lemma template_block_values_length {X : Type} kn u (bodies : list X) :
  #|template_block_values kn u bodies| = #|bodies|.
Proof. unfold template_block_values. now rw List.length_rev mapi_length. Qed.

Lemma template_block_values_nth {X : Type} kn u (bodies : list X) i :
  i < #|bodies| ->
  nth_error (template_block_values kn u bodies) i =
    Some (Ast.tInd (mkInd kn (#|bodies| - S i)) u).
Proof.
  intro bound. unfold template_block_values.
  assert (reversed_bound : i < #|List.rev (mapi (fun i _ => Ast.tInd (mkInd kn i) u) bodies)|).
  { now rw List.length_rev mapi_length. }
  rw (nth_error_rev _ i reversed_bound).
  rw rev_involutive List.length_rev mapi_length nth_error_mapi.
  destruct (nth_error bodies (#|bodies| - S i)) as [body|] eqn:selected; [reflexivity|].
  apply nth_error_None in selected. lia.
Qed.

Lemma template_subst_block_rel {X : Type} kn u (bodies : list X) k i :
  Ast.subst (template_block_values kn u bodies) k (Ast.tRel i) =
    name_inductive_block kn #|bodies| k u (Ast.tRel i).
Proof.
  cbn [Ast.subst name_inductive_block].
  destruct (Nat.leb_spec k i) as [lower|upper].
  - rw (proj2 (Nat.ltb_ge i k) lower).
    destruct (Nat.ltb_spec i (k + #|bodies|)) as [inside|outside].
    + rw (template_block_values_nth kn u bodies (i-k) ltac:(lia)). reflexivity.
    + assert (missing : nth_error (template_block_values kn u bodies) (i-k) = None).
      { apply nth_error_None. rw template_block_values_length. lia. }
      rw missing template_block_values_length. reflexivity.
  - rw (proj2 (Nat.ltb_lt i k) upper). reflexivity.
Qed.

Lemma template_subst_block {X : Type} kn u (bodies : list X) t k :
  Ast.subst (template_block_values kn u bodies) k t =
    name_inductive_block kn #|bodies| k u t.
Proof.
  induction t in k |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [Ast.subst name_inductive_block];
    unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold Ast.tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [Ast.pinvert ?p] =>
      let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  apply template_subst_block_rel.
Qed.

Lemma template_name_block_instance kn count k u inst t :
  subst_instance inst (name_inductive_block kn count k u t) =
    name_inductive_block kn count k (subst_instance inst u) (subst_instance inst t).
Proof.
  induction t in k |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [subst_instance Ast.subst_instance_constr name_inductive_block];
    try rw template_subst_instance_mkApps;
    unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold Ast.tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [Ast.pinvert ?p] =>
      let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  destruct (n <? k); [reflexivity|]. destruct (n <? k + count); reflexivity.
Qed.

Lemma template_translated_block_length kn md raw :
  trans_minductive_body kn md = Some raw ->
  #|raw.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  intro same. inversion same. cbn.
  pose proof (map_option_out_length _ _ translated) as lengths.
  rw length_map in lengths. symmetry. exact lengths.
Qed.

Lemma template_subst_context_alt values base ctx :
  template_subst_context values base ctx =
  mapi (fun i d => TemplateBasicAst.map_decl
    (Ast.subst values (base + (Nat.pred #|ctx| - i))) d) ctx.
Proof.
  induction ctx as [|d ctx ih]; [reflexivity|].
  rw mapi_cons. cbn [template_subst_context length Nat.pred Nat.sub].
  unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
  f_equal.
  - rw Nat.sub_0_r. now rw Nat.add_comm.
  - rw ih. apply mapi_ext. intros i decl. f_equal. f_equal. lia.
Qed.

Lemma template_subst_block_context {X} kn inst (bodies : list X) base ctx :
  template_subst_context (template_block_values kn inst bodies) base ctx =
  name_block_context kn #|bodies| base inst ctx.
Proof.
  rw template_subst_context_alt. unfold name_block_context.
  apply mapi_ext. intros i [na [body|] A];
    unfold TemplateBasicAst.map_decl; cbn; now rw !template_subst_block.
Qed.

Lemma template_name_block_context_instance kn count base u inst ctx :
  TemplateBasicAst.map_context (subst_instance inst) (name_block_context kn count base u ctx) =
  name_block_context kn count base (subst_instance inst u)
    (TemplateBasicAst.map_context (subst_instance inst) ctx).
Proof.
  unfold name_block_context, TemplateBasicAst.map_context.
  rw map_mapi length_map mapi_map. apply mapi_ext.
  intros i [na [body|] A]; unfold TemplateBasicAst.map_decl; cbn;
    now rw !template_name_block_instance.
Qed.

(** Constructor fields contain abstract references to the mutual block.
    Restoring those references commutes with universe instantiation. *)
Theorem template_constructor_fields_restored {cf : checker_flags} {Σ : global_env_ext}
  ind inst md raw cd
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  template_subst_context (template_inductive_subst ind inst raw) #|md.(ind_params)|
    (TemplateBasicAst.map_context (subst_instance inst)
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args)) =
  trans_local (subst_instance inst cd.(cstr_args)).
Proof.
  unfold template_inductive_subst.
  fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
  rw template_subst_block_context (template_translated_block_length _ _ _ translated).
  pose proof (identity := subst_instance_id_mdecl Σ inst md consistent).
  rw -{1}identity -template_name_block_context_instance.
  destruct (translated_constructor_naming ind.(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) as [fields rest].
  rw fields.
  now rw trans_local_subst_instance.
Qed.

Theorem template_constructor_type_restored {cf : checker_flags} {Σ : global_env_ext}
  ind inst md raw cd
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  TemplateConversion.template_constructor_type ind inst raw
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
    trans (subst_instance inst cd.(cstr_type)).
Proof.
  unfold TemplateConversion.template_constructor_type, template_inductive_subst.
  change (Ast.subst (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)) 0
    (subst_instance inst (abstract_inductive_block ind.(inductive_mind) #|md.(ind_bodies)| 0
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans cd.(cstr_type)))) =
    trans (subst_instance inst cd.(cstr_type))).
  rw template_subst_block (template_translated_block_length _ _ _ translated).
  pose proof (subst_instance_id_mdecl Σ inst md consistent) as identity.
  rw -{1}identity -template_name_block_instance.
  rw (name_abstract_trans _ _ _ cd.(cstr_type) 0).
  now rw trans_subst_instance.
Qed.

Section ConstructorReader.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Theorem template_immediate_constructor_type Γ ind k inst md id cd :
  declared_constructor Σ (ind,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  template_immediate_type declarations (trans_local Γ) (Ast.tConstruct ind k inst) =
    Some (trans (subst_instance inst cd.(cstr_type))).
Proof.
  intros declared consistent.
  destruct (template_declared_constructor wfΣ translated declared) as [raw [block lookup]].
  rw /template_immediate_type /= lookup.
  rw (template_constructor_type_restored ind inst md raw cd block consistent). reflexivity.
Qed.
End ConstructorReader.
End TemplateConversionBlock.

(** * [TemplateConversionHeadReduction] *)
From MetaRocq.PCUIC Require PCUICClosedTyp PCUICAnnotatedProjection PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICChainCollapse.
From Equations Require Equations.
Module TemplateConversionHeadReduction.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed source witnesses and uniform budgets for head contractions. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAstUtils PCUICCases PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedProjection PCUICAnnotatedTypingUnique PCUICGlobalEnv.
Import PCUICComputationalNormalSound PCUICNormalInjectivity PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICNormalCertificate PCUICChainCollapse.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionEnvironment TemplateCheckCompleteness.
Import Equations.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** No typing premise is built into a contraction. In particular the two
    annotation caches of a beta redex need not agree. *)
Inductive template_head_contraction {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_local i d body :
    nth_error Γ i = Some d -> d.(decl_body) = Some body ->
    template_head_contraction Σ Γ (tRel i) (lift (S i) 0 body)
| template_head_delta kn inst cb body :
    declared_constant Σ kn cb -> cb.(cst_body) = Some body ->
    template_head_contraction Σ Γ (tConst kn inst) (subst_instance inst body)
| template_head_zeta na sA a A body B :
    template_head_contraction Σ Γ (tLetIn na sA a A body B) (subst0 [a] body)
| template_head_beta na sa sb A B na' sa' sb' A' B' body a :
    template_head_contraction Σ Γ
      (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) a) (subst0 [a] body)
| template_head_cofix_projection p u pars s ds idx args narg fn :
    unfold_cofix ds idx = Some (narg, fn) ->
    template_head_contraction Σ Γ
      (tProj p u pars s (mkApps (tCoFix ds idx) args))
      (tProj p u pars s (mkApps fn args))
| template_head_constructor_projection p u pars s args inst arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    template_head_contraction Σ Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args)) arg.

Inductive template_head_contractions {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_done t : template_head_contractions Σ Γ t t
| template_head_next t u v : template_head_contraction Σ Γ t u ->
    template_head_contractions Σ Γ u v -> template_head_contractions Σ Γ t v.

Section HeadSimulation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Projection typing forces agreement of the two universe instances. This
    check is not needed in the raw projection evaluator. *)
Lemma template_projection_instance_agreement {Γ p u pars s args inst T}
  (typed : typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args)) T) :
  normal_form_eqb Σ (normal_instance u) (normal_instance inst) = true.
Proof.
  destruct (annotated_projection_inversion typed)
    as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
  pose proof (constructor := declared_projection_constructor' declared).
  destruct (ComputationalSoundness.typing_principal scrutinee) as [A [head [principal chain]]].
  assert (shape : A = tInd p.(proj_ind) inst (List.firstn (context_assumptions md.(ind_params)) args)).
  { rw (head_type_unique wfΣ head (head_Construct Σ Γ p.(proj_ind) 0 inst args md id cd constructor)).
    rw /cstr_node_type /cstr_node_indices (ComputationalSoundness.record_cstr_indices_nil wfΣ declared) /= app_nil_r.
    reflexivity. }
  rw shape in principal, chain.
  destruct (annotated_typing_boundary principal) as [sleft sorted_left].
  destruct (annotated_typing_boundary scrutinee) as [sright sorted_right].
  destruct (chain_ind_collapse wfΣ hNorm hInj sorted_left chain) as [converted|lifted];
    [|exfalso; exact (PCUICChainCollapse.var_nodes_projection_absurd wfΣ declared lifted)].
  destruct (type_ctor_inj_ind_injective hInj Γ p.(proj_ind) inst u
    (List.firstn (context_assumptions md.(ind_params)) args) pars sleft sright sleft
    sorted_left sorted_right converted) as [[md' [id' [declared' [cu [cu' [instances arguments]]]]]]
      |[md' [id' [v0 [declared' [variance [_ [_ [instances arguments]]]]]]]]].
  2:{ exfalso. eapply (PCUICChainCollapse.var_nodes_projection_absurd wfΣ declared).
      eexists _, _, _, _, _, md', id', v0.
      exact (eq_refl, (eq_refl, (declared', (variance, (instances, arguments))))). }
  apply normal_form_eqb_sym. apply (normal_instance_eqb_spec Σ). exact instances.
Qed.

Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

End HeadSimulation.
End TemplateConversionHeadReduction.

(** * [TemplateConversionCase] *)
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICUnivSubst PCUICEquality PCUICCaseInstantiation PCUICAnnotatedBeta PCUICWeakeningEnvTyp PCUICBranchInstantiation PCUICClosed PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICContextSelfInstantiation PCUICConstructorObserver PCUICAlphaCase PCUICChainCollapse PCUICNormalCertificate.
Module TemplateConversionCase.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Instantiating case metadata in the direct Template checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases PCUICCtxInst PCUICContextSubst PCUICSigmaCalculus PCUICUnivSubst PCUICCumulativitySpec PCUICEquality PCUICCaseInstantiation PCUICAnnotatedBeta PCUICWeakeningEnvTyp PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICAnnotatedTypingUnique PCUICBranchInstantiation PCUICAnnotatedTypingBoundary.
Import PCUICClosed PCUICLiftSubst PCUICAnnotatedSpine.
Import PCUICRenameTyp.
Import PCUICUnivSubstitutionConv PCUICNormalForms PCUICNormalSound PCUICNormalInjectivity PCUICComputationalNormalSound PCUICContextSelfInstantiation PCUICConstructorObserver PCUICAlphaCase PCUICChainCollapse PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionBlock TemplateConversionEnvironment TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionHeadReduction TemplateCheckCompleteness TemplateBlockReadback.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_erased_predicate (p : predicate term) : Ast.predicate Ast.term :=
  {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
     Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
     Ast.pinvert := Some (map trans p.(pindices)) |}.

Definition template_erased_branch (br : branch term) : Ast.branch Ast.term :=
  {| Ast.bcontext := map decl_name br.(bcontext); Ast.bbody := trans br.(bbody) |}.

Lemma template_translated_parameters kn md raw :
  trans_minductive_body kn md = Some raw ->
  raw.(Ast.Env.ind_params) = trans_local md.(ind_params).
Proof.
  unfold trans_minductive_body. destruct (map_option_out _) as [bodies|]; [|discriminate].
  intro found. inversion found. reflexivity.
Qed.

Lemma template_translated_indices kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_indices) = trans_local id.(ind_indices).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro found. inversion found. reflexivity.
Qed.

Lemma template_translated_relevance kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_relevance) = id.(ind_relevance).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Lemma template_translated_elimination kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  id.(ind_kelim) = Some raw.(Ast.Env.ind_kelim).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Section Instantiation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ : context}.

(** The runtime materializes parameter lets. The kernel instead expands
    those lets before substituting the assumption arguments. The contexts
    are equal, including when either telescope contains definitions. *)
Theorem template_indices_context_trans kn md id rawmd rawid inst params
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
  (arguments : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params)))) :
  template_indices_context inst rawmd rawid (map trans params) =
    Some (trans_local (inst_case_context params inst (expand_lets_ctx md.(ind_params) id.(ind_indices)))).
Proof.
  unfold template_indices_context, template_parameter_values.
  rw (template_translated_parameters _ _ _ block) (template_translated_indices _ _ _ _ _ _ body).
  rw -!trans_local_subst_instance (template_context_values_typed arguments).
  rw -trans_subst_context. f_equal.
  pose proof (sub := ctx_inst_context_subst arguments).
  rw (context_subst_subst_extended_subst _ _ _ sub).
  rw subst_context_map_subst_expand_lets.
  - pose proof (size := ctx_inst_length arguments).
    rw context_assumptions_rev in size. rw List.length_rev. exact (eq_sym size).
  - unfold inst_case_context. now rw subst_instance_expand_lets_ctx.
Qed.

Theorem template_fields_context_trans ind md cd rawmd inst params names
  (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
  (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params))))
  (names_length : #|names| = #|cd.(cstr_args)|) :
  template_fields_context ind inst rawmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans params) names =
  Some (trans_local (map2 set_binder_name names
    (inst_case_context params inst (cstr_branch_context ind md cd)))).
Proof.
  unfold template_fields_context, template_parameter_values.
  rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance
    (template_context_values_typed parameters) trans_local_length.
  rw (template_constructor_fields_restored ind inst md rawmd cd block consistent).
  rw -trans_subst_context.
  pose proof (sub := ctx_inst_context_subst parameters).
  rw (context_subst_subst_extended_subst _ _ _ sub).
  rw subst_context_map_subst_expand_lets.
  - pose proof (size := ctx_inst_length parameters).
    rw context_assumptions_rev in size. rw List.length_rev. exact (eq_sym size).
  - rw -subst_instance_expand_lets_ctx.
    apply template_context_names_trans.
    now rw inst_case_context_length cstr_branch_context_length.
Qed.

Corollary template_fields_context_branch ind md cd rawmd p br
  (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd)) :
  template_fields_context ind p.(puinst) rawmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans p.(pparams)) (map decl_name br.(bcontext)) =
  Some (trans_local (inst_case_branch_context p br)).
Proof.
  rw (template_fields_context_trans _ _ _ _ _ _ _ block consistent parameters).
  - rw length_map (All2_length shape) cstr_branch_context_length. reflexivity.
  - change (Some (trans_local (case_branch_context ind md p (forget_types br.(bcontext)) cd)) =
      Some (trans_local (inst_case_branch_context p br))).
    now rw (case_branch_context_eq shape).
Qed.

End Instantiation.

(** The runtime materializes field lets in its substitution; [iota_red]
    expands them in the body first. Both compute exactly the same raw term. *)
Theorem template_iota_substitution npars p br args
  (arity : #|args| = (npars + context_assumptions br.(bcontext))%nat) :
  {values : list term &
    (template_context_values (trans_local (inst_case_branch_context p br))
      (map trans (skipn npars args)) = Some (map trans values)) *
    (Ast.subst0 (map trans values) (trans br.(bbody)) = trans (iota_red npars p args br))}.
Proof.
  assert (count : context_assumptions (List.rev (inst_case_branch_context p br)) = #|skipn npars args|).
  { rw context_assumptions_rev /inst_case_branch_context inst_case_context_assumptions length_skipn. lia. }
  destruct (make_context_subst_context_assumptions (List.rev (inst_case_branch_context p br))
    (skipn npars args) [] count) as [values computed].
  exists values. split.
  - now rw template_context_values_trans computed.
  - rw -trans_subst. f_equal.
    pose proof (substitution := make_context_subst_spec _ _ _ computed).
    rw List.rev_involutive in substitution.
    exact (context_subst_subst_expand_lets _ _ _ _ _ substitution).
Qed.

Lemma template_make_projections_trans ci c p bctx ctx ctx_args :
  template_make_projections ci (template_erased_predicate p) (trans c)
    (map decl_name bctx) #|ctx| (trans_local ctx_args) =
  map trans (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
    c p.(pparams) p.(pindices) p.(puinst) p.(pcontext) bctx ctx ctx_args).
Proof.
  induction ctx_args as [|[na [body|] A sd] ctx_args ih]; [reflexivity| |].
  - cbn [template_make_projections make_projections trans_local trans_decl]. exact ih.
  - cbn [template_make_projections make_projections trans_local trans_decl map]. cbn.
    rw ih. cbn [map trans template_erased_predicate].
    rw trans_lift trans_subst trans_expand_lets trans_local_length length_map.
    unfold template_expand_lets. now rw trans_local_length.
Qed.

Lemma template_extended_names names Δ k
 (size : #|names| = #|Δ|) :
 to_extended_list_k (map2 set_binder_name names Δ) k = to_extended_list_k Δ k.
Proof.
 induction names as [|na names ih] in Δ, k, size |- *; destruct Δ as [|d Δ];
   cbn in size; try discriminate; [reflexivity|].
 cbn [map2]. rw !to_extended_list_k_cons.
 destruct d as [old [b|] A s]; cbn [set_binder_name]; rw (ih Δ (S k) ltac:(lia)); reflexivity.
Qed.

Lemma template_named_context_length names Δ (size : #|names| = #|Δ|) :
 #|map2 set_binder_name names Δ| = #|Δ|.
Proof.
 induction names as [|na names ih] in Δ, size |- *; destruct Δ as [|d Δ];
   cbn in size |- *; try discriminate; [reflexivity|].
 f_equal. apply ih. lia.
Qed.

Lemma trans_it_mkLambda_or_LetIn l T s t :
  trans (it_mkLambda_or_LetIn l T s t) = template_abstract (trans_local l) (trans t).
Proof.
  unfold it_mkLambda_or_LetIn. generalize (T, s) as Ts.
  induction l as [|d l ih] in t |- *; intro Ts; [reflexivity|].
  cbn [List.fold_left]. rw ih. unfold trans_local. cbn [map template_abstract].
  f_equal. unfold mkLambda_or_LetIn, trans_decl. cbn.
  destruct (decl_body d); reflexivity.
Qed.

(** An annotated spine that takes all its arguments erases to the plain
    application of the head to them. *)
Lemma trans_mkApps_app_spine f Δ s T args :
  #|args| = context_assumptions Δ ->
  trans (mkApps f (app_spine Δ s T args)) = Ast.mkApps (trans f) (map trans args).
Proof.
  intro hlen. rw trans_mkApps.
  replace (map (fun a => trans a.(aa_arg)) (app_spine Δ s T args))
    with (map trans (map aa_arg (app_spine Δ s T args))) by now rw map_map.
  unfold app_spine. rw map_app_spine_tel_args; [|reflexivity].
  now rw context_assumptions_rev.
Qed.

Lemma template_context_arguments_trans Δ k :
 template_context_arguments (trans_local Δ) k = map trans (to_extended_list_k Δ k).
Proof.
 induction Δ as [|[na [b|] A s] Δ ih] in k |- *;
   rw ?to_extended_list_k_cons;
   cbn [trans_local map trans_decl template_context_arguments];
   rw ?map_app ?ih; reflexivity.
Qed.

(** Constructor indices, as the runtime restores and instantiates them. *)
Section TypedMotives.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_case_parameters {Γ ci p ps md id indices}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p)) :
  ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))).
Proof.
  destruct side.
  assert (size : context_assumptions (List.rev (subst_instance p.(puinst) md.(ind_params))) = #|p.(pparams)|).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
    exact (eq_sym (proj1 wf_pred)). }
  unfold ind_telescope in ind_inst.
  rw subst_instance_app_ctx /app_context rev_app_distr in ind_inst.
  destruct (ctx_inst_app_inv ind_inst) as [parameters rest]. clear rest.
  rw size firstn_app firstn_all Nat.sub_diag /= app_nil_r in parameters.
  exact parameters.
Qed.
Theorem template_predicate_context_source {Γ ci p ps md id indices rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_predicate_context ci rawmd rawid (template_erased_predicate p) =
 Some (trans_local (case_predicate_context ci.(ci_ind) md id p)).
Proof.
 pose proof (parameters := template_case_parameters declared side).
 destruct side.
 unfold template_predicate_context.
 cbn [template_erased_predicate].
 rw (template_indices_context_trans _ _ _ _ _ _ _ block body parameters).
 unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
 rw inst_case_ind_predicate_context.
 assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
 { rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
   exact (eq_sym (proj1 wf_pred)). }
 rw (case_predicate_head_args count (subst_instance_id_mdecl Σ _ _ cons)).
 change (Ast.pcontext (template_erased_predicate p)) with (map decl_name p.(pcontext)).
 unfold forget_types.
 destruct p.(pcontext) as [|d ctx] eqn:cache.
 - pose proof (size := All2_length conv_pctx). rw ind_predicate_context_length in size. discriminate.
 - cbn [map map2].
   assert (size : #|map decl_name ctx| = #|inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))|).
   { rw length_map inst_case_context_length expand_lets_ctx_length.
     pose proof (sizes := All2_length conv_pctx). rw ind_predicate_context_length in sizes. cbn in sizes. lia. }
   rw (template_context_names_trans _ _ size).
   rw template_context_arguments_trans (template_extended_names _ _ _ size).
   rw to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k.
   assert (len : #|trans_local (map2 set_binder_name (map decl_name ctx)
       (inst_case_context p.(pparams) p.(puinst) (expand_lets_ctx md.(ind_params) id.(ind_indices))))| =
       #|expand_lets_ctx md.(ind_params) id.(ind_indices)|).
   { rw trans_local_length (template_named_context_length _ _ size) inst_case_context_length. reflexivity. }
   rw len. cbn [trans_local map trans_decl set_binder_name trans].
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst).
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)).
   assert (lifted : map (Ast.lift #|expand_lets_ctx md.(ind_params) id.(ind_indices)| 0)
     (map trans p.(pparams)) = map trans
       (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) p.(pparams))).
   { rw !map_map. apply map_ext. intro a. symmetry. apply trans_lift. }
   rw lifted -map_app. reflexivity.
Qed.

(** The motive applied to the indices and the scrutinee, unreduced, is the
    kernel's annotated case result itself. *)
Theorem template_case_motive_application {Γ ci p c indices ps md id rawmd rawid}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans indices) (trans c) =
  Some (trans (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c)).
Proof.
  unfold template_motive_application, template_motive.
  rw (template_predicate_context_source declared side block body) /=.
  unfold case_type, case_motive.
  rw trans_mkApps_app_spine.
  - pose proof (walk := case_predicate_ctx_inst (wfΣ := wfΣ) (typing_wf_local scrutinee)
      declared side scrutinee).
    pose proof (bound := ctx_inst_length walk). now rw context_assumptions_rev in bound.
  - now rw map_app trans_it_mkLambda_or_LetIn.
Qed.

Theorem template_case_motive_sound {Γ ci p c indices ps md id rawmd rawid}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (returned : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps))
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  {C : term &
    (template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans indices) (trans c) = Some (trans C)) *
    convSpec0 typing Σ Γ  (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c) C (tSort ps)}.
Proof.
  exists (case_type (case_predicate_context ci.(ci_ind) md id p) p indices c). split.
  - exact (template_case_motive_application declared scrutinee side block body).
  - apply conv_Refl. exact (case_type_sorting (wfΣ := wfΣ) declared returned side scrutinee).
Qed.
End TypedMotives.

Section CaseReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

(** The reader instantiates the motive at the indices the match stores, so a
    typed match is read in one step with no recursive premise. *)
Theorem template_case_immediate_complete {Γ ci p c brs T}
  (typed : typing Σ Γ (tCase ci p c brs) T) :
  template_immediate_complete Σ declarations Γ (tCase ci p c brs).
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
  destruct (template_case_motive_sound wfΣ declared returned scrutinee side block body)
    as [R [computed converted]].
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared returned side scrutinee).
  exists R. split.
  - eapply type_Conv.
    + exact (type_Case Σ Γ ci p c brs p.(pindices) ps md id declared returned scrutinee side branches sorted).
    + exact (conv_typing wfΣ _  _ _ _ converted).2.
    + exact converted.
  - rw /template_immediate_type /=.
    try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))).
    rw lookup. exact computed.
Qed.

End CaseReaders.

Lemma template_constraint_instance_eqb constraints retro quots inst inst' :
  (template_environment_universes constraints retro quots).(template_instance_compare) inst inst' =
  Some (normal_form_eqb constraints (normal_instance inst) (normal_instance inst')).
Proof.
  change (Some (forallb2 (normal_universe_eqb constraints) inst inst') =
    Some (normal_form_eqb constraints (normal_instance inst) (normal_instance inst'))).
  f_equal. induction inst as [|u us ih] in inst' |- *; destruct inst' as [|v vs]; cbn; try reflexivity.
  now rw ih.
Qed.

Lemma template_universes_instance_eqb {cf : checker_flags} (Σ : global_env_ext) inst inst' :
  (template_universes Σ).(template_instance_compare) inst inst' =
  Some (normal_form_eqb Σ (normal_instance inst) (normal_instance inst')).
Proof. apply template_constraint_instance_eqb. Qed.

(** The instance test at an inductive head, a constructor head or an iota
    redex is the masked test of the conversion rules (TO_REVIEW note 160). *)
Lemma template_universes_masked_eqb {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) ind md id inst inst' :
  declared_inductive Σ ind md id ->
  template_masked_compare (template_universes Σ) ind inst inst' =
  Some (PCUICDeepNormal.iota_instance_eqb Σ ind md id inst inst').
Proof.
  intro declared. unfold template_masked_compare.
  change (template_instance_mask (template_universes Σ) ind)
    with (PCUICToTemplateMovable.mask_lookup (pcuic_masks_of Σ.1.(declarations)) ind).
  rw (TemplateInstanceMasks.pcuic_masks_lookup Σ wfΣ ind md id declared).
  unfold PCUICDeepNormal.iota_instance_eqb.
  destruct (PCUICCumulativitySpec.ind_var ind md id) as [v|].
  - change (Some (forallb2 (normal_universe_eqb Σ) inst (template_blend_instance v inst inst')) =
      Some (normal_form_eqb Σ (masked_instance v inst) (masked_instance v inst'))).
    f_equal. apply TemplateInstanceMasks.template_blend_masked.
  - apply template_universes_instance_eqb.
Qed.

(** Well-typed iota redexes always pass the constraint-aware instance test. *)
Lemma template_iota_instance_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ) {Γ ci p brs k inst args T}
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
  template_masked_compare (template_universes Σ) ci.(ci_ind) inst p.(puinst) = Some true.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
  rw (template_universes_masked_eqb wfΣ _ _ _ inst p.(puinst) declared). f_equal.
  exact (PCUICCertifiedHeadComputation.certified_constructor_instance wfΣ hNorm hInj
    _ _ _ _ _ _ _ _ _ declared scrutinee).
Qed.

(** The declared type of a branch, as the runtime computes it: the
    motive at the constructor's own indices and at the constructor applied
    to the branch's fields. *)
Lemma template_constructor_indices_trans {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ}
  ind inst md raw cd params
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
  (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params)))) :
  let rawcd := trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
  let n := #|cd.(cstr_args)| in
  map (fun t => Ast.subst (map trans (ctx_inst_sub parameters)) n
    (Ast.subst (template_inductive_subst ind inst raw) (#|raw.(Ast.Env.ind_params)| + n)
      (subst_instance inst t))) rawcd.(Ast.Env.cstr_indices) =
  map trans (map (subst (List.rev params) n)
    (map (expand_lets_k (subst_instance inst md.(ind_params)) n)
      (map (subst_instance inst) cd.(cstr_indices)))).
Proof.
  intros rawcd n.
  rw (template_translated_parameters _ _ _ translated) trans_local_length.
  pose proof (sub := ctx_inst_context_subst parameters).
  pose proof (extended := context_subst_subst_extended_subst _ _ _ sub).
  assert (size : context_assumptions (subst_instance inst md.(ind_params)) = #|List.rev params|).
  { pose proof (ctx_inst_length parameters) as l.
    rw context_assumptions_rev in l. rw List.length_rev. exact (eq_sym l). }
  unfold rawcd, trans_constructor_body. cbn [Ast.Env.cstr_indices].
  rw !map_map. apply map_ext. intro t.
  assert (restored : forall k,
    Ast.subst (template_inductive_subst ind inst raw) k
      (subst_instance inst (abstract_inductive_block ind.(inductive_mind) #|md.(ind_bodies)| k
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans t))) =
    subst_instance inst (trans t)).
  { intro k. unfold template_inductive_subst.
    fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
    rw template_subst_block (template_translated_block_length _ _ _ translated).
    pose proof (identity := subst_instance_id_mdecl Σ inst md consistent).
    rw -{1}identity -template_name_block_instance.
    now rw (name_abstract_trans _ _ _ t). }
  rw restored.
  rw -trans_subst_instance -trans_subst.
  f_equal. rw extended.
  exact (map_subst_expand_lets_k _ _ _ _ size).
Qed.

Section BranchTypeTrans.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ : context}.

(** A branch's type as the source rule states it: the motive [ptm] applied to
    the constructor's indices and to the constructor. *)
Theorem template_branch_application_trans ci md cd rawmd rawid p br k ptm
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (motive : template_motive ci rawmd rawid (template_erased_predicate p) = Some (trans ptm)) :
  let n := #|cd.(cstr_args)| in
  let capp := tConstruct ci.(ci_ind) k p.(puinst)
    (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args)) in
  let indices := map (subst (List.rev p.(pparams)) n)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) n)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) in
  template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    k (map decl_name br.(bcontext)) =
  Some (trans_local (inst_case_branch_context p br),
    Ast.mkApps (Ast.lift n 0 (trans ptm)) (map trans (indices ++ [capp]))).
Proof.
  intros n capp indices.
  unfold template_branch_application.
  rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape).
  assert (count : #|trans_local (inst_case_branch_context p br)| = n).
  { rw trans_local_length inst_case_branch_context_length (All2_length shape) cstr_branch_context_length.
    reflexivity. }
  cbn zeta. rw count.
  assert (values : template_parameter_values rawmd p.(puinst) (map trans p.(pparams)) =
    Some (map trans (ctx_inst_sub parameters))).
  { unfold template_parameter_values.
    rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance.
    exact (template_context_values_typed parameters). }
  rw values. cbn.
  pose proof (restored := template_constructor_indices_trans (Σ := Σ) ci.(ci_ind) p.(puinst) md rawmd cd
    p.(pparams) block consistent parameters).
  cbn zeta in restored. rw restored.
  assert (arguments : template_context_arguments (trans_local (inst_case_branch_context p br)) 0 =
    map trans (to_extended_list cd.(cstr_args))).
  { rw template_context_arguments_trans. f_equal.
    unfold inst_case_branch_context, inst_case_context.
    rw to_extended_list_k_subst map_subst_instance_to_extended_list_k.
    rw (eq_context_upto_names_to_extended_list_k 0 shape).
    exact (observer_expand_lets_context_variables _ _). }
  rw arguments motive /=.
  assert (params_lifted : map (Ast.lift n 0) (map trans p.(pparams)) = map trans (map (lift0 n) p.(pparams))).
  { rw !map_map. apply map_ext. intro t. now rw trans_lift. }
  cbn [template_erased_predicate Ast.pparams].
  rw params_lifted. do 3 f_equal.
  rw map_app. f_equal. unfold capp. cbn [map trans]. now rw map_app.
Qed.
End BranchTypeTrans.
End TemplateConversionCase.

(** * [TemplateConversionComparison] *)
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
Module TemplateConversionComparison.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative specifications for recursive Template comparison steps. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAlphaAdmissible PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTranslation TemplateConversionContexts TemplateConversionCorrectness TemplateSyntaxEquality TemplateCheckCompleteness PCUICConversionCongruence PCUICSafeConversionComplete.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** One specification covers acceptance and rejection. No claim is made
    about a call returning [None]. *)
Definition template_verdict {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
  Γ A t u (answer : bool) : Prop :=
  answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥.

Lemma template_trans_eta na sa sb A B t :
  trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) =
  Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0].
Proof. cbn [trans]. now rw trans_lift. Qed.

Section Products.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Product components can have different assigned universe sorts. Thus a
    component comparison must not assume the right component already has
    the left component's type before accepting it. *)
(** Converting products relates their domains and their codomains only by
    chains: lifts can move both binder sorts. For instance
    [tProd na Type5 Type0 Type4 nat] and
    [tProd na Type5 Type1 Type4 (tUp Type0 Type1 nat)] are convertible at
    [Type5], while [nat] and [tUp Type0 Type1 nat] are not convertible. *)
Theorem template_products_conversion_parts {Γ na na' sa sa' sb sb' A A' B B' T U}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U) :
  ∥ convSpec0 typing Σ Γ  (tProd na sa sb A B) (tProd na' sa' sb' A' B') T ∥ ->
  eq_binder_annot na na' /\
    ∥ PCUICConversionChain.Chain Σ Γ A A' ∥ /\
    ∥ PCUICConversionChain.Chain Σ (Γ ,, vass na sa A) B B' ∥.
Proof.
  pose proof (inv_left := inversion_tProd left).
  pose proof (inv_right := inversion_tProd right).
  pose proof (principal_left := type_Prod Σ Γ na A B sa sb inv_left.1 inv_left.2).
  pose proof (principal_right := type_Prod Σ Γ na' A' B' sa' sb' inv_right.1 inv_right.2).
  intros [converted].
  pose proof (parts := type_ctor_inj_product_injective hInj Γ na na' sa sa' sb sb' A A' B B'
    _ _ _ principal_left principal_right (conversion_retype wfΣ converted principal_left)).
  split; [exact parts.1|]. split; apply sq; [exact parts.2.2.2.2.2.1|exact parts.2.2.2.2.2.2].
Qed.

Theorem template_products_conversion_of_parts {Γ na na' sa sa' sb sb' A A' B B' T U}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U) :
  eq_binder_annot na na' /\
    ∥ convSpec0 typing Σ Γ  A A' (tSort sa) ∥ /\
    ∥ convSpec0 typing Σ (Γ ,, vass na sa A)  B B' (tSort sb) ∥ ->
  ∥ convSpec0 typing Σ Γ  (tProd na sa sb A B) (tProd na' sa' sb' A' B') T ∥.
Proof.
  pose proof (inv_left := inversion_tProd left).
  pose proof (inv_right := inversion_tProd right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  intros [annots [[domains] [codomains]]].
  pose proof (sortsA := sort_of_type_unique wfΣ hNorm hInj
    (conv_typing wfΣ _  _ _ _ domains).2 domain_right).
  pose proof (right_codom := carry_binder (sq wfΣ) annots sortsA
    (sq inv_left.1) (sq inv_right.1) (sq domains) (sq inv_right.2)).
  destruct right_codom as [right_codom].
  pose proof (sortsB := sort_of_type_unique wfΣ hNorm hInj
    (conv_typing wfΣ _  _ _ _ codomains).2 right_codom).
  exact (prod_conversion (sq wfΣ) (sq left) annots sortsA
    (typing_wf_sort wfΣ domain_right) sortsB (typing_wf_sort wfΣ inv_right.2)
    (sq domains) (sq codomains)).
Qed.
End Products.

Definition template_recursive_source is_cofix ds k :=
  if is_cofix then tCoFix ds k else tFix ds k.

End TemplateConversionComparison.

Export TemplateConversionTranslation TemplateConversionContexts TemplateConversionInference TemplateConversionCorrectness TemplateConversionVariables TemplateConversionInferenceSoundness TemplateConversionEnvironment TemplateConversionBlock TemplateConversionHeadReduction TemplateConversionCase TemplateConversionComparison.
