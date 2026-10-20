(* Distributed under the terms of the MIT license. *)
(** Bare inductive and constructor heads expose their declaration's products.
    Their arguments are certified by [deep_args], without a typing derivation
    for the unsaturated PCUIC head. Local definitions are reduced on each side
    independently before selecting the next argument certificate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICAnnotatedBeta PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionRank TemplateConversionPartial TemplateConversionPartialOrder
 PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsTelescopes
 TemplateConversionTwoContextsReader TemplateConversionTwoContextsNeutral
 TemplateConversionEnvironment TemplateConversionBlock TemplateConversionGlobalSoundness PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_telescope_relevances_subst values k tel :
 template_split_telescope_relevances tel ->
 template_split_telescope_relevances (subst_telescope values k tel).
Proof.
 induction tel as [|[na [b|] A s] tel ih] in k |- *; intro flags.
 - constructor.
 - rw subst_telescope_cons. constructor.
   + discriminate.
   + apply ih. exact (Forall_inv_tail flags).
 - rw subst_telescope_cons. constructor.
   + exact (Forall_inv flags).
   + apply ih. exact (Forall_inv_tail flags).
Qed.

Lemma template_split_subst_products value tel s T :
 subst0 [value] (it_mkProd_or_LetIn (List.rev tel) s T) =
 it_mkProd_or_LetIn (List.rev (subst_telescope [value] 0 tel)) s
   (subst [value] #|tel| T).
Proof.
 rw subst_it_mkProd_or_LetIn rev_subst_telescope List.length_rev Nat.add_0_r.
 reflexivity.
Qed.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_whnf_let Γ na value A t result :
 graph body (split_local (request_whnf Γ (Ast.subst0 [value] t))) result ->
 graph body (split_local (request_whnf Γ (Ast.tLetIn na value A t))) result.
Proof.
 intro child.
 apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tLetIn na value A t)))).
 change (orec_returns body
   (o_rec (split_local (request_whnf Γ (Ast.subst0 [value] t))) o_ret) result).
 apply template_split_call. exact child.
Qed.

Lemma template_split_arguments_zeta_left Γ Δ na value A t B xs ys answer :
 orec_returns body
   (TemplateSplit.arguments Γ Δ (Ast.subst0 [value] t) B xs ys) (Some answer) ->
 orec_returns body
   (TemplateSplit.arguments Γ Δ (Ast.tLetIn na value A t) B xs ys) (Some answer).
Proof.
 destruct xs as [|x xs], ys as [|y ys]; try exact (fun ready => ready).
 cbn [TemplateSplit.arguments]. intro ready.
 destruct (template_split_bind_inv declarations universes _ _ _ ready)
   as [[failed impossible]|[exposed [head rest]]]; [discriminate impossible|].
 eapply template_split_bind; [|exact rest].
 apply template_split_head, template_split_whnf_let.
 exact (template_split_call_inv declarations universes
   (split_local (request_whnf Γ (Ast.subst0 [value] t))) (Some exposed) head).
Qed.

Record template_split_declared_argument_view Γ a args tel n
 (source : C.deep_args Σ Γ (a :: args) tel n) s T := {
 declared_argument_name : aname;
 declared_argument_sort : sort;
 declared_argument_domain : term;
 declared_argument_tail : context;
 declared_argument_result : term;
 declared_argument_form : normal_form;
 declared_argument_domain_form : normal_form;
 declared_argument_tail_form : normal_form;
 declared_argument_head : graph body
   (split_local (request_whnf (trans_local Γ)
     (trans (it_mkProd_or_LetIn (List.rev tel) s T))))
   (Some (Ast.tProd declared_argument_name (trans declared_argument_domain)
     (trans (it_mkProd_or_LetIn (List.rev declared_argument_tail) s declared_argument_result))));
 declared_argument_relevance :
   Sort.is_sprop (template_relevance_sort declared_argument_name.(binder_relevance)) =
   Sort.is_sprop declared_argument_sort;
 declared_argument_tail_relevances : template_split_telescope_relevances declared_argument_tail;
 declared_argument_certificate : C.deep_normal Σ Γ a declared_argument_form
   declared_argument_domain declared_argument_domain_form declared_argument_sort;
 declared_argument_rest : C.deep_args Σ Γ args
   (subst_telescope [a] 0 declared_argument_tail) declared_argument_tail_form;
 declared_argument_smaller :
   csize declared_argument_certificate + csize declared_argument_rest < csize source
}.

Lemma template_split_declared_argument_view_bounded budget :
 forall Γ a args tel n (source : C.deep_args Σ Γ (a :: args) tel n) s T,
 csize source <= budget -> template_split_telescope_relevances tel ->
 template_split_declared_argument_view Γ a args tel n source s T.
Proof.
 induction budget as [|budget ih]; intros Γ a args tel n source s T bounded flags.
 - depelim source; cbn [certified_derivation_size C.certified_derivation_rec] in bounded; lia.
 - depelim source.
   + refine {| declared_argument_name := na; declared_argument_sort := s;
       declared_argument_domain := A; declared_argument_tail := Δ;
       declared_argument_result := T; declared_argument_certificate := source2;
       declared_argument_rest := source3 |}.
     * cbn [List.rev]. rw it_mkProd_or_LetIn_app.
       apply template_split_whnf_product.
     * exact (Forall_inv flags eq_refl).
     * exact (Forall_inv_tail flags).
     * change (csize source2 + csize source3 <
         S (csize source1 + csize source2 + csize source3)). lia.
   + assert (tail_bound : csize source <= budget).
     { change (S (csize source) <= S budget) in bounded. lia. }
     destruct (ih Γ a args _ _ source s0 (subst [b] #|Δ| T) tail_bound
       (template_split_telescope_relevances_subst [b] 0 Δ (Forall_inv_tail flags)))
       as [nb r D tail R nx nD ns exposed relevance remaining argument rest smaller].
     refine {| declared_argument_name := nb; declared_argument_sort := r;
       declared_argument_domain := D; declared_argument_tail := tail;
       declared_argument_result := R; declared_argument_certificate := argument;
       declared_argument_rest := rest |}.
     * cbn [List.rev]. rw it_mkProd_or_LetIn_app.
       apply template_split_whnf_let.
       rw -(trans_subst _ [b] 0) template_split_subst_products.
       exact exposed.
     * exact relevance.
     * exact remaining.
     * change (csize argument + csize rest < S (csize source)). lia.
Qed.

Lemma template_split_declared_argument_view_of Γ a args tel n
 (source : C.deep_args Σ Γ (a :: args) tel n) s T :
 template_split_telescope_relevances tel ->
 template_split_declared_argument_view Γ a args tel n source s T.
Proof.
 apply (template_split_declared_argument_view_bounded (csize source)); reflexivity.
Qed.
End Views.

Section Arguments.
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

Theorem template_split_declared_arguments_progress args :
 forall args' tel tel' n m
 (left : C.deep_args Σ Γ args tel n) (right : C.deep_args Σ Δ args' tel' m) s T r U,
 template_split_telescope_relevances tel -> template_split_telescope_relevances tel' ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (it_mkProd_or_LetIn (List.rev tel) s T))
   (trans (it_mkProd_or_LetIn (List.rev tel') r U))
   (map trans args) (map trans args')) (Some answer).
Proof.
 induction args as [|a args ih]; intros args' tel tel' n m left right s T r U relL relR bounded;
   destruct args' as [|b args'].
 - exists true. constructor.
 - exists false. constructor.
 - exists false. constructor.
 - destruct (template_split_declared_argument_view_of declarations universes
     Γ a args tel n left s T relL)
     as [na sa A tailL TL nx nA ns exposedL relevanceL remainingL argumentL restL smallerL].
   destruct (template_split_declared_argument_view_of declarations universes
     Δ b args' tel' m right r U relR)
     as [nb sb B tailR UR ny nB ms exposedR relevanceR remainingR argumentR restR smallerR].
   destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names.
   2: {
     exists false. cbn [map TemplateSplit.arguments].
     eapply template_split_bind; [apply template_split_head; exact exposedL|].
     eapply template_split_bind; [apply template_split_head; exact exposedR|].
     cbn [binder_relevance]. rw names. constructor. }
   assert (argument_lower : csize argumentL + csize argumentR < comparison_forest_size evidence.1) by lia.
   destruct (earlier_values _ _ _ _ _ _ _ _ _ _ argumentL argumentR argument_lower)
     as [answer compared].
   assert (argument : graph body (split_compare
     (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance))
     (trans_local Δ) (trans B) (template_relevance_sort nb.(binder_relevance))
     (trans a) (trans b)) (Some answer)).
   { eapply template_split_compare_relevance;
       [symmetry; exact relevanceL|symmetry; exact relevanceR|exact compared]. }
   destruct answer.
   + assert (rest_bound : csize restL + csize restR <= comparison_forest_size evidence.1) by lia.
     destruct (ih args' _ _ _ _ restL restR s (subst [a] #|tailL| TL)
       r (subst [b] #|tailR| UR)
       (template_split_telescope_relevances_subst [a] 0 tailL remainingL)
       (template_split_telescope_relevances_subst [b] 0 tailR remainingR) rest_bound)
       as [last continued].
     exists last. cbn [map].
     eapply template_split_arguments_cons;
       [exact exposedL|exact exposedR|exact names|exact argument|].
     rw -(trans_subst _ [a] 0) -(trans_subst _ [b] 0) !template_split_subst_products.
     exact continued.
   + exists false. cbn [map].
     eapply template_split_arguments_cons;
       [exact exposedL|exact exposedR|exact names|exact argument|constructor].
Qed.
End Arguments.

Section DeclaredReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_infer_bare_inductive Γ ind inst md id
 (declared : declared_inductive Σ ind md id) :
 graph body (split_local (request_infer (trans_local Γ) (Ast.tInd ind inst)))
   (Some (trans (it_mkProd_or_LetIn (ind_telescope md id inst)
     (Sort.super (subst_instance inst id.(ind_sort))) (tSort (subst_instance inst id.(ind_sort)))))).
Proof.
 rw -(template_inductive_arity wfΣ declared).
 eapply template_split_immediate_inference with (fuel := 1); [exact I|].
 exact (template_infer_bare_inductive wfΣ translated universes 0 Γ ind inst md id declared).
Qed.

Lemma template_split_infer_bare_constructor Γ ind k inst md id cd
 (declared : declared_constructor Σ (ind, k) md id cd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
 graph body (split_local (request_infer (trans_local Γ) (Ast.tConstruct ind k inst)))
   (Some (trans (it_mkProd_or_LetIn (cstr_telescope ind md cd inst)
     (subst_instance inst id.(ind_sort))
     (subst_instance inst (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))))).
Proof.
 rw -(template_constructor_arity wfΣ declared).
 eapply template_split_immediate_inference with (fuel := 1); [exact I|].
 exact (template_infer_constructor_type wfΣ translated universes 0 Γ ind k inst md id cd declared consistent).
Qed.
End DeclaredReaders.

Section Applications.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_application_heads_progress Γ Δ f g xs ys
 (heads : exists answer, graph body (split_neutral Γ Δ f g) (Some answer))
 (continued : graph body (split_neutral Γ Δ f g) (Some true) ->
   exists A B answer,
     graph body (split_local (request_infer Γ f)) (Some A) /\
     graph body (split_local (request_infer Δ g)) (Some B) /\
     orec_returns body (TemplateSplit.arguments Γ Δ A B xs ys) (Some answer)) :
 exists answer, graph body (split_neutral Γ Δ (Ast.tApp f xs) (Ast.tApp g ys)) (Some answer).
Proof.
 destruct (template_partial_shortcut (Ast.tApp f xs) (Ast.tApp g ys)) eqn:shortcut.
 - exists true. apply template_split_neutral_shortcut. exact shortcut.
 - destruct heads as [[] ready].
   + destruct (continued ready) as [A [B [answer [left [right arguments]]]]].
     exists answer. eapply template_split_application; eassumption.
   + exists false.
     apply (orec_returns_graph body (split_neutral Γ Δ (Ast.tApp f xs) (Ast.tApp g ys))).
     change (orec_returns body
       (TemplateSplit.neutral_step declarations universes Γ Δ (Ast.tApp f xs) (Ast.tApp g ys)) (Some false)).
     unfold TemplateSplit.neutral_step. rw shortcut.
     apply template_split_and_false. apply template_split_neutral. exact ready.
Qed.

Definition template_split_declared_head (t : Ast.term) : Prop :=
 match t with Ast.tInd _ _ | Ast.tConstruct _ _ _ => True | _ => False end.

Lemma template_split_declared_node_progress Γ Δ f g xs ys
 (left_head : template_split_declared_head f) (right_head : template_split_declared_head g)
 (heads : exists answer, graph body (split_neutral Γ Δ f g) (Some answer))
 (continued : graph body (split_neutral Γ Δ f g) (Some true) ->
   exists A B answer,
     graph body (split_local (request_infer Γ f)) (Some A) /\
     graph body (split_local (request_infer Δ g)) (Some B) /\
     orec_returns body (TemplateSplit.arguments Γ Δ A B xs ys) (Some answer)) :
 exists answer, graph body (split_neutral Γ Δ (Ast.mkApps f xs) (Ast.mkApps g ys)) (Some answer).
Proof.
 destruct xs as [|x xs], ys as [|y ys].
 - exact heads.
 - destruct f, g; try contradiction; exists false;
     apply orec_returns_graph; constructor.
 - destruct f, g; try contradiction; exists false;
     apply orec_returns_graph; constructor.
 - assert (left : Ast.mkApps f (x :: xs) = Ast.tApp f (x :: xs)).
   { destruct f; try contradiction; reflexivity. }
   assert (right : Ast.mkApps g (y :: ys) = Ast.tApp g (y :: ys)).
   { destruct g; try contradiction; reflexivity. }
   rw left right. apply template_split_application_heads_progress; assumption.
Qed.
End Applications.

Section GlobalHeads.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.

Lemma template_split_inductive_heads Γ Δ ind inst ind' inst' :
 exists answer, graph body
   (split_neutral Γ Δ (Ast.tInd ind inst) (Ast.tInd ind' inst')) (Some answer).
Proof.
 destruct (template_partial_shortcut (Ast.tInd ind inst) (Ast.tInd ind' inst')) eqn:shortcut.
 - exists true. apply template_split_neutral_shortcut. exact shortcut.
 - destruct (eqb ind ind') eqn:same.
   all: eexists; apply orec_returns_graph.
   all: match goal with |- orec_returns _ _ ?result => change (orec_returns body
       (TemplateSplit.neutral_step declarations universes Γ Δ
         (Ast.tInd ind inst) (Ast.tInd ind' inst')) result) end.
   all: unfold TemplateSplit.neutral_step; rw shortcut same; constructor.
Qed.

Lemma template_split_constructor_heads Γ Δ ind k inst ind' k' inst' :
 exists answer, graph body
   (split_neutral Γ Δ (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst')) (Some answer).
Proof.
 destruct (template_partial_shortcut (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst')) eqn:shortcut.
 - exists true. apply template_split_neutral_shortcut. exact shortcut.
 - destruct (eqb ind ind' && Nat.eqb k k') eqn:same.
   all: eexists; apply orec_returns_graph.
   all: match goal with |- orec_returns _ _ ?result => change (orec_returns body
       (TemplateSplit.neutral_step declarations universes Γ Δ
         (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst')) result) end.
   all: unfold TemplateSplit.neutral_step; rw shortcut same; constructor.
Qed.
End GlobalHeads.

Section GlobalArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (Γ Δ : context) (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).

Variable earlier_values : forall a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r),
 csize left + csize right < comparison_forest_size evidence.1 ->
 exists answer, graph body
   (split_compare (trans_local Γ) (trans A) s (trans_local Δ) (trans B) r
     (trans a) (trans b)) (Some answer).

Theorem template_split_certified_inductive_progress ind inst args md id n
 (declared : declared_inductive Σ ind md id)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (localL : wf_local Σ Γ)
 (left : C.deep_args Σ Γ args (List.rev (ind_telescope md id inst)) n)
 ind' inst' args' md' id' m
 (declared' : declared_inductive Σ ind' md' id')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (localR : wf_local Σ Δ)
 (right : C.deep_args Σ Δ args' (List.rev (ind_telescope md' id' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer).
Proof.
 apply template_split_declared_node_progress; [exact I|exact I|apply template_split_inductive_heads|].
 intro accepted.
 pose proof (inferredL := template_split_infer_bare_inductive wfΣ translated universes Γ ind inst md id declared).
 pose proof (inferredR := template_split_infer_bare_inductive wfΣ translated universes Δ ind' inst' md' id' declared').
 assert (relL : template_split_telescope_relevances (List.rev (ind_telescope md id inst))).
 { apply (template_split_telescope_relevances_typed (Σ := Σ) _ Γ). rw List.rev_involutive.
   exact (conv_boundary_ind_telescope (wfΣ := wfΣ) localL declared consistent).1. }
 assert (relR : template_split_telescope_relevances (List.rev (ind_telescope md' id' inst'))).
 { apply (template_split_telescope_relevances_typed (Σ := Σ) _ Δ). rw List.rev_involutive.
   exact (conv_boundary_ind_telescope (wfΣ := wfΣ) localR declared' consistent').1. }
 destruct (template_split_declared_arguments_progress declarations universes Γ Δ evidence earlier_values
   args args' _ _ _ _ left right
   (Sort.super (subst_instance inst id.(ind_sort))) (tSort (subst_instance inst id.(ind_sort)))
   (Sort.super (subst_instance inst' id'.(ind_sort))) (tSort (subst_instance inst' id'.(ind_sort)))
   relL relR bounded) as [answer compared].
 rw !List.rev_involutive in compared.
 eexists _, _, answer. exact (conj inferredL (conj inferredR compared)).
Qed.

Theorem template_split_certified_constructor_progress ind k inst args md id cd n
 (declared : declared_constructor Σ (ind,k) md id cd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (localL : wf_local Σ Γ)
 (left : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd inst)) n)
 ind' k' inst' args' md' id' cd' m
 (declared' : declared_constructor Σ (ind',k') md' id' cd')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (localR : wf_local Σ Δ)
 (right : C.deep_args Σ Δ args' (List.rev (cstr_telescope ind' md' cd' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args'))) (Some answer).
Proof.
 apply template_split_declared_node_progress; [exact I|exact I|apply template_split_constructor_heads|].
 intro accepted.
 pose proof (inferredL := template_split_infer_bare_constructor wfΣ translated universes Γ ind k inst md id cd declared consistent).
 pose proof (inferredR := template_split_infer_bare_constructor wfΣ translated universes Δ ind' k' inst' md' id' cd' declared' consistent').
 assert (relL : template_split_telescope_relevances (List.rev (cstr_telescope ind md cd inst))).
 { apply (template_split_telescope_relevances_typed (Σ := Σ) _ Γ). rw List.rev_involutive.
   exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) localL declared consistent). }
 assert (relR : template_split_telescope_relevances (List.rev (cstr_telescope ind' md' cd' inst'))).
 { apply (template_split_telescope_relevances_typed (Σ := Σ) _ Δ). rw List.rev_involutive.
   exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) localR declared' consistent'). }
 destruct (template_split_declared_arguments_progress declarations universes Γ Δ evidence earlier_values
   args args' _ _ _ _ left right
   (subst_instance inst id.(ind_sort)) (subst_instance inst (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))
   (subst_instance inst' id'.(ind_sort)) (subst_instance inst' (cstr_concl ind'.(inductive_mind) md' ind'.(inductive_ind) cd'))
   relL relR bounded) as [answer compared].
 rw !List.rev_involutive in compared.
 eexists _, _, answer. exact (conj inferredL (conj inferredR compared)).
Qed.
End GlobalArguments.
