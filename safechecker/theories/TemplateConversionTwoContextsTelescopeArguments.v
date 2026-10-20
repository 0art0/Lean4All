(* Distributed under the terms of the MIT license. *)
(** A declared telescope walk executes the same argument comparisons as
    its product type. Local definitions are substituted on each side. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICLiftSubst PCUICContextSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTranslation TemplateConversionTelescope TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsDeclaredArguments PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_whnf_let_inv Γ na b A t result
 (computed : graph body (split_local (request_whnf Γ (Ast.tLetIn na b A t))) result) :
 graph body (split_local (request_whnf Γ (Ast.subst0 [b] t))) result.
Proof.
 apply orec_graph_returns in computed.
 exact (template_split_call_inv declarations universes
   (split_local (request_whnf Γ (Ast.subst0 [b] t))) result computed).
Qed.

Lemma template_split_arguments_heads_transport Γ Δ A B A' B' xs ys result
 (left : forall result, graph body (split_local (request_whnf Γ A)) result ->
   graph body (split_local (request_whnf Γ A')) result)
 (right : forall result, graph body (split_local (request_whnf Δ B)) result ->
   graph body (split_local (request_whnf Δ B')) result)
 (computed : exec (TemplateSplit.arguments Γ Δ A B xs ys) result) :
 exec (TemplateSplit.arguments Γ Δ A' B' xs ys) result.
Proof.
 destruct xs as [|x xs], ys as [|y ys]; try exact computed.
 cbn [TemplateSplit.arguments] in computed |- *.
 destruct (template_split_bind_inv declarations universes _ _ _ computed)
   as [[failed same]|[U [headL rest]]].
 - subst result. unfold TemplateSplit.bind. eapply orec_returns_bind.
   + apply template_split_head, left.
     exact (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) None failed).
   + constructor.
 - eapply template_split_bind.
   + apply template_split_head, left.
     exact (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) _ headL).
   + destruct (template_split_bind_inv declarations universes _ _ _ rest)
       as [[failed same]|[V [headR tail]]].
     * subst result. unfold TemplateSplit.bind. eapply orec_returns_bind.
       -- apply template_split_head, right.
          exact (template_split_call_inv declarations universes (split_local (request_whnf Δ B)) None failed).
       -- constructor.
     * eapply template_split_bind; [|exact tail].
       apply template_split_head, right.
       exact (template_split_call_inv declarations universes (split_local (request_whnf Δ B)) _ headR).
Qed.

Lemma template_split_known_head_inv {X} Γ A H (next : Ast.term -> TemplateSplit.action X) result
 (known : graph body (split_local (request_whnf Γ A)) (Some H))
 (computed : exec (TemplateSplit.bind (TemplateSplit.head Γ A) next) result) :
 exec (next H) result.
Proof.
 destruct (template_split_bind_inv declarations universes _ _ _ computed)
   as [[failed _]|[B [head rest]]].
 - pose proof (graph_functional body _ _ _
     (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) None failed) known).
   discriminate.
 - pose proof (graph_functional body _ _ _
     (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) _ head) known) as same.
   injection same as ->. exact rest.
Qed.
End Graphs.

Definition template_split_telescope_shape (d e : context_decl) : Prop :=
 eq_binder_annot d.(decl_name) e.(decl_name) /\
 option_map (fun _ : term => tt) d.(decl_body) = option_map (fun _ : term => tt) e.(decl_body).

Section Telescopes.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (Γ Δ : context).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Theorem template_split_telescope_from_arguments tel :
 forall tel' values values' args args' n m
 (left : C.deep_args Σ Γ args (subst_telescope values 0 tel) n)
 (right : C.deep_args Σ Δ args' (subst_telescope values' 0 tel') m) s T r U answer,
 Forall2 template_split_telescope_shape tel tel' ->
 exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (subst0 values (it_mkProd_or_LetIn (List.rev tel) s T)))
   (trans (subst0 values' (it_mkProd_or_LetIn (List.rev tel') r U)))
   (map trans args) (map trans args')) (Some answer) ->
 exec (TemplateSplit.telescope (trans_local Γ) (trans_local Δ)
   (map trans values) (map trans values') (trans_local tel) (trans_local tel')
   (map trans args) (map trans args')) (Some answer).
Proof.
 induction tel as [|[na [value|] A sd] tel ih];
   intros tel' values values' args args' n m left right s T r U answer shapes computed;
   destruct tel' as [|[nb [value'|] B rd] tel']; depelim shapes.
 all: try (destruct H as [names impossible]; discriminate impossible).
 - depelim left. depelim right. exact computed.
 - destruct H as [names bodies].
   change (na.(binder_relevance) = nb.(binder_relevance)) in names.
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true) by (rw names; apply ReflectEq.eqb_refl).
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values 0 _ tel) left)
     as [sourceL sizeL].
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values' 0 _ tel') right)
     as [sourceR sizeR].
   cbn [map_decl] in sourceL, sourceR. depelim sourceL. depelim sourceR.
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values value] values 0 tel)) sourceL) as [tailL tailSizeL].
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values' value'] values' 0 tel')) sourceR) as [tailR tailSizeR].
   rw !template_telescope_product_cons in computed.
   cbn [mkProd_or_LetIn subst0 subst trans] in computed.
   pose proof (continued := template_split_arguments_heads_transport declarations universes _ _ _ _ _ _ _ _ _
     (template_split_whnf_let_inv declarations universes _ _ _ _ _)
     (template_split_whnf_let_inv declarations universes _ _ _ _ _) computed).
   rw -(trans_subst _ [subst0 values value] 0) -(trans_subst _ [subst0 values' value'] 0) in continued.
   rw /subst1 -(subst_app_simpl [subst0 values value] values 0)
     -(subst_app_simpl [subst0 values' value'] values' 0) in continued.
   eapply template_split_telescope_def; [exact namesb|reflexivity|reflexivity|].
   cbn [trans_decl TemplateBasicAst.decl_body].
   rw -(trans_subst value values 0) -(trans_subst value' values' 0).
   exact (ih tel' _ _ _ _ _ _ tailL tailR s T r U answer shapes continued).
 - destruct H as [names bodies].
   change (na.(binder_relevance) = nb.(binder_relevance)) in names.
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true) by (rw names; apply ReflectEq.eqb_refl).
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values 0 _ tel) left)
     as [sourceL sizeL].
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values' 0 _ tel') right)
     as [sourceR sizeR].
   cbn [map_decl] in sourceL, sourceR. depelim sourceL. depelim sourceR.
   rw !template_telescope_product_cons in computed.
   cbn [mkProd_or_LetIn subst0 subst trans map TemplateSplit.arguments] in computed.
   pose proof (rest := template_split_known_head_inv declarations universes _ _ _ _ _
     (template_split_whnf_product declarations universes _ _ _ _) computed).
   pose proof (worker := template_split_known_head_inv declarations universes _ _ _ _ _
     (template_split_whnf_product declarations universes _ _ _ _) rest).
   rw namesb in worker. unfold TemplateSplit.and_then in worker.
   destruct (template_split_bind_inv declarations universes _ _ _ worker)
     as [[failed impossible]|[checked [comparison tail]]]; [discriminate impossible|].
   pose proof (compared := template_split_call_inv declarations universes
     (split_compare _ _ _ _ _ _ _ _) _ comparison).
   change (graph body (split_compare (trans_local Γ) (trans (subst0 values A))
     (template_relevance_sort na.(binder_relevance)) (trans_local Δ) (trans (subst0 values' B))
     (template_relevance_sort nb.(binder_relevance)) (trans a) (trans a0)) (Some checked)) in compared.
   rw !trans_subst in compared.
   eapply template_split_telescope_assum; [exact namesb|reflexivity|reflexivity|exact compared|].
   destruct checked; [|exact tail].
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [a] values 0 tel)) sourceL3) as [tailL tailSizeL].
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [a0] values' 0 tel')) sourceR3) as [tailR tailSizeR].
   rw -(trans_subst _ [a] 0) -(trans_subst _ [a0] 0) in tail.
   rw /subst1 -(subst_app_simpl [a] values 0) -(subst_app_simpl [a0] values' 0) in tail.
   exact (ih tel' _ _ _ _ _ _ tailL tailR s T r U answer shapes tail).
Qed.
End Telescopes.
