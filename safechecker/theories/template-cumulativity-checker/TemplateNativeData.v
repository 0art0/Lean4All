(* Distributed under the terms of the MIT license. *)
(** Constructor observations of the original evaluator. The native data tree
    contains no substituted operation semantics and no cached conversion answer. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICGuardSpecification PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionEnvironmentModel TemplateConversionSimulations
 TemplateNativeConstructorSoundness.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion
 UntypedConversionSoundness UntypedSource UntypedConversionStepSoundness
 UntypedCaseCompleteness UntypedRelevance.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
Import ListNotations.
Set Default Goal Selector "!".

Inductive native_data : Type :=
| native_atom (raw : Ast.term)
| native_constructor (ind : inductive) (index : nat) (u : Instance.t)
    (arguments : list native_data).

Fixpoint native_data_equal (left right : native_data) : bool :=
 match left,right with
 | native_atom l,native_atom r => template_partial_shortcut l r
 | native_constructor i k u xs,native_constructor j l v ys =>
   eqb i j && Nat.eqb k l && eqb u v &&
   (fix compare_args xs ys :=
    match xs,ys with
    | [],[] => true
    | x::xs,y::ys => native_data_equal x y && compare_args xs ys
    | _,_ => false
    end) xs ys
 | _,_ => false
 end.
Fixpoint native_arguments_equal (xs ys : list native_data) : bool :=
 match xs,ys with
 | [],[] => true
 | x::xs,y::ys => native_data_equal x y && native_arguments_equal xs ys
 | _,_ => false
 end.

(** A finite representation pattern. It limits the data that can be recognized,
    rather than accepting or rejecting a conversion on exhaustion. *)
Inductive native_shape : Type :=
| native_keep
| native_fields (zero_fields one_fields : native_shapes)
with native_shapes : Type :=
| native_no_fields
| native_more_fields (first : native_shape) (rest : native_shapes).
Scheme native_shape_mut := Induction for native_shape Sort Prop
with native_shapes_mut := Induction for native_shapes Sort Prop.
Combined Scheme native_shape_mutind from native_shape_mut, native_shapes_mut.

Section Reader.
Context (declarations : Ast.Env.global_declarations)
 (normalize : list (TemplateBasicAst.context_decl Ast.term) -> Ast.term -> partial (option Ast.term)).
Fixpoint native_read (shape : native_shape) context raw : partial (option native_data) :=
 match shape with
 | native_keep => p_ret (Some (native_atom raw))
 | native_fields zero one =>
   match Untyped.template_relevance declarations context raw with
   | Some Relevant => p_bind (normalize context raw) (fun observed =>
     match observed with
     | None => p_ret None
     | Some head => match AstUtils.decompose_app head with
       | (Ast.tConstruct i 0 u,args) =>
         p_bind (native_read_arguments zero context args) (fun data =>
           p_ret (option_map (native_constructor i 0 u) data))
       | (Ast.tConstruct i 1 u,args) =>
         p_bind (native_read_arguments one context args) (fun data =>
           p_ret (option_map (native_constructor i 1 u) data))
       | _ => p_ret None
       end
     end)
   | _ => p_ret None
   end
 end
with native_read_arguments shapes context raws : partial (option (list native_data)) :=
 match shapes,raws with
 | native_no_fields,[] => p_ret (Some [])
 | native_more_fields child shapes,raw::raws =>
   p_bind (native_read child context raw) (fun first =>
    match first with
    | None => p_ret None
    | Some first => p_bind (native_read_arguments shapes context raws) (fun tail =>
       p_ret (option_map (cons first) tail))
    end)
 | _,_ => p_ret None
 end.
End Reader.

Lemma native_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
 p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
 intros [d result]. pose proof d as d'. destruct d' as [first second].
 exists (value a first). split.
 - split; [exact first|]. intros witness. f_equal. apply proof_irrelevance.
 - split; [exact second|]. intros witness.
   rewrite <- (result (proof_pair first witness)). reflexivity.
Qed.
Lemma native_return_inv {A} (x y : A) : p_ret x ↦ y -> x = y.
Proof. intros [d result]. exact (result d). Qed.

Section Observations.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison)
 (body : forall q : template_split_request,
   orec template_split_request template_split_response (template_split_response q)).
Inductive native_observed (context : list (TemplateBasicAst.context_decl Ast.term))
 : Ast.term -> native_data -> Prop :=
| native_observed_atom raw : native_observed context raw (native_atom raw)
| native_observed_head raw head i k u args data :
 Untyped.template_relevance declarations context raw = Some Relevant ->
 graph body (split_local (request_whnf context raw)) (Some head) ->
 AstUtils.decompose_app head = (Ast.tConstruct i k u,args) ->
 native_arguments_observed context args data ->
 native_observed context raw (native_constructor i k u data)
with native_arguments_observed (context : list (TemplateBasicAst.context_decl Ast.term))
 : list Ast.term -> list native_data -> Prop :=
| native_observed_nil : native_arguments_observed context [] []
| native_observed_cons raw data raws datas :
 native_observed context raw data ->
 native_arguments_observed context raws datas ->
 native_arguments_observed context (raw::raws) (data::datas).
Scheme native_observed_mut := Induction for native_observed Sort Prop
 with native_arguments_observed_mut := Induction for native_arguments_observed Sort Prop.
Combined Scheme native_observations_mutind from native_observed_mut, native_arguments_observed_mut.
End Observations.
Arguments native_observed {declarations} body context raw data.
Arguments native_arguments_observed {declarations} body context raws datas.

Section ReaderRefinement.
Context {declarations : Ast.Env.global_declarations}
 (body : forall q : template_split_request,
   orec template_split_request template_split_response (template_split_response q))
 (normalize : list (TemplateBasicAst.context_decl Ast.term) -> Ast.term -> partial (option Ast.term))
 (normalize_graph : forall context raw head, normalize context raw ↦ Some head ->
   graph body (split_local (request_whnf context raw)) (Some head)).
Lemma native_read_observes :
 (forall shape context raw data,
  native_read declarations normalize shape context raw ↦ Some data ->
  native_observed (declarations:=declarations) body context raw data) /\
 (forall shapes context raws data,
  native_read_arguments declarations normalize shapes context raws ↦ Some data ->
  native_arguments_observed (declarations:=declarations) body context raws data).
Proof.
 apply native_shape_mutind.
 - intros context raw data observed. apply native_return_inv in observed.
   injection observed as <-. constructor.
 - intros zero IH0 one IH1 context raw data observed.
   cbn [native_read] in observed.
   destruct (Untyped.template_relevance declarations context raw) as [r|] eqn:relevant;
     [destruct r|]; try (apply native_return_inv in observed; discriminate).
   apply native_bind_inv in observed as [[head|] [normalized rest]];
     [|apply native_return_inv in rest; discriminate].
   destruct (AstUtils.decompose_app head) as [h args] eqn:shape.
   destruct h; try (apply native_return_inv in rest; discriminate).
   repeat match type of rest with
   | context [match ?k with O => _ | S _ => _ end] =>
     destruct k; try (apply native_return_inv in rest; discriminate)
   end.
   all: apply native_bind_inv in rest as [[values|] [children returned]];
     apply native_return_inv in returned; cbn in returned; try discriminate;
     injection returned as <-.
   all: eapply native_observed_head; [exact relevant|eapply normalize_graph; exact normalized|exact shape|].
   + eapply IH0; exact children.
   + eapply IH1; exact children.
 - intros context raws data observed. destruct raws;
    cbn [native_read_arguments] in observed;
    apply native_return_inv in observed; try discriminate.
   injection observed as <-. constructor.
 - intros child IH rest IHrest context raws data observed.
   destruct raws as [|raw raws]; cbn [native_read_arguments] in observed;
     [apply native_return_inv in observed; discriminate|].
   apply native_bind_inv in observed as [[first|] [first_read continued]];
     [|apply native_return_inv in continued; discriminate].
   apply native_bind_inv in continued as [[tail|] [tail_read returned]];
     apply native_return_inv in returned; cbn in returned; try discriminate.
   injection returned as <-. constructor.
   + eapply IH; exact first_read.
   + eapply IHrest; exact tail_read.
Qed.
End ReaderRefinement.

Definition native_list_demand raw :=
 match fst (AstUtils.decompose_app raw) with
 | Ast.tConst (MPfile [tag;_],_) _ => eqb tag "LeanDirectStringByteLists"
 | Ast.tFix [d] 0 => eqb d.(TemplateBasicAst.dname).(binder_name) (nNamed "primitiveStringBytes")
 | _ => false
 end.
Definition native_runtime_normalize declarations universes
 `{backend : template_split_driver declarations universes} (prefer_reference : bool) context raw : partial (option Ast.term) :=
 if prefer_reference && native_list_demand raw then
  computational_pfix (@template_split_body declarations universes backend) (split_local (request_whnf context raw))
 else template_split_execute (split_local (request_whnf context raw)).

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 {backend : template_split_backend declarations (template_universes Σ)}
 (source : untyped_source_contract Σ declarations backend).
Local Abbreviation body := (@template_split_body declarations (template_universes Σ) backend).

Context (prefer_reference : bool).
Definition native_normalize := @native_runtime_normalize declarations (template_universes Σ) backend prefer_reference.

Lemma native_normalize_graph context raw head :
 native_normalize context raw ↦ Some head ->
 graph body (split_local (request_whnf context raw)) (Some head).
Proof.
 unfold native_normalize, native_runtime_normalize. destruct (prefer_reference && native_list_demand raw).
 - intro computed. exact (proj2 (computational_pfix_graph_iff _ _ _) computed).
 - intros [ready observed].
   pose proof (template_split_execute_graph _ ready) as g.
   rewrite (observed ready) in g. exact g.
Qed.

Lemma native_read_typed_total :
 (forall shape Γ t A, Σ ⨾ Γ ⊢ t : A ->
   exists result, native_read declarations native_normalize shape (trans_local Γ) (trans t) ↦ result) /\
 (forall shapes Γ terms, All (fun t => ∑ A, Σ ⨾ Γ ⊢ t : A) terms ->
   exists result, native_read_arguments declarations native_normalize shapes (trans_local Γ) (map trans terms) ↦ result).
Proof.
 apply native_shape_mutind.
 - intros Γ t A typed. exists (Some (native_atom (trans t))). apply hasdef_ret.
 - intros zero IH0 one IH1 Γ t A typed.
   cbn [native_read].
   destruct (Untyped.template_relevance declarations (trans_local Γ) (trans t)) as [rel|] eqn:relevant;
     [destruct rel|]; try solve [exists None; apply hasdef_ret].
   destruct (annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s sorted].
   assert (not_sprop : Sort.is_sprop s = false).
   { rewrite (relevance_typed_view wfΣ hInj hNorm (source_environment _ _ _ source)
       Γ t A typed s sorted), relevance_of_sort_eq in relevant.
     destruct (Sort.is_sprop s); [discriminate|reflexivity]. }
   destruct (source_value_head_total _ _ _ source Γ t A s typed sorted not_sprop)
     as [H [[converted stop] executed]].
   assert (normalized : native_normalize (trans_local Γ) (trans t) ↦ Some (trans H)).
   { unfold native_normalize, native_runtime_normalize. destruct (prefer_reference && native_list_demand (trans t)).
     - exact (proj1 (@computational_pfix_graph_iff template_split_request template_split_response body
       (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans H))) executed).
     - apply template_split_graph_execute. exact executed. }
   assert (typedH := (conv_typing wfΣ _ _ _ _ converted).2).
   assert (after : exists result,
     (match Some (trans H) with
      | None => p_ret None
      | Some head => match AstUtils.decompose_app head with
        | (Ast.tConstruct i 0 u,args) => p_bind
          (native_read_arguments declarations native_normalize zero (trans_local Γ) args)
          (fun data => p_ret (option_map (native_constructor i 0 u) data))
        | (Ast.tConstruct i 1 u,args) => p_bind
          (native_read_arguments declarations native_normalize one (trans_local Γ) args)
          (fun data => p_ret (option_map (native_constructor i 1 u) data))
        | _ => p_ret None end
      end) ↦ result).
   { destruct (AstUtils.decompose_app (trans H)) as [head args] eqn:shape.
     cbn beta iota. destruct head;
       try solve [exists None; apply hasdef_ret].
     repeat match goal with
     | |- context [match ?k with O => _ | S _ => _ end] =>
       destruct k; try solve [exists None; apply hasdef_ret]
     end.
     all: destruct (template_trans_constructor_inv wfΣ hInj hNorm typedH shape)
       as [fields [form erased]];
       rewrite form in typedH;
       destruct (inversion_tConstruct typedH) as [md [id [cd [localwf [declared [consistent fields_typed]]]]]];
       pose proof (typedFields := ctx_inst_typed _ _ _ fields_typed);
       rewrite <- erased.
     - destruct (IH0 Γ fields typedFields) as [values read].
       exists (option_map (native_constructor ind 0 u) values).
       eapply hasdef_bind; [exact read|apply hasdef_ret].
     - destruct (IH1 Γ fields typedFields) as [values read].
       exists (option_map (native_constructor ind 1 u) values).
       eapply hasdef_bind; [exact read|apply hasdef_ret]. }
   destruct after as [answer after]. exists answer.
   eapply hasdef_bind; [exact normalized|exact after].
 - intros Γ terms typed. destruct terms; cbn [native_read_arguments].
   + exists (Some []). apply hasdef_ret.
   + exists None. apply hasdef_ret.
 - intros child IH rest IHrest Γ terms typed.
   destruct terms as [|t terms]; cbn [native_read_arguments];
     [exists None; apply hasdef_ret|].
   depelim typed. destruct s as [A head_typed].
   destruct (IH Γ t A head_typed) as [[first|] read].
   + destruct (IHrest Γ terms ltac:(assumption)) as [tail read_tail].
     exists (option_map (cons first) tail).
     eapply hasdef_bind; [exact read|].
     eapply hasdef_bind; [exact read_tail|apply hasdef_ret].
   + exists None. eapply hasdef_bind; [exact read|apply hasdef_ret].
Qed.

Lemma native_original_head_sound context raw head :
 graph body (split_local (request_whnf context raw)) (Some head) ->
 whnf_sound (Σ:=Σ) context raw (Some head).
Proof.
 intros executed Γ t A s ec et typed sorted relevant w ew.
 injection ew as ew. subst w. rewrite ec,et in executed.
 destruct (source_value_head_total _ _ _ source Γ t A s typed sorted relevant)
   as [H [[converted normal] total]].
 pose proof (same := graph_functional body _ _ _ executed total).
 injection same as same. subst head.
 exact (sq (H; (eq_refl,converted))).
Qed.

Lemma native_observations_sound context :
 (forall raw data, native_observed (declarations:=declarations) body context raw data ->
   forall other right, native_observed (declarations:=declarations) body context right other ->
   native_data_equal data other = true ->
   comparison_sound (Σ:=Σ) context raw right (Some true)) /\
 (forall raws data, native_arguments_observed (declarations:=declarations) body context raws data ->
   forall others rights, native_arguments_observed (declarations:=declarations) body context rights others ->
   native_arguments_equal data others = true ->
   Forall2 (fun l r => comparison_sound (Σ:=Σ) context l r (Some true)) raws rights).
Proof.
 apply native_observations_mutind.
 - intros raw other right observed same. depelim observed;
     cbn [native_data_equal] in same; try discriminate.
   exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same).
 - intros raw head i k u args data relevant executed shape observed IH
     other right other_observed same.
   depelim other_observed; cbn [native_data_equal] in same; try discriminate.
   change (eqb i i0 && Nat.eqb k k0 && eqb u u0 &&
     native_arguments_equal data data0 = true) in same.
   repeat rewrite andb_true_iff in same.
   destruct same as [[[indices constructors] instances] children].
   apply ReflectEq.eqb_eq in indices. apply Nat.eqb_eq in constructors.
   apply ReflectEq.eqb_eq in instances. subst i0 k0 u0.
   eapply (native_observed_heads_congruence wfΣ hInj hNorm
     (source_environment _ _ _ source)); [exact relevant|eassumption| | |].
   + exact (native_original_head_sound _ _ _ executed).
   + eapply native_original_head_sound; eassumption.
   + eapply (native_observed_constructor_congruence wfΣ hInj hHeads hNorm hComparison).
     * exact shape.
     * eassumption.
     * eapply IH; eassumption.
 - intros others rights observed same. depelim observed; cbn in same;
     try discriminate. constructor.
 - intros raw data raws datas observed IH observed_tail IHtail
     others rights observed_right same.
   depelim observed_right; cbn [native_arguments_equal] in same; try discriminate.
   apply andb_true_iff in same as [head tail]. constructor.
   + eapply IH; eassumption.
   + eapply IHtail; eassumption.
Qed.
End Soundness.
