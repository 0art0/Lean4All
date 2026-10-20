(* Distributed under the terms of the MIT license. *)
(** Recursive blocks compare declarations before bodies. Both passes select
    the original certificates; bodies keep their full recursive context even
    as the list of definitions being compared gets shorter. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionPositive TemplateConversionRank
 TemplateConversionPartial TemplateConversionPartialOrder PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsNeutral PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module B := TemplateBasicAst.

Section RecursiveHeads.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_list_accepts_inv {X} (check : X -> X -> TemplateSplit.action bool) xs ys
 (accepted : orec_returns body (TemplateSplit.compare_list check xs ys) (Some true)) :
 Forall2 (fun x y => orec_returns body (check x y) (Some true)) xs ys.
Proof.
 induction xs as [|x xs ih] in ys, accepted |- *; destruct ys as [|y ys].
 - constructor.
 - apply (orec_returns_ret_inv body) in accepted. discriminate.
 - apply (orec_returns_ret_inv body) in accepted. discriminate.
 - cbn [TemplateSplit.compare_list] in accepted.
   unfold TemplateSplit.and_then in accepted.
   destruct (template_split_bind_inv _ _ _ _ _ accepted) as [[failed impossible]|[answer [first rest]]].
   + discriminate.
   + destruct answer.
     * constructor; [exact first|now apply ih].
     * apply (orec_returns_ret_inv body) in rest. discriminate.
Qed.

Lemma template_split_recursive_heads_progress (is_cofix : bool) Γ Δ ds es k l
 (block : exists answer, orec_returns body
   (TemplateSplit.recursive_block Γ Δ ds es) (Some answer)) :
 template_split_neutral_progress declarations universes Γ Δ
   (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
   (if is_cofix then Ast.tCoFix es l else Ast.tFix es l).
Proof.
 destruct is_cofix; cbn.
 all: match goal with
 | |- template_split_neutral_progress _ _ _ _ ?t ?u =>
   destruct (template_partial_shortcut t u) eqn:shortcut;
   [exists true; now apply template_split_neutral_shortcut|]
 end.
 all: destruct (Nat.eqb k l) eqn:indices;
   [destruct block as [answer execution]; exists answer|exists false].
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)).
 all: match type of shortcut with
 | template_partial_shortcut ?t ?u = _ =>
   match goal with
   | |- orec_returns _ _ ?result =>
     change (orec_returns body (TemplateSplit.neutral_step declarations universes Γ Δ t u) result)
   end
 end.
 all: unfold TemplateSplit.neutral_step; rw shortcut indices.
 all: first [exact execution|constructor].
Qed.
End RecursiveHeads.

Section Blocks.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

(** Acceptance of the first pass retains the actual successful type calls.
    Their soundness can establish compatibility of the two full recursive
    contexts before the body-progress premise is used. *)
Lemma template_split_recursive_types_trace Γ Δ ds es
 (accepted : exec (TemplateSplit.compare_list
   (fun d e => if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)
     then TemplateSplit.types (trans_local Γ) (trans_local Δ) d.(B.dtype) e.(B.dtype)
     else TemplateSplit.pure (Some false))
   (map template_erased_definition ds) (map template_erased_definition es)) (Some true)) :
 Forall2 (fun d e => d.(rarg) = e.(rarg) /\
   d.(dname).(binder_relevance) = e.(dname).(binder_relevance) /\
   graph body
     (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
       (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
       (trans d.(dtype)) (trans e.(dtype))) (Some true)) ds es.
Proof.
 pose proof (pairs := template_split_list_accepts_inv declarations universes _ _ _ accepted).
 apply Forall2_map_inv in pairs.
 eapply Forall2_impl; [exact pairs|].
 intros d e execution.
 cbn [template_erased_definition B.rarg B.dname B.dtype] in execution.
 destruct (Nat.eqb d.(rarg) e.(rarg) &&
   eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)) eqn:metadata.
 - apply andb_true_iff in metadata. destruct metadata as [indices names].
   apply Nat.eqb_eq in indices. apply ReflectEq.eqb_eq in names.
   split; [exact indices|]. split; [exact names|].
   apply (template_split_call_inv declarations universes
     (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
       (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
       (trans d.(dtype)) (trans e.(dtype))) (Some true)).
   exact execution.
 - apply (orec_returns_ret_inv body) in execution. discriminate.
Qed.

(** This list walk permits rejection at any entry and at a length mismatch.
    The recursive contexts [Ξ] and [Ω] belong to the entire blocks. *)
Lemma template_split_mfix_list_progress Γ Ξ Δ Ω
 (evidence : template_partial_evidence (Σ := Σ))
 (check : B.def Ast.term -> B.def Ast.term -> TemplateSplit.action bool)
 (entry : forall d e nT nTl nx nU nUl ny
   (typeL : C.deep_type Σ Γ d.(dtype) nT d.(dsort))
   (valueL : C.deep_normal Σ (Γ ,,, Ξ) d.(dbody) nx (lift0 #|Ξ| d.(dtype)) nTl d.(dsort))
   (typeR : C.deep_type Σ Δ e.(dtype) nU e.(dsort))
   (valueR : C.deep_normal Σ (Δ ,,, Ω) e.(dbody) ny (lift0 #|Ω| e.(dtype)) nUl e.(dsort)),
   on_def_type (lift_typing1 (typing Σ)) Γ d ->
   on_def_type (lift_typing1 (typing Σ)) Δ e ->
   csize typeL + csize valueL + csize typeR + csize valueR <
     comparison_forest_size evidence.1 ->
   exists answer, exec (check (template_erased_definition d) (template_erased_definition e)) (Some answer)) :
 forall ds n (left : C.deep_mfix Σ Γ Ξ ds n) es m (right : C.deep_mfix Σ Δ Ω es m),
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_type (lift_typing1 (typing Σ)) Δ) es ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.compare_list check
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer).
Proof.
 intro ds. induction ds as [|d ds ih]; intros n left es m right typedL typedR bounded;
   destruct es as [|e es].
 - exists true. constructor.
 - exists false. constructor.
 - exists false. constructor.
 - depelim left. depelim right. depelim typedL. depelim typedR.
   assert (entry_lower : csize left1 + csize left2 + csize right1 + csize right2 <
     comparison_forest_size evidence.1).
   { change (S (csize left1 + csize left2 + csize left3) +
       S (csize right1 + csize right2 + csize right3) <=
       comparison_forest_size evidence.1) in bounded. lia. }
   destruct (entry _ _ _ _ _ _ _ _ left1 left2 right1 right2 o o0 entry_lower)
     as [answer first].
   cbn [map TemplateSplit.compare_list]. destruct answer.
   + assert (tail_bound : csize left3 + csize right3 <= comparison_forest_size evidence.1).
     { change (S (csize left1 + csize left2 + csize left3) +
         S (csize right1 + csize right2 + csize right3) <=
         comparison_forest_size evidence.1) in bounded. lia. }
     destruct (ih _ left3 _ _ right3 typedL typedR tail_bound) as [last rest].
     exists last. apply template_split_and_true; assumption.
   + exists false. apply template_split_and_false. exact first.
Qed.

Theorem template_split_certified_recursive_block_progress Γ Δ ds es n m
 (left : C.deep_mfix Σ Γ (fix_context ds) ds n)
 (right : C.deep_mfix Σ Δ (fix_context es) es m)
 (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
 (typedR : All (on_def_type (lift_typing1 (typing Σ)) Δ) es)
 (evidence : template_partial_evidence (Σ := Σ))
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier_types : forall T U s r nT nU
   (typeL : C.deep_type Σ Γ T nT s) (typeR : C.deep_type Σ Δ U nU r),
   csize typeL + csize typeR < comparison_forest_size evidence.1 ->
   exists answer, graph body
     (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
       (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans T) (trans U)) (Some answer))
 (earlier_values :
   exec (TemplateSplit.compare_list
     (fun d e => if Nat.eqb d.(B.rarg) e.(B.rarg) &&
         eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)
       then TemplateSplit.types (trans_local Γ) (trans_local Δ) d.(B.dtype) e.(B.dtype)
       else TemplateSplit.pure (Some false))
     (map template_erased_definition ds) (map template_erased_definition es)) (Some true) ->
   forall t u T U s r nT nU nt nu
   (valueL : C.deep_normal Σ (Γ ,,, fix_context ds) t nt T nT s)
   (valueR : C.deep_normal Σ (Δ ,,, fix_context es) u nu U nU r),
   csize valueL + csize valueR < comparison_forest_size evidence.1 ->
   exists answer, graph body
     (split_compare (trans_local (Γ ,,, fix_context ds)) (trans T) s
       (trans_local (Δ ,,, fix_context es)) (trans U) r (trans t) (trans u)) (Some answer)) :
 exists answer, exec (TemplateSplit.recursive_block (trans_local Γ) (trans_local Δ)
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer).
Proof.
 assert (contextL : trans_local (Γ ,,, fix_context ds) =
   template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
 { unfold trans_local at 1. rw map_app. now rw -trans_fix_context. }
 assert (contextR : trans_local (Δ ,,, fix_context es) =
   template_fix_context (map template_erased_definition es) ++ trans_local Δ).
 { unfold trans_local at 1. rw map_app. now rw -trans_fix_context. }
 unfold TemplateSplit.recursive_block.
 destruct (template_split_mfix_list_progress Γ (fix_context ds) Δ (fix_context es) evidence
   (fun d e => if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)
     then TemplateSplit.types (trans_local Γ) (trans_local Δ) d.(B.dtype) e.(B.dtype)
     else TemplateSplit.pure (Some false)) ltac:(
       intros d e nT nTl nx nU nUl ny typeL valueL typeR valueR declL declR smaller;
       cbn [template_erased_definition B.rarg B.dname B.dtype B.dbody];
       destruct (Nat.eqb d.(rarg) e.(rarg) &&
         eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance));
       [destruct (earlier_types _ _ _ _ _ _ typeL typeR ltac:(lia)) as [answer compared];
        exists answer; apply template_split_compare; exact compared
       |exists false; constructor])
   ds n left es m right typedL typedR bounded) as [types_answer types].
 destruct types_answer.
 2: { exists false. apply template_split_and_false. exact types. }
 destruct (template_split_mfix_list_progress Γ (fix_context ds) Δ (fix_context es) evidence
   (fun d e => TemplateSplit.compare
     (template_fix_context (map template_erased_definition ds) ++ trans_local Γ)
       (Ast.lift #|map template_erased_definition ds| 0 d.(B.dtype))
       (template_relevance_sort d.(B.dname).(binder_relevance))
     (template_fix_context (map template_erased_definition es) ++ trans_local Δ)
       (Ast.lift #|map template_erased_definition es| 0 e.(B.dtype))
       (template_relevance_sort e.(B.dname).(binder_relevance)) d.(B.dbody) e.(B.dbody))
   ltac:(
     intros d e nT nTl nx nU nUl ny typeL valueL typeR valueR declL declR smaller;
     destruct (earlier_values types _ _ _ _ _ _ _ _ _ _ valueL valueR ltac:(lia)) as [answer compared];
     exists answer; apply template_split_compare;
     cbn [template_erased_definition B.rarg B.dname B.dtype B.dbody];
     rw !length_map -!fix_context_length -contextL -contextR -!trans_lift;
     eapply template_split_compare_relevance;
     [symmetry; exact (template_binder_relevance_sort declL)
     |symmetry; exact (template_binder_relevance_sort declR)
     |exact compared])
   ds n left es m right typedL typedR bounded) as [answer bodies].
 exists answer. apply template_split_and_true; assumption.
Qed.
End Blocks.
