(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNativeData TemplateNativeBytes
 TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts.
From Partial Require Import Util Partial PFix.
Import ListNotations.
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

(** A bounded representation pattern, not a reduction/search budget. Larger
    byte lists and non-byte scalar data simply use the retained comparator. *)
Fixpoint native_byte_number_shape depth : native_shape :=
 match depth with
 | 0 => native_keep
 | S n => native_fields native_no_fields
     (native_more_fields (native_byte_number_shape n) native_no_fields)
 end.
Fixpoint native_byte_list_shape length : native_shape :=
 let nil_fields := native_more_fields native_keep native_no_fields in
 match length with
 | 0 => native_fields nil_fields native_no_fields
 | S n => native_fields nil_fields
     (native_more_fields native_keep
       (native_more_fields (native_byte_number_shape 256)
         (native_more_fields (native_byte_list_shape n) native_no_fields)))
 end.
Definition native_byte_list_hint raw : option nat :=
 match raw with
 | Ast.tConst (MPfile [tag;source],_) _ =>
   if eqb tag "LeanDirectStringByteLists" then
     let count := List.length (String.print source) in
     if Nat.leb count 2048 then Some count else None
   else None
 | _ => None
 end.
Definition native_byte_pair_hint left right :=
 match native_byte_list_hint left with
 | Some n => Some n
 | None => native_byte_list_hint right
 end.
(** A cheap syntactic scheduling observation of the retained expected blocks.
    Unknown bodies, references, large data and non-ASCII bytes decline. This
    predicate supplies no equality evidence; actual heads are still observed. *)
Fixpoint native_ascii_data declarations depth raw : bool :=
 match depth with
 | 0 => false
 | S n =>
   match raw with
   | Ast.tConst (MPfile [tag;payload],name) u =>
     if eqb tag "LeanDirectStringByteLists" then
       match template_lookup declarations (MPfile [tag;payload],name) with
       | Some (Ast.Env.ConstantDecl cb) =>
         match cb.(Ast.Env.cst_body) with
         | Some body => native_ascii_data declarations n body
         | None => false
         end
       | _ => false
       end
     else false
   | _ =>
     match decompose_app raw with
     | (Ast.tConstruct _ 0 _, [_]) => true
     | (Ast.tConstruct _ 1 _, [_; Ast.tNat _ value; tail]) =>
       NatLit.leb value (NatLit.of_N 127%N) && native_ascii_data declarations n tail
     | _ => false
     end
   end
 end.
Definition native_reference_hint declarations raw :=
 match native_byte_list_hint raw with
 | Some n => native_ascii_data declarations (S (n+n)) raw
 | None => false
 end.
Definition native_reference_pair declarations left right :=
 native_reference_hint declarations left || native_reference_hint declarations right.
Definition native_byte_probe declarations universes
 `{backend : template_split_driver declarations universes} context left right : partial (option bool) :=
 match native_byte_pair_hint left right with
 | None => p_ret None
 | Some count =>
   if native_reference_pair declarations left right then
   let normalize := @native_runtime_normalize declarations universes backend false in
   let shape := native_byte_list_shape count in
   p_bind (native_read declarations normalize shape context left) (fun l =>
   match l with
   | None => p_ret None
   | Some l => p_bind (native_read declarations normalize shape context right) (fun r =>
     match r with
     | None => p_ret None
     | Some r => p_ret (if native_bytes_equal l r then Some true else None)
     end)
   end)
   else p_ret None
 end.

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
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation original := (@template_split_body declarations universes backend).

Lemma native_byte_probe_sound context left right :
 native_byte_probe declarations universes context left right ↦ Some true ->
 comparison_sound (Σ:=Σ) context left right (Some true).
Proof.
 unfold native_byte_probe.
 destruct (native_byte_pair_hint left right) as [count|];
   [|intro bad; apply native_return_inv in bad; discriminate].
 destruct (native_reference_pair declarations left right);
   [|intro bad; apply native_return_inv in bad; discriminate].
 intro observed.
 apply native_bind_inv in observed as [[l|] [readL rest]];
   [|apply native_return_inv in rest; discriminate].
 apply native_bind_inv in rest as [[r|] [readR returned]];
   [|apply native_return_inv in returned; discriminate].
 destruct (native_bytes_equal l r) eqn:same;
   apply native_return_inv in returned; try discriminate.
 apply native_bytes_equal_sound in same.
 assert (observations := proj1 (native_read_observes (declarations:=declarations) original (@native_normalize Σ declarations backend false) (native_normalize_graph (Σ:=Σ) false))).
 assert (left_seen : native_observed (declarations:=declarations) original context left l).
 { eapply observations. exact readL. }
 assert (right_seen : native_observed (declarations:=declarations) original context right r).
 { eapply observations. exact readR. }
 eapply (proj1 (native_observations_sound wfΣ hInj hHeads hNorm hComparison source context));
   eassumption.
Qed.

Lemma native_byte_probe_ready Γ t u A B :
 typing Σ Γ t A -> typing Σ Γ u B ->
 exists answer, native_byte_probe declarations universes (trans_local Γ) (trans t) (trans u) ↦ answer.
Proof.
 intros typedL typedR. unfold native_byte_probe.
 destruct (native_byte_pair_hint (trans t) (trans u)) as [count|];
   [|exists None; apply hasdef_ret].
 destruct (native_reference_pair declarations (trans t) (trans u));
   [|exists None; apply hasdef_ret].
 pose proof (reads := proj1 (native_read_typed_total wfΣ hInj hNorm source false)).
 destruct (reads (native_byte_list_shape count) Γ t A typedL) as [[l|] readL].
 - destruct (reads (native_byte_list_shape count) Γ u B typedR) as [[r|] readR].
   + exists (if native_bytes_equal l r then Some true else None).
     eapply hasdef_bind; [exact readL|].
     eapply hasdef_bind; [exact readR|apply hasdef_ret].
   + exists None. eapply hasdef_bind; [exact readL|].
     eapply hasdef_bind; [exact readR|apply hasdef_ret].
 - exists None. eapply hasdef_bind; [exact readL|apply hasdef_ret].
Qed.
End Soundness.
