(* Distributed under the terms of the MIT license. *)
(** Transport the argument induction hypotheses along an erased telescope.
    The target telescope supplies the actual dependent domains and let values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateAnnotationSearch TemplateEnvironmentConversionTransport PCUICCaseCacheRepair.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma trans_local_subst_telescope σ k Δ :
  trans_local (subst_telescope σ k Δ) =
  mapi (fun i d => TemplateBasicAst.map_decl (Ast.subst (map trans σ) (i + k)) d)
    (trans_local Δ).
Proof.
  unfold trans_local, subst_telescope. rw map_mapi mapi_map.
  apply mapi_ext. intros i d. apply trans_decl_subst.
Qed.

Lemma equal_erasure_subst_telescope σ τ k Δ Δ'
    (values : map trans σ = map trans τ) (contexts : trans_local Δ = trans_local Δ') :
  trans_local (subst_telescope σ k Δ) = trans_local (subst_telescope τ k Δ').
Proof. now rw !trans_local_subst_telescope values contexts. Qed.

Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (Γ : context).

Definition erased_argument_typing (_ : context) arg A : Prop :=
  ∥ ∑ B, (typing Σ Γ (repair_case_caches Σ.1 arg) B * (trans B = trans A))%type ∥.

Theorem erased_telescope_arguments {Γsource args Δ}
    (arguments : ctx_inst erased_argument_typing Γsource args Δ) :
  forall Δ', wf_local Σ (Γ ,,, List.rev Δ') -> trans_local Δ = trans_local Δ' ->
  ∥ ctx_inst (typing Σ) Γ (map (repair_case_caches Σ.1) args) Δ' ∥.
Proof.
  induction arguments as [|na s T arg args Δ head rest IH|na s b T args Δ rest IH];
    intros Δ' wfΔ erased.
  - destruct Δ'; [apply sq; constructor|discriminate erased].
  - destruct Δ' as [|[na' [b'|] T' s'] Δ']; try discriminate erased.
    + pose proof (f_equal (fun ds => hd (trans_decl (vass na s T)) ds) erased) as head_erased.
      pose proof (f_equal (@List.tl _) erased) as tail_erased.
      change (trans_decl (vass na s T) = trans_decl (vass na' s' T')) in head_erased.
      change (trans_local Δ = trans_local Δ') in tail_erased.
      pose proof (f_equal TemplateBasicAst.decl_type head_erased) as domain_erased.
      change (trans T = trans T') in domain_erased.
      destruct head as [[B [typed rawtype]]].
      destruct (typing_retarget_equal_erasure_type wfΣ hInj hNorm hComparison translated
        typed (unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2)
        (eq_trans rawtype domain_erased)) as [typed_head].
      destruct (IH (subst_telescope [repair_case_caches Σ.1 arg] 0 Δ')
        (telescope_argument_context wfΣ wfΔ typed_head)
        (equal_erasure_subst_telescope [arg] [repair_case_caches Σ.1 arg] 0 Δ Δ'
          ltac:(cbn; now rw repair_case_caches_readback) tail_erased)) as [typed_tail].
      apply sq. now constructor.
  - destruct Δ' as [|[na' [b'|] T' s'] Δ']; try discriminate erased.
    + pose proof (f_equal (fun ds => hd (trans_decl (vdef na s b T)) ds) erased) as head_erased.
      pose proof (f_equal (@List.tl _) erased) as tail_erased.
      change (trans_decl (vdef na s b T) = trans_decl (vdef na' s' b' T')) in head_erased.
      change (trans_local Δ = trans_local Δ') in tail_erased.
      pose proof (f_equal TemplateBasicAst.decl_body head_erased) as value_erased.
      change (Some (trans b) = Some (trans b')) in value_erased.
      injection value_erased as value_erased.
      destruct (IH (subst_telescope [b'] 0 Δ')
        (telescope_definition_context wfΣ wfΔ)
        (equal_erasure_subst_telescope [b] [b'] 0 Δ Δ'
          ltac:(cbn; now rw value_erased) tail_erased)) as [typed_tail].
      apply sq. now constructor.
Qed.
End Arguments.
