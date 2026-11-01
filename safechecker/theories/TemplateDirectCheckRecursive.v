(* Distributed under the terms of the MIT license. *)
(** * Structural checking of recursive blocks

    Every declared type is sorted before the recursive context is used.
    Every body is checked before the Template guard oracle is called. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateBidirectional TemplateRecursiveTyping TemplateDirectCheck.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_recursive_input :=
  (TemplateBasicAst.def Ast.term *
    ((unit -> partial (option Ast.term)) * (Ast.Env.context -> partial (option Ast.term)))).
Definition direct_recursive_definitions (inputs : list direct_recursive_input) := map fst inputs.

Fixpoint direct_recursive_types declarations universes
    `{backend : template_split_backend declarations universes} Γ (inputs : list direct_recursive_input) :
    partial (option unit) :=
  match inputs with
  | [] => p_ret (Some tt)
  | (d, (inferred, _)) :: rest =>
      direct_bind (direct_sort declarations universes Γ (inferred tt)) (fun s =>
        if eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance)
        then direct_recursive_types declarations universes Γ rest else p_ret None)
  end.

Fixpoint direct_recursive_bodies declarations universes
    `{backend : template_split_backend declarations universes} Γ Ξ (inputs : list direct_recursive_input) :
    partial (option unit) :=
  match inputs with
  | [] => p_ret (Some tt)
  | (d, (_, inferred)) :: rest =>
      direct_bind (direct_check declarations universes (Ξ ++ Γ) (inferred (Ξ ++ Γ))
        (Ast.lift0 #|Ξ| d.(TemplateBasicAst.dtype))) (fun _ =>
          direct_recursive_bodies declarations universes Γ Ξ rest)
  end.

(** The oracle includes the kernel's syntactic recursive-block restrictions,
    as well as its termination/productivity guard. Its certificate below is
    about typed bodies only. No annotated data is passed to the oracle. *)
Definition direct_recursive declarations universes
    `{backend : template_split_backend declarations universes}
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    Γ is_cofix (inputs : list direct_recursive_input) n : partial (option Ast.term) :=
  let ds := direct_recursive_definitions inputs in
  direct_bind (direct_recursive_types declarations universes Γ inputs) (fun _ =>
    direct_bind (direct_recursive_bodies declarations universes Γ (template_fix_context ds) inputs)
      (fun _ => if guard is_cofix Γ ds then
        p_ret (option_map TemplateBasicAst.dtype (nth_error ds n)) else p_ret None)).

Definition direct_recursive_signature (raw : TemplateBasicAst.def Ast.term) (d : def sort term) :=
  (raw.(TemplateBasicAst.dname) = d.(dname)) *
  ((raw.(TemplateBasicAst.dtype) = trans d.(dtype)) * (raw.(TemplateBasicAst.rarg) = d.(rarg))).

Lemma direct_recursive_context ds raws (same : All2 direct_recursive_signature raws ds) :
  template_fix_context raws = trans_local (fix_context ds).
Proof.
  rw trans_fix_context. unfold template_fix_context. f_equal.
  rw mapi_map. apply All2_eq. apply All2_mapi.
  eapply All2_impl; [exact same|]. intros raw d [names [types args]] k.
  cbn [template_erased_definition]. now rw names types.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Definition direct_recursive_guard_spec
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) : Prop :=
  forall is_cofix Γ ds,
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
    guard is_cofix (trans_local Γ) (map template_erased_definition ds) = true ->
    if is_cofix then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
    else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds /\
      (* the obligations [type_Fix] asks of a recursor-shaped block *)
      ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ ds) ∥.

Lemma direct_recursive_types_correct Γ inputs
    (correct : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs) :
  exists result, direct_recursive_types declarations universes (trans_local Γ) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ ds, All2 direct_recursive_signature (direct_recursive_definitions inputs) ds *
        All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥
    end.
Proof.
  induction correct as [|[raw [inferred body]] rest head tail ih].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []; split; constructor.
  - cbn [direct_recursive_types].
    destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ head)
      as [[s|] [computed sound]].
    + destruct (eqb (relevance_of_sort s) raw.(TemplateBasicAst.dname).(binder_relevance)) eqn:rel.
      * destruct ih as [result [executed spec]]. exists result. split.
        -- eapply direct_bind_some; [exact computed|]. now rw rel.
        -- destruct result; [|exact I]. destruct sound as [[A [typed erased]]].
           destruct spec as [[ds [same types]]]. apply eqb_eq in rel.
           apply sq. exists ({| dname := raw.(TemplateBasicAst.dname); dtype := A;
             dsort := s; dbody := tRel 0; rarg := raw.(TemplateBasicAst.rarg) |} :: ds).
           split; constructor; try assumption.
           ++ split; [reflexivity|]. split; [symmetry; exact erased|reflexivity].
           ++ exact (recovered_assumption typed rel).
      * exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
        rw rel. apply hasdef_ret.
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_recursive_bodies_correct Γ Ξ inputs ds
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (correct : All (fun i => direct_inference_correct (Σ := Σ) (Γ ,,, Ξ)
      i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  exists result, direct_recursive_bodies declarations universes (trans_local Γ) (trans_local Ξ) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ out,
        (map template_erased_definition out = direct_recursive_definitions inputs) *
        (All2 recursive_signature ds out *
          (All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
           All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out)) ∥
    end.
Proof.
  induction inputs as [|[raw [inferred body]] rest ih] in ds, same, types, correct |- *.
  - depelim same. exists (Some tt). split; [apply hasdef_ret|].
    apply sq. exists []. split; [reflexivity|]. split; [constructor|]. split; constructor.
  - depelim same. depelim types. depelim correct.
    destruct d as [names [erased argument]].
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ o).
    destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ _ _ sorted d0)
      as [result [computed sound]].
    cbn [direct_recursive_bodies].
    assert (ctx : trans_local (Γ ,,, Ξ) = trans_local Ξ ++ trans_local Γ).
    { apply map_app. }
    rw ctx trans_lift in computed. rw trans_local_length erased.
    destruct result as [accepted|].
    + destruct (ih _ same types correct) as [result [executed spec]].
      exists result. split; [eapply direct_bind_some; eassumption|].
      destruct result; [|exact I]. destruct sound as [[b [typed erasedb]]].
      destruct spec as [[out [erasedout [signatures [outTypes outBodies]]]]].
      apply sq. exists ({| dname := y.(dname); dtype := y.(dtype); dsort := y.(dsort);
        dbody := b; rarg := y.(rarg) |} :: out).
      split.
      * cbn [map direct_recursive_definitions]. rw erasedout.
        f_equal. unfold template_erased_definition. destruct raw; cbn in *.
        now rw -names -erased -argument erasedb.
      * split; [constructor; [repeat split; reflexivity|exact signatures]|].
        split; constructor; try assumption.
        exact (recovered_body sorted (recursive_declaration_relevance o) typed).
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.
Lemma direct_recursive_correct guard
    (guard_sound : direct_recursive_guard_spec guard) Γ is_cofix inputs n
    (wfΓ : wf_local Σ Γ)
    (types_correct : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies_correct : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_inference_correct (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ
    (if is_cofix then Ast.tCoFix (direct_recursive_definitions inputs) n
     else Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations universes guard (trans_local Γ) is_cofix inputs n).
Proof.
  unfold direct_recursive.
  destruct (direct_recursive_types_correct _ _ types_correct) as [[accepted|] [computed sound]].
  - destruct sound as [[ds [same types]]].
    pose proof (wfΞ := recursive_context_certificate wfΣ Γ ds types wfΓ).
    pose proof (ctx := direct_recursive_context _ _ same). rw ctx.
    destruct (direct_recursive_bodies_correct _ _ _ _ wfΞ same types (bodies_correct _ wfΞ))
      as [[checked|] [executed spec]].
    + destruct spec as [[out [erased [signature [outTypes outBodies]]]]].
      assert (body_types : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
      { now rw -(recursive_signature_context _ _ signature). }
      destruct (guard is_cofix (trans_local Γ) (direct_recursive_definitions inputs)) eqn:guarded.
      * exists (option_map TemplateBasicAst.dtype (nth_error (direct_recursive_definitions inputs) n)).
        split.
        -- eapply direct_bind_some; [exact computed|].
           eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
        -- rw -erased nth_error_map.
           destruct (nth_error out n) as [d|] eqn:selected; [|exact I]. cbn [option_map].
           rw -erased in guarded.
           pose proof (valid := guard_sound is_cofix Γ out wfΓ outTypes body_types guarded).
           destruct is_cofix;
             [destruct valid as [guarded' wellformed]
             |destruct valid as [guarded' [wellformed [obligations]]]];
             apply sq; eexists; exists d.(dtype); split; [split| |split|];
             try reflexivity.
           ++ eapply type_CoFix; eassumption.
           ++ reflexivity.
           ++ eapply type_Fix; eassumption.
           ++ reflexivity.
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_reject_recursive_guard_spec :
  direct_recursive_guard_spec (fun _ _ _ => false).
Proof. intros is_cofix Γ ds hw types bodies impossible. discriminate. Qed.
End Correctness.
