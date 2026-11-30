(* Distributed under the terms of the MIT license. *)
(** The persistent checked prefix of the Lean pipeline: [TemplateIncrementalKernel]
    with the sealed walk of [TemplateSealedKernel].  Once the
    retroknowledge is complete ([sealing_enabled]), an accepted sealable
    constant (source opaque, not a quotient constant, with a body) is stored
    without its body, so the
    prefix holds an axiom for it; [sealed_kernel_reference] relates the stored
    prefix to [run_template_sealed_kernel_environment], whose soundness
    theorems also give the well-formedness of the environment with the
    bodies. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames Universes Environment.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEnvUniverses.
From MetaRocq.SafeChecker Require Import TemplateSyntaxSharingScope TemplateDirectEnvCheck
  TemplateDirectCheckEliminations TemplateNestedKernel TemplateNestedInductive
  TemplateGuardSpecification TemplateNestedUniformPositivity TemplateNestedPositivityLinks TemplateDirectCheck TemplateDirectInductive
  TemplateIncrementalKernel TemplateSealedKernel TemplateConversionLazyDeltaCorrectness.
Import ListNotations.
Import TemplateLazyDeltaCorrectness.
Set Default Goal Selector "!".

Section SealedPrefix.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Definition sealed_declarations retro :=
  direct_sealed_declarations sprop (direct_completed_guard template_recursive_guard)
    (nested_inductive sprop template_recursive_guard template_uniform_positivity_check)
    ContextSet.empty retro (sealing_enabled retro).

Fixpoint sealed_extend_declarations retro checked (delta : Ast.Env.global_declarations) :=
 match delta with
 | [] => p_ret (Some checked)
 | (kn,raw)::rest =>
   direct_bind (sealed_extend_declarations retro checked rest) (fun prefix =>
     incremental_declaration_progress kn prefix (direct_bind (template_syntax_scope (direct_global_declaration sprop
       (direct_completed_guard template_recursive_guard)
       (nested_inductive sprop template_recursive_guard template_uniform_positivity_check)
       ContextSet.empty retro prefix kn raw))
       (fun body => p_ret (Some ((kn,template_seal_decl (sealing_enabled retro) body)::prefix)))))
 end.

Lemma sealed_extend_reference retro raws checked delta answer :
 sealed_declarations retro raws ↦ Some checked ->
 sealed_extend_declarations retro checked delta ↦ answer ->
 sealed_declarations retro (delta ++ raws) ↦ answer.
Proof.
 induction delta as [|[kn raw] delta IH] in answer |- *; intros previous extended.
 - cbn in extended. apply hasdef_ret_inv in extended. now subst answer.
 - cbn [sealed_extend_declarations] in extended.
   unfold direct_bind in extended.
   apply hasdef_bind_inv in extended as [[prefix|] [first rest]].
   + cbn [app sealed_declarations direct_sealed_declarations].
     unfold direct_bind. eapply hasdef_bind; [exact (IH _ previous first)|exact rest].
   + cbn [app sealed_declarations direct_sealed_declarations].
     unfold direct_bind. eapply hasdef_bind; [exact (IH _ previous first)|exact rest].
Qed.

(** The stored prefix. The raw declarations are kept ([sealed_raw = Some _])
    only while sealing is disabled, i.e. until the retroknowledge is
    complete; afterwards they exist only in the proof [sealed_execution].
    A retroknowledge change after that point is refused (fail closed). *)
Record sealed_kernel_prefix := {
 sealed_retro : Retroknowledge.t;
 sealed_raw : option Ast.Env.global_declarations;
 sealed_checked : Ast.Env.global_declarations;
 sealed_execution : exists raws, sealed_declarations sealed_retro raws ↦ Some sealed_checked /\
   (forall kept, sealed_raw = Some kept -> raws = kept)
}.

Definition sealed_keep retro (raws : Ast.Env.global_declarations) :=
 if sealing_enabled retro then None else Some raws.

Lemma sealed_keep_spec retro raws kept : sealed_keep retro raws = Some kept -> raws = kept.
Proof. unfold sealed_keep. destruct (sealing_enabled retro); [discriminate|now intros [= ->]]. Qed.

Lemma sealed_empty_execution :
 exists raws, sealed_declarations Retroknowledge.empty raws ↦ Some [] /\
   (forall kept, Some [] = Some kept -> raws = kept).
Proof. exists []. split; [apply hasdef_ret|now intros kept [= ->]]. Qed.

Definition sealed_empty : sealed_kernel_prefix :=
 {| sealed_retro := Retroknowledge.empty;
    sealed_raw := Some []; sealed_checked := [];
    sealed_execution := sealed_empty_execution |}.

Definition sealed_extend (retro : Retroknowledge.t)
 (delta : Ast.Env.global_declarations) (prefix : sealed_kernel_prefix) :
 partial (option sealed_kernel_prefix).
Proof.
 destruct (incremental_retro_eq retro prefix.(sealed_retro)) as [same|different].
 - subst retro.
   refine (p_bind (incremental_observe
     (sealed_extend_declarations prefix.(sealed_retro) prefix.(sealed_checked) delta))
     (fun observed => _)).
   destruct observed as [result run]. destruct result as [checked|].
   + refine (p_ret (Some {| sealed_retro := prefix.(sealed_retro);
       sealed_raw := match prefix.(sealed_raw) with
         | Some kept => sealed_keep prefix.(sealed_retro) (delta ++ kept) | None => None end;
       sealed_checked := checked; sealed_execution := _ |})).
     destruct prefix.(sealed_execution) as [raws [previous kept]].
     exists (delta ++ raws). split; [eapply sealed_extend_reference; [exact previous|exact run]|].
     intros kept' hk. destruct prefix.(sealed_raw) as [k|]; [|discriminate].
     rewrite (kept k eq_refl). exact (sealed_keep_spec _ _ _ hk).
   + exact (p_ret None).
 - destruct prefix.(sealed_raw) as [kept|] eqn:hraw.
   2: exact (p_ret None).
   refine (p_bind (incremental_observe
     (sealed_extend_declarations retro [] (delta ++ kept)))
     (fun observed => _)).
   destruct observed as [result run]. destruct result as [checked|].
   + refine (p_ret (Some {| sealed_retro := retro;
       sealed_raw := sealed_keep retro (delta ++ kept);
       sealed_checked := checked; sealed_execution := _ |})).
     exists (delta ++ kept). split; [|exact (sealed_keep_spec _ _)].
     assert (empty : sealed_declarations retro [] ↦ Some []).
     { cbn [sealed_declarations direct_sealed_declarations]. apply hasdef_ret. }
     assert (all_checked : sealed_declarations retro
       ((delta ++ kept) ++ []) ↦ Some checked).
     { eapply sealed_extend_reference; [exact empty|exact run]. }
     now rewrite app_nil_r in all_checked.
   + exact (p_ret None).
Defined.

Definition sealed_checked_environment (prefix : sealed_kernel_prefix) : Ast.Env.global_env :=
 {| Ast.Env.universes := ContextSet.empty;
    Ast.Env.declarations := prefix.(sealed_checked);
    Ast.Env.retroknowledge := prefix.(sealed_retro) |}.

Theorem sealed_kernel_reference prefix :
 exists raw, Ast.Env.retroknowledge raw = prefix.(sealed_retro) /\
 Ast.Env.universes raw = ContextSet.empty /\
 run_template_sealed_kernel_environment sprop raw ↦ Some (sealed_checked_environment prefix).
Proof.
 destruct prefix.(sealed_execution) as [raws [execution _]].
 exists {| Ast.Env.universes := ContextSet.empty; Ast.Env.declarations := raws;
   Ast.Env.retroknowledge := prefix.(sealed_retro) |}.
 split; [reflexivity|split; [reflexivity|]].
 unfold run_template_sealed_kernel_environment,nested_sealed_environment,direct_sealed_environment.
 cbn [Ast.Env.universes Ast.Env.retroknowledge Ast.Env.declarations].
 destruct (on_global_univs_dec ContextSet.empty) as [valid|invalid].
 - unfold direct_bind. eapply hasdef_bind; [exact execution|apply hasdef_ret].
 - exfalso. apply invalid. repeat split.
   + intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
   + intros x member. unfold global_levels in member. cbn in member.
     apply LevelSet.singleton_spec in member. subst x. reflexivity.
   + exists {| valuation_mono := fun _ => xH; valuation_poly := fun _ => 0 |}.
     intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.
End SealedPrefix.
