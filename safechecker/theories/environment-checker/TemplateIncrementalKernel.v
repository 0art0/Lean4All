From MetaRocq.SafeChecker Require Import TemplateSyntaxSharingScope.
(* Distributed under the terms of the MIT license. *)
(** A persistent checked prefix. Cached answers carry observations of the
    unchanged declaration checker; extending a prefix checks only new output.
    Changing retroknowledge rebuilds the prefix under the new registration. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames Universes Environment.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEnvUniverses.
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheck
  TemplateDirectCheckEliminations TemplateNestedKernel TemplateNestedInductive
  TemplateGuardSpecification TemplateNestedUniformPositivity TemplateNestedPositivityLinks TemplateDirectCheck TemplateDirectInductive.
From MetaRocq.Export Require Import ImportUnified.
Import ListNotations.
Set Default Goal Selector "!".

Definition incremental_observe {A} (p : partial A) : partial (@sig A (fun r => hasdef p r)).
Proof.
 refine (guarded (defined p) (fun h => @exist A (fun r => p ↦ r) (value p h) _)).
 exact (proj2 (hasdef_equiv p _ h) eq_refl).
Defined.

(** Optional runtime observation is definitionally the original computation.
    It cannot supply or replace a declaration-checking result. *)
Definition incremental_declaration_progress (kn : kername)
 (prefix : Ast.Env.global_declarations)
 (run : partial (option Ast.Env.global_declarations)) := run.
Lemma incremental_declaration_progress_exact kn prefix run :
 incremental_declaration_progress kn prefix run = run.
Proof. reflexivity. Qed.

Definition incremental_environment_progress (kn : kername)
 (prefix : Ast.Env.global_declarations)
 (run : partial (option Ast.Env.global_env)) := run.
Lemma incremental_environment_progress_exact kn prefix run :
 incremental_environment_progress kn prefix run = run.
Proof. reflexivity. Qed.

Definition incremental_retro_eq (a b : Retroknowledge.t) : {a = b} + {a <> b}.
Proof. decide equality; apply Classes.eq_dec. Defined.

Section Prefix.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Definition incremental_declarations retro :=
  direct_global_declarations sprop (direct_completed_guard template_recursive_guard)
    (nested_inductive sprop template_recursive_guard template_uniform_positivity_check)
    ContextSet.empty retro.

Fixpoint incremental_extend_declarations retro checked (delta : Ast.Env.global_declarations) :=
 match delta with
 | [] => p_ret (Some checked)
 | (kn,raw)::rest =>
   direct_bind (incremental_extend_declarations retro checked rest) (fun prefix =>
     incremental_declaration_progress kn prefix (direct_bind (template_syntax_scope (direct_global_declaration sprop
       (direct_completed_guard template_recursive_guard)
       (nested_inductive sprop template_recursive_guard template_uniform_positivity_check)
       ContextSet.empty retro prefix kn raw))
       (fun body => p_ret (Some ((kn,body)::prefix)))))
 end.

Lemma incremental_extend_reference retro raws checked delta answer :
 incremental_declarations retro raws ↦ Some checked ->
 incremental_extend_declarations retro checked delta ↦ answer ->
 incremental_declarations retro (delta ++ raws) ↦ answer.
Proof.
 induction delta as [|[kn raw] delta IH] in answer |- *; intros previous extended.
 - cbn in extended. apply hasdef_ret_inv in extended. now subst answer.
 - cbn [incremental_extend_declarations] in extended.
   unfold direct_bind in extended.
   apply hasdef_bind_inv in extended as [[prefix|] [first rest]].
   + cbn [app incremental_declarations direct_global_declarations].
     unfold direct_bind. eapply hasdef_bind; [exact (IH _ previous first)|exact rest].
   + cbn [app incremental_declarations direct_global_declarations].
     unfold direct_bind. eapply hasdef_bind; [exact (IH _ previous first)|exact rest].
Qed.

Record incremental_kernel_prefix := {
 incremental_retro : Retroknowledge.t;
 incremental_raw : Ast.Env.global_declarations;
 incremental_checked : Ast.Env.global_declarations;
 incremental_execution : incremental_declarations incremental_retro incremental_raw ↦ Some incremental_checked
}.

Definition incremental_empty : incremental_kernel_prefix :=
 {| incremental_retro := Retroknowledge.empty;
    incremental_raw := []; incremental_checked := [];
    incremental_execution := hasdef_ret _ _ |}.

Definition incremental_extend (retro : Retroknowledge.t)
 (delta : Ast.Env.global_declarations) (prefix : incremental_kernel_prefix) :
 partial (option incremental_kernel_prefix).
Proof.
 destruct (incremental_retro_eq retro prefix.(incremental_retro)) as [same|different].
 - subst retro.
   refine (p_bind (incremental_observe
     (incremental_extend_declarations prefix.(incremental_retro) prefix.(incremental_checked) delta))
     (fun observed => _)).
   destruct observed as [result run]. destruct result as [checked|].
   + refine (p_ret (Some {| incremental_retro := prefix.(incremental_retro);
       incremental_raw := delta ++ prefix.(incremental_raw);
       incremental_checked := checked; incremental_execution := _ |})).
     eapply incremental_extend_reference; [exact prefix.(incremental_execution)|exact run].
   + exact (p_ret None).
 - refine (p_bind (incremental_observe
     (incremental_extend_declarations retro [] (delta ++ prefix.(incremental_raw))))
     (fun observed => _)).
   destruct observed as [result run]. destruct result as [checked|].
   + refine (p_ret (Some {| incremental_retro := retro;
       incremental_raw := delta ++ prefix.(incremental_raw);
       incremental_checked := checked; incremental_execution := _ |})).
     assert (empty : incremental_declarations retro [] ↦ Some []).
     { cbn [incremental_declarations direct_global_declarations]. apply hasdef_ret. }
     assert (all_checked : incremental_declarations retro
       ((delta ++ prefix.(incremental_raw)) ++ []) ↦ Some checked).
     { eapply incremental_extend_reference; [exact empty|exact run]. }
     now rewrite app_nil_r in all_checked.
   + exact (p_ret None).
Defined.

Definition incremental_raw_environment (prefix : incremental_kernel_prefix) : Ast.Env.global_env :=
 {| Ast.Env.universes := ContextSet.empty;
    Ast.Env.declarations := prefix.(incremental_raw);
    Ast.Env.retroknowledge := prefix.(incremental_retro) |}.
Definition incremental_checked_environment (prefix : incremental_kernel_prefix) : Ast.Env.global_env :=
 {| Ast.Env.universes := ContextSet.empty;
    Ast.Env.declarations := prefix.(incremental_checked);
    Ast.Env.retroknowledge := prefix.(incremental_retro) |}.

Theorem incremental_kernel_reference prefix :
 run_template_nested_kernel_environment sprop (incremental_raw_environment prefix) ↦
   Some (incremental_checked_environment prefix).
Proof.
 unfold run_template_nested_kernel_environment,nested_kernel_environment,direct_global_environment.
 cbn [incremental_raw_environment].
 destruct (on_global_univs_dec ContextSet.empty) as [valid|invalid].
 - unfold direct_bind. eapply hasdef_bind; [exact prefix.(incremental_execution)|apply hasdef_ret].
 - exfalso. apply invalid. repeat split.
   + intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
   + intros x member. unfold global_levels in member. cbn in member.
     apply LevelSet.singleton_spec in member. subst x. reflexivity.
   + exists {| valuation_mono := fun _ => xH; valuation_poly := fun _ => 0 |}.
     intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.
End Prefix.
