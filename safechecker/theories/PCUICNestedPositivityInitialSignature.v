(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation PCUICNestedPositivitySymbolicSignature
 TemplateNestedPositivityFieldReadback.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Initial.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) kn md
 (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None).
Lemma nested_arities_signature_extends :
 nested_signature_extension (nested_declared_signature Σ.1)
   (nested_declared_signature (arities_env Σ kn md).1).
Proof.
 intros ind constructor arity known.
 unfold nested_declared_signature, lookup_inductive, lookup_constructor,
   lookup_constructor_gen,lookup_inductive_gen,lookup_minductive_gen in known |- *.
 change (lookup_env (arities_env Σ kn md).1 ind.(inductive_mind)) with
   (if eqb ind.(inductive_mind) kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ ind.(inductive_mind)).
 destruct(eqb_spec ind.(inductive_mind) kn) as [same|different].
 - rw same fresh in known. destruct constructor; discriminate.
 - exact known.
Qed.
Lemma nested_arities_symbolic_signature :
 nested_symbolic_signature Σ kn md [] (nested_declared_signature (arities_env Σ kn md).1).
Proof.
 constructor.
 - eapply nested_signature_models_extension; [exact(nested_declared_signature_models wfΣ)|exact nested_arities_signature_extends].
 - intros i body chosen.
   assert(declared:declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body)).
   { split.
     - left. reflexivity.
     - cbn[arities_decl ind_bodies]. now rw nth_error_map chosen. }
   exact(nested_declared_signature_count wfAr _ (nested_declared_signature_models wfAr) _ _ _ declared).
 - intros name missing other active.
   unfold nested_declared_signature,lookup_inductive,lookup_inductive_gen,lookup_minductive_gen.
   cbn[inductive_mind inductive_ind].
   change (lookup_env (arities_env Σ kn md).1 name) with
     (if eqb name kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ name).
   destruct(eqb_spec name kn); [contradiction|]. now rw missing.
Qed.
End Initial.
