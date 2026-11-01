(* Distributed under the terms of the MIT license. *)
(** Saturation survives context instantiation and parameter-let expansion.
    Checked declarations supply it for constant bodies and constructor contexts,
    including when the signature has additional symbolic heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICWeakeningEnvTyp PCUICCompletion PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation PCUICPositivitySkeleton.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Lemma nested_telescope_saturation signature Γ s t :
 nested_head_saturated signature (it_mkProd_or_LetIn Γ s t) =
 (test_context (nested_head_saturated signature) Γ && nested_head_saturated signature t).
Proof.
 induction Γ as [|d Γ ih] in s,t |- *; [reflexivity|].
 change (nested_head_saturated signature (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s)
   (mkProd_or_LetIn d s t)) = (test_context (nested_head_saturated signature) (d::Γ) && nested_head_saturated signature t)).
 rewrite ih. destruct d as [na [b|] A u]; cbn; unfold test_decl; cbn;
 destruct (test_context (nested_head_saturated signature) Γ), (nested_head_saturated signature A), (nested_head_saturated signature t);
 try destruct (nested_head_saturated signature b); reflexivity.
Qed.
Lemma nested_extended_subst_saturated signature Γ k :
 test_context (nested_head_saturated signature) Γ -> All (nested_head_saturated signature) (extended_subst Γ k).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; intro absent; [constructor| |];
 apply andb_and in absent as [tail head];
 unfold test_decl in head; cbn in head.
 - apply andb_and in head as [body domain]. constructor; [|now apply ih].
   apply nested_head_saturated_subst; [now rewrite nested_head_saturated_lift|]. apply All_forallb. now apply ih.
 - constructor; [reflexivity|now apply ih].
Qed.

Lemma nested_fold_context_saturated signature (F : nat -> term -> term) (Γ : context) :
 (forall k t, nested_head_saturated signature t -> nested_head_saturated signature (F k t)) ->
 test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (fold_context_k F Γ).
Proof.
 intros preserves. induction Γ as [|[na [b|] A s] Γ ih]; intro absent;
 [reflexivity| |]; rewrite fold_context_k_snoc0; cbn in *;
 apply andb_and in absent as [tail head]; apply andb_and; split; try now apply ih;
 unfold test_decl, map_decl in *; cbn in *.
 - apply andb_and in head as [body typ]. apply andb_and; split; now apply preserves.
 - now apply preserves.
Qed.
Lemma nested_expand_context_saturated signature params Γ :
 test_context (nested_head_saturated signature) params -> test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (expand_lets_ctx params Γ).
Proof.
 intros parameters source. unfold expand_lets_ctx, expand_lets_k_ctx, subst_context.
 apply nested_fold_context_saturated.
 - intros k t absent. apply nested_head_saturated_subst; [exact absent|].
   apply All_forallb. now apply nested_extended_subst_saturated.
 - unfold lift_context. apply nested_fold_context_saturated; [|exact source].
   intros k t absent. now rewrite nested_head_saturated_lift.
Qed.
Lemma nested_instance_context_saturated signature u (Γ : context) :
 test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (subst_instance u Γ).
Proof.
 induction Γ as [|d Γ ih]; intro absent; [reflexivity|].
 change (is_true (test_context (nested_head_saturated signature) Γ@[u] &&
   test_decl (nested_head_saturated signature) (map_decl_su (subst_instance u) (subst_instance u) d))).
 apply andb_and in absent as [tail head]. apply andb_and; split; [exact (ih tail)|].
 destruct d as [na [b|] A s]; unfold test_decl, map_decl_su in *; cbn in *;
 now rewrite !nested_head_saturated_instance.
Qed.


Lemma nested_signature_models_universes Σ signature u :
 nested_signature_models Σ signature -> nested_signature_models (Σ.1,u) signature.
Proof. exact (fun models=>models). Qed.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature).
Lemma nested_saturated_declared_constant c d b :
 declared_constant Σ c d -> d.(cst_body)=Some b -> nested_head_saturated signature b.
Proof.
 intros declared body. pose proof (on_declared_constant wfΣ declared) as checked.
 unfold on_constant_decl in checked. rewrite body in checked. cbn in checked.
 exact (env_prop_typing typing_head_saturation (Σ.1,d.(cst_universes)) wfΣ [] b _ checked.1.1 signature models).
Qed.
Lemma nested_saturated_declared_constructor_contexts ind md body cd c :
 declared_constructor Σ (ind,c) md body cd ->
 test_context (nested_head_saturated signature) md.(ind_params) *
 test_context (nested_head_saturated signature) cd.(cstr_args).
Proof.
 intro declared.
 destruct (on_declared_constructor (wfΣ:=wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 assert (nonempty : md.(ind_bodies) <> []).
 { intro empty. pose proof at_body as found. rewrite empty in found; cbn in found; destruct (inductive_ind ind) in found; discriminate. }
 destruct checked.(on_ctype) as [_ [u [typed _]]].
 pose proof (typing_complete (Σ:=(Σ.1,md.(ind_universes))) wfΣ mind nonempty typed) as completed.
 pose proof (env_prop_typing typing_head_saturation (Σ.1,md.(ind_universes)) wfΣ [] _ _ completed signature models) as saturated.
 change (is_true (nested_head_saturated signature cd.(cstr_type))) in saturated.
 rewrite checked.(cstr_eq), !nested_telescope_saturation in saturated.
 apply andb_and in saturated as [parameters saturated].
 apply andb_and in saturated as [arguments _]. now split.
Qed.
End Checked.
