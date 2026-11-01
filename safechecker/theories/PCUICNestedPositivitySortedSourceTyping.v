(* Distributed under the terms of the MIT license. *)
(** Constructor sources remain sorted after removing their parameter telescope
    and expanding parameter definitions. Keep this information for local type
    inspection, including when SProp is enabled. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICInduction PCUICTelescopeWf PCUICCompletion PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySourceTyping.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Sorted.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}{wfΣ:wf Σ}.
Lemma nested_let_cached_body Γ na sd b B t A T:
 typing Σ Γ(tLetIn na sd b B t A)T -> typing Σ(Γ,,vdef na sd b B)t A.
Proof. intro typed. depind typed; eauto. Qed.
Lemma nested_telescope_sorted_body (Δ:context):forall Γ s B u,
 typing Σ Γ(it_mkProd_or_LetIn Δ s B)(tSort u) ->
 ∑ v,typing Σ(Γ,,,Δ)B(tSort v).
Proof.
 induction Δ using ctx_length_rev_ind;intros Γ0 s B u typed.
 - exists u. exact typed.
 - rename Γ into Δ0. rename X into ih.
   rw it_mkProd_or_LetIn_app in typed. rw /app_context -app_assoc.
   destruct d as[na[b|]A sd];cbn in typed.
   + eapply ih;[now len|]. exact(nested_let_cached_body _ _ _ _ _ _ _ _ typed).
   + eapply ih;[now len|]. exact(inversion_Prod_codom typed).
Qed.
Lemma nested_checked_constructor_source_sorted kn md body cd sorts
 (declared:declared_minductive Σ kn md)(bodies:md.(ind_bodies)<>[])
 (checked:on_constructor(lift_typing typing)Σ kn md 0 body body.(ind_indices)cd sorts):
 ∑ s,typing Σ(smash_context [] md.(ind_params))(nested_constructor_source kn md body cd)(tSort s).
Proof.
 destruct(on_ctype checked)as[_[s[typed _]]].
 pose proof(typing_complete wfΣ declared bodies typed)as completed.
 rw checked.(cstr_eq)in completed.
 destruct(nested_telescope_sorted_body md.(ind_params) _ _ _ _ completed)as[u tail].
 exists u.
 pose proof(nested_expand_lets_typed md.(ind_params)[] _ _ tail)as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.
End Sorted.

Theorem nested_declared_constructor_source_sorted
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}{wfΣ:wf Σ}kn md body cd c
 (declared:declared_constructor Σ(mkInd kn 0,c)md body cd):
 ∑ s,typing(Σ.1,md.(ind_universes))(smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd)(tSort s).
Proof.
 destruct(on_declared_constructor(wfΣ:=wfΣ)declared)as[[oni onb][s[selected checked]]].
 destruct declared as[[mind at_body]at_constructor].
 eapply(nested_checked_constructor_source_sorted(Σ:=(Σ.1,md.(ind_universes)))
   (wfΣ:=wfΣ)kn md body cd s mind);[|exact checked].
 intro empty. pose proof at_body as present. rw empty in present. discriminate.
Qed.
