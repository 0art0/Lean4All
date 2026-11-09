(* Distributed under the terms of the MIT license. *)
(** Source scope from checked declaration metadata, shared by actual and generic
    opening. Parameter lets are eliminated syntactically. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICClosedTyp
 PCUICGuardSpecification PCUICCaseInstantiation PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import NestedExpansionNumbering.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma nested_capture_let_scoped k na s b A B T :
 closedn k (tLetIn na s b A B T) -> closedn k (subst [b] 0 B).
Proof.
 cbn. move/andP=> [/andP [/andP [body domain] codomain] annotation].
 apply closedn_subst0; [now cbn; rw body|]. cbn. now rw Nat.add_1_r.
Qed.

Section Sources.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
(** Read scope from stored constructor metadata and eliminate parameter lets
    syntactically; no typing-completion theorem is needed for this step. *)
Lemma nested_copy_sources_scoped ind (args : list term) container body :
 declared_inductive Σ ind container body -> ind.(inductive_ind) = 0 ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 #|args| = ind_realargs body ->
 All (fun cd => closedn #|firstn container.(ind_npars) args|
   (nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors).
Proof.
 intros declared zero parameters arity.
 assert (head : mkInd ind.(inductive_mind) 0 = ind) by (destruct ind; cbn in *; now subst).
 assert (declared' : declared_inductive Σ (mkInd ind.(inductive_mind) 0) container body) by now rw head.
 pose proof (declared_inductive_closed_constructors (wfΣ := wfΣ) declared') as scoped.
 pose proof (declared_inductive_closed_params (wfΣ := wfΣ) declared') as params_scoped.
 destruct (on_declared_inductive (wfΣ := wfΣ) declared') as [formed body_checked].
 pose proof (All2_All_mix_left scoped (onConstructors body_checked)) as constructors.
 assert (count : #|firstn container.(ind_npars) args| = #|smash_context [] container.(ind_params)|).
 { rw length_firstn smash_context_length -parameters. apply Nat.min_l.
   rw arity (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared'). rw -parameters. cbn. lia. }
 rw count smash_context_length.
 eapply All2_All_left; [exact constructors|]. intros cd sorts [ctor_scoped checked].
 unfold nested_constructor_source, expand_lets.
 rw (closedn_expand_lets_eq 0 _ 0 _ params_scoped).
 move/andP: ctor_scoped=> [_ type_scoped].
 rw (cstr_eq checked) closedn_it_mkProd_or_LetIn in type_scoped.
 now move/andP: type_scoped=> [_ result].
Qed.

End Sources.
Section Roots.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (owner : kername) (md : mutual_inductive_body).
Let Σ := (base, md.(ind_universes)).
Lemma nested_checked_constructor_scopes :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md).
Proof.
 intros fresh universes checked.
 assert (staged : wf (arities_env Σ owner md).1).
 { destruct base as [univs declarations retro]. destruct wfbase as [univs_wf decls_wf].
   exact (wf_arities_env (unbox univs_wf) decls_wf fresh universes checked). }
 assert (scopes : Alli (fun _ body => All (fun cd => closedn 0 cd.(cstr_type)) body.(ind_ctors)) 0 md.(ind_bodies)).
 { eapply Alli_impl; [exact (onInductives checked)|]. intros result body formed.
   eapply All2_All_left; [exact (onConstructors formed)|].
   intros cd sorts constructor_ok.
   destruct (on_ctype constructor_ok) as [_ [s [typed relevance]]].
   exact (subject_closed (Σ := arities_env Σ owner md) (wfΣ := staged) typed). }
 assert (all : All (fun body => All (fun cd => closedn 0 cd.(cstr_type)) body.(ind_ctors)) md.(ind_bodies)).
 { eapply Alli_All; [exact scopes|]. intros i body scoped. exact scoped. }
 assert (flatten : forall start, All (fun source => closedn 0 source.2.(cstr_type))
   (concat (mapi_rec (fun result body => map (fun cd => (result,cd)) body.(ind_ctors)) md.(ind_bodies) start))).
 { clear scopes. induction all as [|body bodies first rest IH]; intro start; cbn; [constructor|].
   apply All_app_inv; [|exact (IH (S start))]. apply All_map. exact first. }
 exact (flatten 0).
Qed.

End Roots.
