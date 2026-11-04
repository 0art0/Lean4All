From Equations.Prop Require Import DepElim.
(* Distributed under the terms of the MIT license. *)
(** Structural full-application invariant for computational inductive and
    constructor nodes. Signatures may include symbolic heads; they need not be
    typing environments. Typing supplies the invariant for declared heads,
    and substitution and signature extension preserve it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICClosed PCUICTyping PCUICGlobalEnv.
From Stdlib Require Import Lia.
Local Open Scope type_scope.
Definition nested_head_signature := inductive -> option nat -> option nat.
Definition nested_head_count (signature:nested_head_signature) ind constructor nargs :=
 match signature ind constructor with Some expected => Nat.eqb nargs expected | None => false end.
Fixpoint nested_head_saturated (signature:nested_head_signature) (t:term) : bool :=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ => true
 | tUp _ _ A => nested_head_saturated signature A
 | tEvar _ args => forallb (nested_head_saturated signature) args
 | tProd _ _ _ A B => nested_head_saturated signature A && nested_head_saturated signature B
 | tLambda _ _ _ A _ body => nested_head_saturated signature A && nested_head_saturated signature body
 | tLetIn _ _ value A body _ => nested_head_saturated signature value && nested_head_saturated signature A && nested_head_saturated signature body
 | tApp _ _ _ _ _ f a => nested_head_saturated signature f && nested_head_saturated signature a
 | tInd ind _ args => nested_head_count signature ind None #|args| && forallb (nested_head_saturated signature) args
 | tConstruct ind c _ args => nested_head_count signature ind (Some c) #|args| && forallb (nested_head_saturated signature) args
 | tCase _ p c branches => forallb (nested_head_saturated signature) p.(pparams) && nested_head_saturated signature p.(preturn) && nested_head_saturated signature c && forallb (fun b=>nested_head_saturated signature b.(bbody)) branches
 | tProj _ _ _ _ c => nested_head_saturated signature c
 | tFix defs _ | tCoFix defs _ => forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs
 | tPrim p => test_prim (nested_head_saturated signature) p
 end.
Lemma nested_head_saturated_lift signature t n k :
 nested_head_saturated signature (lift n k t) = nested_head_saturated signature t.
Proof.
 revert k; induction t using term_forall_list_ind; intro k; cbn in *;
 autorewrite with map; try rewrite ?length_map; unfold shiftf,map_def,test_def in *; cbn in *; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.
Lemma nested_head_saturated_instance signature t u :
 nested_head_saturated signature (subst_instance u t) = nested_head_saturated signature t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; try rewrite ?length_map; unfold map_def,map_def_su,test_def in *;
 cbn in *; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.
Lemma nested_head_saturated_subst signature t values k :
 nested_head_saturated signature t -> forallb (nested_head_saturated signature) values ->
 nested_head_saturated signature (subst values k t).
Proof.
 intros original replacements. induction t in k, original |- * using term_forall_list_ind;
 cbn in *; autorewrite with map; try rewrite ?length_map;
 unfold shiftf,map_def,test_def in *;
 repeat (rtoProp; cbn in *; solve_all); try easy.
 - destruct (Nat.leb k n); [|reflexivity]. destruct (nth_error values (n-k)) eqn:selected; [|reflexivity].
   rewrite nested_head_saturated_lift. exact (nth_error_all selected replacements).
Qed.
Definition nested_signature_models (Σ:global_env_ext) (signature:nested_head_signature) :=
 (forall ind md body u, declared_inductive Σ ind md body ->
   signature ind None = Some (context_assumptions (List.rev (ind_telescope md body u)))) *
 (forall ind c md body cd u, declared_constructor Σ (ind,c) md body cd ->
   signature ind (Some c) = Some (context_assumptions (List.rev (cstr_telescope ind md cd u)))).
Lemma nested_ctx_inst_saturated {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext}
 signature Γ args Δ (models:nested_signature_models Σ signature)
 (inputs:ctx_inst (Prop_conj typing
   (fun Σ Γ t T => forall signature, nested_signature_models Σ signature -> nested_head_saturated signature t) Σ) Γ args Δ) :
 forallb (nested_head_saturated signature) args.
Proof.
 induction inputs as [|na s A a args Δ [typed saturated] inputs ih|na s b A args Δ inputs ih];
 cbn; [reflexivity| |exact ih]. now rewrite (saturated signature models), ih.
Qed.
Lemma nested_local_env_saturated {Σ:global_env_ext} signature Γ (models:nested_signature_models Σ signature)
 (local:All_local_env (fun Γ j=>forall signature, nested_signature_models Σ signature ->
    lift_wfb_term (nested_head_saturated signature) j) Γ) : test_context (nested_head_saturated signature) Γ.
Proof.
 induction local as [|Γ na s A local ih data|Γ na s b A local ih data];
 cbn; [reflexivity| |]; rewrite ih; exact (data signature models).
Qed.
Lemma typing_head_saturation {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} :
 env_prop (fun Σ Γ t T => forall signature, nested_signature_models Σ signature -> nested_head_saturated signature t)
  (fun Σ Γ j=>forall signature, nested_signature_models Σ signature -> lift_wfb_term (nested_head_saturated signature) j)
  (fun Σ Γ=>forall signature, nested_signature_models Σ signature -> test_context (nested_head_saturated signature) Γ).
Proof.
 apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros;
 unfold lift_wfb_term in *; cbn in *;
 repeat match goal with
 | h:forall signature, nested_signature_models ?env signature -> _, ready:nested_signature_models ?env ?signature |- _ =>
   specialize (h signature ready)
 end; try solve [repeat (rtoProp; cbn in *; solve_all); intuition auto].
 - destruct X as (term_conj & s & [typed_ty saturated_ty] & conditions).
   specialize (saturated_ty signature H). apply andb_true_iff; split; [|exact saturated_ty].
   destruct j_term as [tm|]; cbn in term_conj |- *; [exact (term_conj.2 signature H)|reflexivity].
 - eapply nested_local_env_saturated; eassumption.
 - apply andb_true_iff; split.
   + unfold nested_head_count. rewrite (H1.1 _ _ _ u isdecl).
     apply Nat.eqb_eq. exact (ctx_inst_length X0).
   + eapply nested_ctx_inst_saturated; eassumption.
 - apply andb_true_iff; split.
   + unfold nested_head_count. rewrite (H1.2 _ _ _ _ _ u isdecl).
     apply Nat.eqb_eq. exact (ctx_inst_length X0).
   + eapply nested_ctx_inst_saturated; eassumption.
 - pose proof (arguments:=nested_ctx_inst_saturated signature Γ _ _ H14 X2).
   rewrite forallb_app in arguments. apply andb_true_iff in arguments as [parameters indices_saturated].
   assert (branches:forallb (fun br=>nested_head_saturated signature br.(bbody)) brs).
   { apply All_forallb. eapply All2i_All_right; [exact X4|].
     intros idx cd br [alpha [context [[typed_body saturated_body] typed_result]]].
     exact (saturated_body signature H14). }
   now rewrite parameters, branches, H7, H3.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
   specialize (a0 signature H3); specialize (b signature H3); cbn in a0,b;
   apply andb_true_iff in b as [body ty]; unfold test_def; apply andb_true_iff; split; assumption.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
   specialize (a0 signature H3); specialize (b signature H3); cbn in a0,b;
   apply andb_true_iff in b as [body ty]; unfold test_def; apply andb_true_iff; split; assumption.
 - destruct p as [tag []]; cbn in *; try reflexivity.
   depelim X0. rewrite (hty signature H3), (hdef signature H3), !andb_true_r.
   apply All_forallb. eapply All_impl; [exact hvalue|].
   intros x saturated. exact (saturated signature H3).
Qed.

Definition nested_declared_signature (Σ:global_env) : nested_head_signature :=
 fun ind constructor =>
 match constructor with
 | None => match lookup_inductive Σ ind with
   | Some (md,body) => Some (context_assumptions (ind_telescope md body Instance.empty))
   | None => None end
 | Some c => match lookup_constructor Σ ind c with
   | Some (md,body,cd) => Some (context_assumptions (cstr_telescope ind md cd Instance.empty))
   | None => None end
 end.
Lemma nested_declared_signature_models {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext} (wfΣ:wf Σ) :
 nested_signature_models Σ (nested_declared_signature Σ.1).
Proof.
 split; intros; unfold nested_declared_signature, lookup_inductive, lookup_constructor.
 - pose proof (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ:=wfΣ) H)) as found.
   change (lookup_inductive Σ.1 ind = Some (md,body)) in found.
   unfold lookup_inductive in found. rewrite found.
   f_equal. rewrite context_assumptions_rev. unfold ind_telescope.
   repeat rewrite context_assumptions_app; repeat rewrite context_assumptions_subst_instance; reflexivity.
 - pose proof (declared_constructor_lookup_gen (declared_constructor_to_gen (wfΣ:=wfΣ) H)) as found.
   change (lookup_constructor Σ.1 ind c = Some (md,body,cd)) in found.
   unfold lookup_constructor in found. rewrite found.
   f_equal. rewrite context_assumptions_rev. unfold cstr_telescope, app_context.
   repeat rewrite context_assumptions_app; repeat rewrite context_assumptions_subst_instance; reflexivity.
Qed.
Lemma nested_typed_head_saturated {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext} {Γ t T} :
 wf Σ -> typing Σ Γ t T -> nested_head_saturated (nested_declared_signature Σ.1) t.
Proof.
 intros wfΣ typed. exact (env_prop_typing typing_head_saturation Σ wfΣ Γ t T typed _ (nested_declared_signature_models wfΣ)).
Qed.

Definition nested_signature_extension (source target:nested_head_signature) :=
 forall ind constructor n, source ind constructor = Some n -> target ind constructor = Some n.
Lemma nested_head_count_extension source target (extends:nested_signature_extension source target) ind constructor n :
 nested_head_count source ind constructor n -> nested_head_count target ind constructor n.
Proof.
 unfold nested_head_count. destruct (source ind constructor) eqn:found; [|discriminate].
 now rewrite (extends _ _ _ found).
Qed.
Lemma nested_head_saturated_extension source target (extends:nested_signature_extension source target) t :
 nested_head_saturated source t -> nested_head_saturated target t.
Proof.
 induction t using term_forall_list_ind; intro saturated; cbn in *; unfold test_def in *;
 repeat (rtoProp; cbn in *; solve_all); try easy;
 eapply nested_head_count_extension; eassumption.
Qed.
Lemma nested_signature_models_extension Σ source target :
 nested_signature_models Σ source -> nested_signature_extension source target -> nested_signature_models Σ target.
Proof.
 intros [inds ctors] extends. split; intros; apply extends; [eapply inds|eapply ctors]; eassumption.
Qed.
Definition nested_signature_add (signature:nested_head_signature) marker arity : nested_head_signature :=
 fun ind constructor => if eqb ind marker && match constructor with None=>true|Some _=>false end
 then Some arity else signature ind constructor.
Lemma nested_signature_add_extends signature marker arity : signature marker None=None ->
 nested_signature_extension signature (nested_signature_add signature marker arity).
Proof.
 intros missing ind constructor n found. unfold nested_signature_add.
 destruct constructor; cbn; [now rewrite andb_false_r|].
 rewrite andb_true_r. destruct (eqb_spec ind marker); [subst; congruence|exact found].
Qed.
Lemma nested_signature_added signature marker arity : nested_signature_add signature marker arity marker None = Some arity.
Proof. unfold nested_signature_add. now rewrite eqb_refl. Qed.

Lemma nested_head_saturated_spine signature head args :
 nested_head_saturated signature (mkApps head args) =
 (nested_head_saturated signature head && forallb (fun a=>nested_head_saturated signature a.(aa_arg)) args).
Proof.
 induction args as [|a args ih] in head |- *; cbn; [now rewrite andb_true_r|].
 rewrite ih. cbn. now rewrite andb_assoc.
Qed.
