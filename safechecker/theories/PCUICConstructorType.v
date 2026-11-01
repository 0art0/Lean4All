(* Distributed under the terms of the MIT license. *)
(** Constructor type formation from certified contexts and index instances. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICContextSubst PCUICSubslet PCUICCtxInst
  PCUICSubstitution PCUICLiftSubst PCUICConversionBoundary PCUICClosed
  PCUICUnivSubst PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import PCUICTelescopeType.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition cstr_canonical (u : Instance.t) (kn : kername) (i : nat)
    (params args : context) (indices : list term) (s : Sort.t) : term :=
  it_mkProd_or_LetIn params (it_sort_of_prod args s)
    (it_mkProd_or_LetIn args s
      (tInd (mkInd kn i) u (to_extended_list_k params #|args| ++ indices))).


Section Formation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (w : wf Σ).

(** A generic inductive head is typable in its complete telescope, including
    parameter and index definitions. *)
Lemma inductive_telescope_variables {ind md body u}
    (declared : declared_inductive Σ ind md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u) :
  typing Σ (ind_telescope md body u)
    (tInd ind u (to_extended_list (ind_telescope md body u)))
    (tSort body.(ind_sort)@[u]).
Proof.
  pose proof (conv_boundary_ind_telescope (wfΣ := w)
    (Γ := []) localenv_nil declared consistent).1 as telescope.
  rw app_context_nil_l in telescope.
  eapply type_Ind; [exact telescope|exact declared|exact consistent|].
  pose proof (ctx_inst_closed_self (wfΣ := w) (Γ := []) telescope localenv_nil) as walk.
  now rw app_context_nil_l in walk.
Qed.

(** The index walk used by constructor recovery suffices to type the
    conclusion. Definitions in any of the three contexts are allowed. *)
Lemma constructor_conclusion_from_indices {ind md body u params args indices values}
    (declared : declared_inductive Σ ind md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : body.(ind_indices)@[u] = indices)
    (arguments : wf_local Σ (params ,,, args))
    (instance : ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices))) :
  typing Σ (params ,,, args)
    (tInd ind u (to_extended_list_k params #|args| ++ values))
    (tSort body.(ind_sort)@[u]).
Proof.
  pose proof (inductive_telescope_variables declared consistent) as generic.
  rw /ind_telescope subst_instance_app_ctx parameters arity_indices in generic.
  pose proof (weakening_typing (wfΣ := w) (Γ := params) (Γ' := indices)
    arguments generic) as weakened.
  pose proof (ctx_inst_subslet (wfΣ := w) (typing_wf_local weakened) instance)
    as substitution_values.
  pose proof (substitution (wfΣ := w) (Δ := []) substitution_values weakened) as instantiated.
  cbn in instantiated.
  assert (lifted_parameters :
    map (lift #|args| #|indices|) (to_extended_list_k params #|indices|) =
    map (lift0 #|indices|) (to_extended_list_k params #|args|)).
  { pose proof (to_extended_list_k_lift #|indices| 0 params) as index_lift.
    pose proof (to_extended_list_k_lift #|args| 0 params) as argument_lift.
    rw Nat.add_0_r in index_lift. rw Nat.add_0_r in argument_lift.
    rw index_lift argument_lift !map_map_compose.
    apply map_ext. intro t. unfold Basics.compose.
    symmetry. exact (permute_lift t #|args| 0 #|indices| 0 (Nat.le_refl 0)). }
  assert (lifted_indices :
    map (lift #|args| #|indices|) (to_extended_list indices) = to_extended_list indices).
  { transitivity (map (fun t => t) (to_extended_list indices)); [|apply map_id].
    apply map_ext_in. intros t member. apply lift_closed.
    exact ((proj1 (@List.forallb_forall term (closedn #|indices|)
      (to_extended_list indices))) (closedn_to_extended_list indices) t member). }
  cbn in weakened.
  change (typing Σ (params ,,, args)
    (tInd ind u (map (subst0 (ctx_inst_sub instance))
      (map (lift #|args| #|indices|) (to_extended_list (params ,,, indices)))))
    (tSort body.(ind_sort)@[u])) in instantiated.
  rw /to_extended_list to_extended_list_k_app_ctx Nat.add_0_r !map_app
    lifted_parameters lifted_indices in instantiated.
  assert (parameter_values :
    map (subst0 (ctx_inst_sub instance))
      (map (lift0 #|indices|) (to_extended_list_k params #|args|)) =
    to_extended_list_k params #|args|).
  { rw map_map_compose. transitivity (map (fun t => t)
      (to_extended_list_k params #|args|)); [|apply map_id].
    apply map_ext. intro t. unfold Basics.compose.
    apply simpl_subst_k. rw ctx_inst_subst_length List.length_rev lift_context_length.
    reflexivity. }
  assert (index_values : map (subst0 (ctx_inst_sub instance))
      (to_extended_list_k indices 0) = values).
  { pose proof (context_subst_subst_to_extended_list_k
      (ctx_inst_context_subst instance)) as recovered.
    now rw -/(to_extended_list _) to_extended_list_lift in recovered. }
  now rw parameter_values index_values in instantiated.
Qed.

(** The context and the fully applied conclusion determine all product and
    let annotations of the constructor type. No inference of that complete
    type is needed to establish its typing. *)
Lemma cstr_canonical_typing {u kn i params args indices s}
    (arguments : wf_local Σ (params ,,, args))
    (conclusion : typing Σ (params ,,, args)
      (tInd (mkInd kn i) u (to_extended_list_k params #|args| ++ indices)) (tSort s)) :
  typing Σ [] (cstr_canonical u kn i params args indices s)
    (tSort (it_sort_of_prod params (it_sort_of_prod args s))).
Proof.
  unfold cstr_canonical.
  apply (type_it_mkProd_or_LetIn w params []).
  - rw app_context_nil_l. exact (All_local_env_app_inv arguments).1.
  - rw app_context_nil_l.
    exact (type_it_mkProd_or_LetIn w args params _ _ arguments conclusion).
Qed.

End Formation.
