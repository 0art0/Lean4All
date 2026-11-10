(* Distributed under the terms of the MIT license. *)
(** PCUIC structural certificates for generic opening. A fresh marker is
    selected explicitly. These certificates do not assert source-to-target
    typing preservation or provide a set model by themselves. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedUniformInstantiation.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Definition nested_generic_constructor_instance u nrec args container body abstracted :=
 it_mkProd_or_LetIn
   (nested_uniform_context u nrec (firstn container.(ind_npars) args) container.(ind_params))
   (subst_instance u body.(ind_sort))
   (nested_uniform_instance u nrec (firstn container.(ind_npars) args) abstracted).
Lemma nested_generic_constructor_instance_all u args container body abstracted :
 container.(ind_npars) <= #|args| ->
 nested_generic_constructor_instance u container.(ind_npars) args container body abstracted =
 nested_constructor_instance u (firstn container.(ind_npars) args) abstracted.
Proof.
 intro enough. unfold nested_generic_constructor_instance.
 have count : #|firstn container.(ind_npars) args| = container.(ind_npars)
   by (rw length_firstn; apply Nat.min_l; exact enough).
 rw -{1 3}count.
 unfold nested_uniform_context. rw skipn_all. cbn.
 apply nested_uniform_instance_all.
Qed.
Section GenericCertificates.
Context {cf:checker_flags} {gc:GuardChecker}.
Context (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
  one_inductive_body -> constructor_body -> nat -> term -> Type).
    Inductive generic_positive_argument_using (Σ : global_env_ext) (kn : kername)
        (md : mutual_inductive_body) : list nesting_head -> context -> term -> Type :=
    | gpa_closed heads Γ t :
        no_block_occ kn Γ t -> generic_positive_argument_using Σ kn md heads Γ t
    | gpa_recursive heads Γ args ind body :
        #|args| = ind_realargs body -> All (no_block_occ kn Γ) args ->
        mdecl_at_i kn md body ind ->
        generic_positive_argument_using Σ kn md heads Γ
          (tInd ind (abstract_ind_instance md) args)
    | gpa_product heads Γ na sA sB A B :
        no_block_occ kn Γ A ->
        generic_positive_argument_using Σ kn md heads (vass na sA A :: Γ) B ->
        generic_positive_argument_using Σ kn md heads Γ (tProd na sA sB A B)
    | gpa_let heads Γ na s b A B T :
        generic_positive_argument_using Σ kn md heads Γ (subst [b] 0 B) ->
        generic_positive_argument_using Σ kn md heads Γ (tLetIn na s b A B T)
    | gpa_reduction heads Γ t reduct :
        positivity_red Σ Γ t reduct ->
        generic_positive_argument_using Σ kn md heads Γ reduct ->
        generic_positive_argument_using Σ kn md heads Γ t
    | gpa_head heads Γ ind u args :
        In (ind, u) heads -> All (no_block_occ kn Γ) args ->
        generic_positive_argument_using Σ kn md heads Γ (tInd ind u args)
    | gpa_nested heads Γ ind u args container body nrec selected :
 declared_inductive Σ ind container body ->
 container.(ind_bodies) = [body] ->
 nested_indices_nonrecursive kn u container.(ind_params) (firstn container.(ind_npars) args) body ->
 ind.(inductive_ind) = 0 -> ind.(inductive_mind) <> kn ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 nrec <= container.(ind_npars) -> #|args| = ind_realargs body ->
 All (no_block_occ kn Γ) (skipn nrec args) -> closedn #|Γ| (tInd ind u args) ->
 lookup_env Σ selected = None -> selected <> kn ->
 All (fun h:nesting_head => selected <> h.1.(inductive_mind)) heads ->
 All (no_ind_occ selected) args ->
 All (fun cd => ∑ abstracted,
   abstracts Σ ind (mkInd selected 0) container body cd nrec abstracted *
   generic_positive_container_using Σ kn md ((mkInd selected 0,u)::heads) Γ (mkInd selected 0) u
     (nested_generic_constructor_instance u nrec args container body abstracted)) body.(ind_ctors) ->
 generic_positive_argument_using Σ kn md heads Γ (tInd ind u args)
    | gpa_up heads Γ s s' A :
        generic_positive_argument_using Σ kn md heads Γ A ->
        generic_positive_argument_using Σ kn md heads Γ (tUp s s' A)
    (** An arity lift is read through, as in [cpa_upA]. *)
    | gpa_upA heads Γ T s' f :
        generic_positive_argument_using Σ kn md heads Γ f ->
        generic_positive_argument_using Σ kn md heads Γ (tUpA T s' f)
    with generic_positive_container_using (Σ : global_env_ext) (kn : kername)
        (md : mutual_inductive_body) :
        list nesting_head -> context -> inductive -> Instance.t -> term -> Type :=
    | gpc_conclusion heads Γ marker u args :
        All (no_block_occ kn Γ) args ->
        generic_positive_container_using Σ kn md heads Γ marker u (tInd marker u args)
    | gpc_product heads Γ marker u na sA sB A B :
        generic_positive_argument_using Σ kn md heads Γ A ->
        generic_positive_container_using Σ kn md heads (vass na sA A :: Γ) marker u B ->
        generic_positive_container_using Σ kn md heads Γ marker u (tProd na sA sB A B)
    | gpc_let heads Γ marker u na s b A B T :
        generic_positive_container_using Σ kn md heads Γ marker u (subst [b] 0 B) ->
        generic_positive_container_using Σ kn md heads Γ marker u (tLetIn na s b A B T)
    | gpc_reduction heads Γ marker u t reduct :
        positivity_red Σ Γ t reduct ->
        generic_positive_container_using Σ kn md heads Γ marker u reduct ->
        generic_positive_container_using Σ kn md heads Γ marker u t.

    Inductive generic_positive_constructor_using Σ kn md i Γ : term -> Type :=
    | gpc_outer_conclusion args :
        All (no_block_occ kn Γ) args ->
        generic_positive_constructor_using Σ kn md i Γ
          (tInd (mkInd kn i) (abstract_ind_instance md) args)
    | gpc_outer_product na sA sB A B :
        generic_positive_argument_using Σ kn md [] Γ A ->
        generic_positive_constructor_using Σ kn md i (vass na sA A :: Γ) B ->
        generic_positive_constructor_using Σ kn md i Γ (tProd na sA sB A B)
    | gpc_outer_let na s b A B T :
        generic_positive_constructor_using Σ kn md i Γ (subst [b] 0 B) ->
        generic_positive_constructor_using Σ kn md i Γ (tLetIn na s b A B T).

    Theorem positive_argument_is_generic_using Σ kn md Γ t :
      positive_cstr_arg Σ kn md Γ t ->
      forall heads, generic_positive_argument_using Σ kn md heads Γ t.
    Proof.
      induction 1; intro heads.
      - now apply gpa_closed.
      - eapply gpa_recursive; try eassumption. eapply All_impl; [eassumption|intros ? []; assumption].
      - now apply gpa_let.
      - eapply gpa_product; [eassumption|apply IHX].
      - eapply gpa_reduction; [eassumption|apply IHX].
      - apply gpa_up. apply IHX.
    Qed.

    Theorem positive_constructor_is_generic_using Σ kn md i Γ t :
      positive_cstr Σ kn md i Γ t -> generic_positive_constructor_using Σ kn md i Γ t.
    Proof.
      induction 1.
      - apply gpc_outer_conclusion; try assumption. eapply All_impl; [eassumption|intros ? []; assumption].
      - now apply gpc_outer_let.
      - eapply gpc_outer_product; [now apply positive_argument_is_generic_using|assumption].
    Qed.
End GenericCertificates.

(** The recursion/positivity rules are shared. Only evidence for abstraction
    differs: the production reader uses typed comparison at the declaration's
    abstract universes; the older structural compiler uses reduction. *)
Definition generic_reduction_abstraction
 (Σ : global_env_ext) ind marker container body cd nrec abstracted :=
 abstract_nested_constructor Σ ind marker (abstract_ind_instance container) nrec
   (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params))
   (nested_constructor_source ind.(inductive_mind) container body cd) abstracted.
Definition generic_comparison_abstraction {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) ind marker container body cd nrec abstracted :=
 comparison_abstract_nested_constructor (convSpec0 typing)
   (Σ.1, container.(ind_universes)) ind marker (abstract_ind_instance container) nrec
   (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
   (smash_context [] container.(ind_params))
   (nested_constructor_source ind.(inductive_mind) container body cd) abstracted.
Definition generic_positive_argument :=
 generic_positive_argument_using generic_reduction_abstraction.
Definition generic_positive_container :=
 generic_positive_container_using generic_reduction_abstraction.
Definition generic_positive_constructor :=
 generic_positive_constructor_using generic_reduction_abstraction.
Definition typed_generic_positive_argument {cf : checker_flags} {gc : GuardChecker} :=
 generic_positive_argument_using generic_comparison_abstraction.
Definition typed_generic_positive_container {cf : checker_flags} {gc : GuardChecker} :=
 generic_positive_container_using generic_comparison_abstraction.
Definition typed_generic_positive_constructor {cf : checker_flags} {gc : GuardChecker} :=
 generic_positive_constructor_using generic_comparison_abstraction.
Definition positive_argument_is_generic :=
 positive_argument_is_generic_using generic_reduction_abstraction.
Definition positive_constructor_is_generic :=
 positive_constructor_is_generic_using generic_reduction_abstraction.
