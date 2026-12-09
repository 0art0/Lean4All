(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.TemplatePCUIC.PCUICToTemplate.
Require MetaRocq.TemplatePCUIC.PCUICToTemplateOccurrence MetaRocq.SafeChecker.TemplateNestedPositivityChecker.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.

(* ---- run 212: merged from NestedFreshMarkers.v ---- *)
Module NestedFreshMarkers.
(** Construct fresh symbolic names for recursive specialization. Template
    erasure is used only to reuse a syntactic occurrence bound; no term or
    SProp proof body is evaluated. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.TemplatePCUIC.PCUICToTemplate MetaRocq.TemplatePCUIC.PCUICToTemplateOccurrence.
Import MetaRocq.SafeChecker.TemplateNestedPositivityChecker.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint specialization_module n :=
 match n with 0 => MPfile [] | S n => MPdot (specialization_module n) "nested" end.
Lemma specialization_module_depth n : nested_module_depth (specialization_module n) = n.
Proof. induction n; cbn; congruence. Qed.
Definition specialization_term_bound t := nested_term_bound (trans t).
Lemma specialization_term_fresh name t : specialization_term_bound t < nested_name_depth name -> no_ind_occ name t.
Proof. intro smaller. rw -no_ind_occ_trans. now apply nested_term_bound_fresh. Qed.
Lemma specialization_lookup_fresh declarations name :
 nested_list_bound (fun d : kername * global_decl => nested_name_depth d.1) declarations < nested_name_depth name ->
 lookup_global declarations name = None.
Proof.
 induction declarations as [|[key decl] rest IH]; cbn [lookup_global fst snd]; intro smaller; [reflexivity|].
 destruct (eqb_spec name key); [subst; cbn [nested_list_bound fold_right fst] in smaller; lia|].
 apply IH. change (nested_name_depth key + nested_list_bound (fun d : kername * global_decl => nested_name_depth d.1) rest < nested_name_depth name) in smaller. lia.
Qed.
Record specialization_marker_fresh (Σ : global_env) owner (heads : list nesting_head) args sources marker := {
 smf_lookup : lookup_env Σ marker.(inductive_mind) = None;
 smf_owner : marker.(inductive_mind) <> owner;
 smf_index : marker.(inductive_ind) = 0;
 smf_heads : All (fun h => marker.(inductive_mind) <> h.1.(inductive_mind)) heads;
 smf_arguments : All (no_ind_occ marker.(inductive_mind)) args;
 smf_sources : All (no_ind_occ marker.(inductive_mind)) sources
}.
Definition specialization_marker_bound (Σ : global_env) owner (heads : list nesting_head) args sources :=
 (nested_name_depth owner +
 nested_list_bound (fun d : kername * global_decl => nested_name_depth d.1) Σ.(declarations) +
 nested_list_bound (fun h : nesting_head => nested_name_depth h.1.(inductive_mind)) heads +
 nested_list_bound specialization_term_bound args + nested_list_bound specialization_term_bound sources)%nat.
Definition specialization_marker Σ owner heads args sources :=
 mkInd (specialization_module (S (specialization_marker_bound Σ owner heads args sources)), "specialized") 0.
Theorem specialization_marker_correct Σ owner heads args sources :
 specialization_marker_fresh Σ owner heads args sources (specialization_marker Σ owner heads args sources).
Proof.
 assert (deep : nested_name_depth (specialization_marker Σ owner heads args sources).(inductive_mind) =
 S (specialization_marker_bound Σ owner heads args sources)).
 { unfold specialization_marker, nested_name_depth. cbn. now rw specialization_module_depth. }
 constructor.
 - apply specialization_lookup_fresh. rw deep. unfold specialization_marker_bound. lia.
 - intro same. rw same in deep. unfold specialization_marker_bound in deep. lia.
 - reflexivity.
 - apply In_All. intros h member same.
   pose proof (nested_list_bound_member (fun h : nesting_head => nested_name_depth h.1.(inductive_mind)) heads h member).
   rw same in deep. unfold specialization_marker_bound in deep. lia.
 - apply In_All. intros t member. apply specialization_term_fresh.
   pose proof (nested_list_bound_member specialization_term_bound args t member).
   rw deep. unfold specialization_marker_bound. lia.
 - apply In_All. intros t member. apply specialization_term_fresh.
   pose proof (nested_list_bound_member specialization_term_bound sources t member).
   rw deep. unfold specialization_marker_bound. lia.
Qed.
End NestedFreshMarkers.

(* ---- run 212: host file NestedPositivityExpansion.v ---- *)
(** Expand every explicit nested rule in a production certificate. Recursion
    follows the certificate, including constructor subcertificates returned by
    its fresh-marker function. No checker execution, fuel, accessibility, or
    choice assumption is used. This is an opening tree, not yet a mutual block:
    captures, residual active names in closed fields, and copy indices still
    need to be translated. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICNestedPositivity PCUICWeakeningEnvTyp.
Import NestedPositivityExpansion.NestedFreshMarkers.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Inductive nested_expanded_field :=
| nef_closed (t : term)
| nef_recursive (i : nat) (args : list term)
| nef_active (ind : inductive) (u : Instance.t) (args : list term)
| nef_product (na : aname) (sA sB : sort) (A : term) (B : nested_expanded_field)
| nef_open (ind : inductive) (u : Instance.t) (args : list term)
    (marker : inductive) (constructors : list nested_expanded_constructor)
| nef_up (s s' : sort) (A : nested_expanded_field)
| nef_upA (T : term) (s' : sort) (A : nested_expanded_field)
with nested_expanded_constructor :=
| nec_result (args : list term)
| nec_field (na : aname) (sA sB : sort) (A : nested_expanded_field) (B : nested_expanded_constructor).

Section Expansion.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Inductive nested_field_expansion : list nesting_head -> context -> term -> nested_expanded_field -> Type :=
| nfe_closed heads Γ t : no_block_occ owner Γ t -> nested_field_expansion heads Γ t (nef_closed t)
| nfe_recursive heads Γ i args body :
 nth_error md.(ind_bodies) i = Some body -> #|args| = ind_realargs body -> All (no_block_occ owner Γ) args ->
 nested_field_expansion heads Γ (tInd (mkInd owner i) (abstract_ind_instance md) args) (nef_recursive i args)
| nfe_active heads Γ ind u args : In (ind,u) heads -> All (no_block_occ owner Γ) args ->
 nested_field_expansion heads Γ (tInd ind u args) (nef_active ind u args)
| nfe_product heads Γ na sA sB A B selected : no_block_occ owner Γ A ->
 nested_field_expansion heads (vass na sA A :: Γ) B selected ->
 nested_field_expansion heads Γ (tProd na sA sB A B) (nef_product na sA sB A selected)
| nfe_let heads Γ na s b A B T selected : nested_field_expansion heads Γ (subst [b] 0 B) selected ->
 nested_field_expansion heads Γ (tLetIn na s b A B T) selected
| nfe_reduction heads Γ t reduct selected : positivity_red Σ Γ t reduct ->
 nested_field_expansion heads Γ reduct selected -> nested_field_expansion heads Γ t selected
| nfe_open heads Γ ind u args container body nrec marker children :
 declared_inductive Σ ind container body -> container.(ind_bodies) = [body] ->
 nested_indices_nonrecursive owner u container.(ind_params) (firstn container.(ind_npars) args) body ->
 ind.(inductive_ind) = 0 -> ind.(inductive_mind) <> owner ->
 container.(ind_npars) = context_assumptions container.(ind_params) -> nrec <= container.(ind_npars) ->
 #|args| = ind_realargs body -> All (no_block_occ owner Γ) (skipn nrec args) ->
 closedn #|Γ| (tInd ind u args) ->
 nested_capture_free Σ Γ (tInd ind u args) ->
 specialization_marker_fresh Σ.1 owner heads args
   (map (nested_constructor_source ind.(inductive_mind) container body) body.(ind_ctors)) marker ->
 All2 (fun cd child => ∑ abstracted,
    comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
      (abstract_ind_instance container) nrec
      (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
      (smash_context [] container.(ind_params))
      (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
    nested_container_expansion ((marker,u)::heads) (Γ ,,, nested_open_context u container nrec args) marker u
      (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted) child)
    body.(ind_ctors) children ->
 nested_field_expansion heads Γ (tInd ind u args) (nef_open ind u args marker children)
| nfe_up heads Γ s s' A selected : nested_field_expansion heads Γ A selected ->
 nested_field_expansion heads Γ (tUp s s' A) (nef_up s s' selected)
| nfe_upA heads Γ T s' f selected : nested_field_expansion heads Γ f selected ->
 nested_field_expansion heads Γ (tUpA T s' f) (nef_upA T s' selected)
with nested_container_expansion : list nesting_head -> context -> inductive -> Instance.t -> term -> nested_expanded_constructor -> Type :=
| nce_result heads Γ marker u args : All (no_block_occ owner Γ) args ->
 nested_container_expansion heads Γ marker u (tInd marker u args) (nec_result args)
| nce_field heads Γ marker u na sA sB A B field rest :
 nested_field_expansion heads Γ A field ->
 nested_container_expansion heads (vass na sA A :: Γ) marker u B rest ->
 nested_container_expansion heads Γ marker u (tProd na sA sB A B) (nec_field na sA sB field rest)
| nce_let heads Γ marker u na s b A B T selected :
 nested_container_expansion heads Γ marker u (subst [b] 0 B) selected ->
 nested_container_expansion heads Γ marker u (tLetIn na s b A B T) selected
| nce_reduction heads Γ marker u t reduct selected : positivity_red Σ Γ t reduct ->
 nested_container_expansion heads Γ marker u reduct selected ->
 nested_container_expansion heads Γ marker u t selected.

Fixpoint nested_expand_argument heads Γ t
 (positive : comparison_positive_argument (convSpec0 typing) Σ owner md heads Γ t) {struct positive} :
 ∑ selected, nested_field_expansion heads Γ t selected
with nested_expand_container heads Γ marker u t
 (positive : comparison_positive_container (convSpec0 typing) Σ owner md heads Γ marker u t) {struct positive} :
 ∑ selected, nested_container_expansion heads Γ marker u t selected.
Proof.
 - destruct positive as [heads Γ t absent | heads Γ args ind body count absent current |
     heads Γ na sA sB A B absent codomain | heads Γ na s b A B T rest |
     heads Γ t reduct reduced rest | heads Γ ind u args active absent |
     heads Γ ind u args container body nrec declared single independent zero foreign parameters prefix count absent closed capture_free constructors |
     heads Γ s s' A rest | heads Γ T s' f rest].
   + exists (nef_closed t). now constructor.
   + destruct current as [same found]. destruct ind as [name i]; cbn in same,found. subst name.
     exists (nef_recursive i args). eapply nfe_recursive; [eassumption|eassumption|]. exact (All_impl absent (fun _ h => unbox h)).
   + destruct (nested_expand_argument _ _ _ codomain) as [selected checked].
     exists (nef_product na sA sB A selected). now constructor.
   + destruct (nested_expand_argument _ _ _ rest) as [selected checked]. exists selected. now apply nfe_let.
   + destruct (nested_expand_argument _ _ _ rest) as [selected checked]. exists selected. eapply nfe_reduction; eassumption.
   + exists (nef_active ind u args). constructor; [assumption|]. exact (All_impl absent (fun _ h => unbox h)).
   + pose (sources := map (nested_constructor_source ind.(inductive_mind) container body) body.(ind_ctors)).
     pose (marker := specialization_marker Σ.1 owner heads args sources).
     pose proof (specialization_marker_correct Σ.1 owner heads args sources) as fresh.
     change (specialization_marker_fresh Σ.1 owner heads args sources marker) in fresh.
     destruct fresh as [missing different index head_fresh args_fresh sources_fresh].
     pose proof (All_map_inv _ _ _ sources_fresh) as original_sources.
     specialize (constructors marker missing different index (All_impl head_fresh (fun _ h => box h))
       (All_impl args_fresh (fun _ h => box h)) (All_impl original_sources (fun _ h => box h))).
     assert (expanded : ∑ children, All2 (fun cd child => ∑ abstracted,
       comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
        (abstract_ind_instance container) nrec
        (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
        (smash_context [] container.(ind_params))
        (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
       nested_container_expansion ((marker,u)::heads) (Γ ,,, nested_open_context u container nrec args) marker u
        (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted) child) body.(ind_ctors) children).
     { revert constructors. generalize body.(ind_ctors). fix fields 2. intros cds checked.
       destruct checked as [|cd cds payload rest].
       - exists []. constructor.
       - destruct payload as [abstracted [abstraction positive]].
         destruct (nested_expand_container _ _ _ _ _ positive) as [child evidence].
         destruct (fields cds rest) as [children tail]. exists (child::children). constructor; [|exact tail].
         exists abstracted. split; assumption. }
     destruct expanded as [children checked]. exists (nef_open ind u args marker children).
     eapply nfe_open; try eassumption; try exact (All_impl absent (fun _ h => unbox h)). constructor; assumption.
   + destruct (nested_expand_argument _ _ _ rest) as [selected checked]. exists (nef_up s s' selected). now apply nfe_up.
   + destruct (nested_expand_argument _ _ _ rest) as [selected checked]. exists (nef_upA T s' selected). now apply nfe_upA.
 - destruct positive as [heads Γ marker u args absent |
     heads Γ marker u na sA sB A B domain codomain | heads Γ marker u na s b A B T rest |
     heads Γ marker u t reduct reduced rest].
   + exists (nec_result args). constructor. exact (All_impl absent (fun _ h => unbox h)).
   + destruct (nested_expand_argument _ _ _ domain) as [field field_ok].
     destruct (nested_expand_container _ _ _ _ _ codomain) as [rest rest_ok].
     exists (nec_field na sA sB field rest). now constructor.
   + destruct (nested_expand_container _ _ _ _ _ rest) as [selected checked]. exists selected. now apply nce_let.
   + destruct (nested_expand_container _ _ _ _ _ rest) as [selected checked]. exists selected. eapply nce_reduction; eassumption.
Defined.

Theorem nested_expand_constructor result Γ t :
 comparison_positive_constructor (convSpec0 typing) Σ owner md result Γ t ->
 ∑ selected, nested_container_expansion [] Γ (mkInd owner result) (abstract_ind_instance md) t selected.
Proof.
 induction 1.
 - exists (nec_result args). constructor. eapply All_impl; [eassumption|intros ? []; assumption].
 - destruct (nested_expand_argument _ _ _ c) as [field field_ok].
   destruct IHX as [rest rest_ok]. exists (nec_field na sA sB field rest). now constructor.
 - destruct IHX as [rest rest_ok]. exists rest. now apply nce_let.
Defined.
Theorem nested_expand_checked_block : on_inductive (lift_typing typing) Σ owner md ->
 Alli (fun result body => All (fun cd => ∑ selected,
  nested_container_expansion [] [] (mkInd owner result) (abstract_ind_instance md) cd.(cstr_type) selected)
  body.(ind_ctors)) 0 md.(ind_bodies).
Proof.
 intro checked. eapply Alli_impl; [exact (comparison_positivity_constructors Σ owner md checked)|].
 intros result body positive. eapply All_impl; [exact positive|].
 intros cd valid. now apply nested_expand_constructor.
Defined.
End Expansion.
