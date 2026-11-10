(* Distributed under the terms of the MIT license. *)
(** Constructor semantics of the binary literal carrier. The expansion is
    a mathematical interpretation, not an implementation of literal inference
    or evaluation: executable checking must retain the binary payload. *)
From Stdlib Require Import NArith ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatLit NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICNatRegistration PCUICNatLiteralView PCUICNatLiteralSyntax PCUICConversionBoundary
 PCUICUnivSubst PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.

Local Arguments literal_body {kind key md} _.
Local Arguments literal_zero {kind key md} _.
Local Arguments literal_next {kind key md} _.
Local Arguments literal_bodies {kind key md} _.
Local Arguments literal_header {kind key md} _.
Local Arguments literal_constructors {kind key md} _.
Local Arguments literal_zero_empty {kind key md} _.
Local Arguments literal_next_view {kind key md} _.
Local Arguments literal_field {key c} _.
Local Arguments literal_field_arguments {key c} _.
Local Arguments literal_field_body {key c} _.
Local Arguments literal_field_indices {key c} _.
Local Arguments literal_field_self {key c} _.

Local Arguments literal_rule_body {key md} _.
Local Arguments literal_rule_zero {key md} _.
Local Arguments literal_rule_next {key md} _.
Local Arguments literal_rule_header {key md} _.
Local Arguments literal_rule_constructors {key md} _.
Local Arguments literal_rule_zero_empty {key md} _.
Local Arguments literal_rule_next_view {key md} _.
Local Arguments literal_rule_body_lookup {key md} _.

Lemma literal_self_instance key A (view : literal_self_view key A) u :
 literal_self_view key (subst_instance u A).
Proof. induction view;cbn;constructor;assumption. Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma literal_empty_instance univs :
 LiteralMetadata.universe_free univs -> consistent_instance_ext Σ univs [].
Proof.
 destruct univs as [|[ns cs]];cbn [LiteralMetadata.universe_free];intros free;
   [reflexivity|].
 destruct free as [names empty]. unfold consistent_instance_ext,consistent_instance.
 split;[reflexivity|]. split;[now rw names|].
 intros v hv c hc. apply In_subst_instance_cstrs in hc as [c' [_ old]].
 exfalso;exact (empty _ old).
Qed.

Lemma literal_rule_declared_body key md (view : literal_nat_rule_view key md) :
 lookup_env Σ.1 key = Some (InductiveDecl md) ->
 declared_inductive Σ (mkInd key 0) md view.(literal_rule_body).
Proof.
 intros found. split.
 - apply declared_minductive_from_gen. exact found.
 - cbn [inductive_ind]. exact view.(literal_rule_body_lookup).
Qed.

Lemma literal_rule_declared_zero key md (view : literal_nat_rule_view key md) :
 lookup_env Σ.1 key = Some (InductiveDecl md) ->
 declared_constructor Σ (mkInd key 0,0) md view.(literal_rule_body) view.(literal_rule_zero).
Proof.
 intros found. split;[exact (literal_rule_declared_body _ _ view found)|].
 cbn [snd]. rw view.(literal_rule_constructors). reflexivity.
Qed.

Lemma literal_rule_declared_next key md (view : literal_nat_rule_view key md) :
 lookup_env Σ.1 key = Some (InductiveDecl md) ->
 declared_constructor Σ (mkInd key 0,1) md view.(literal_rule_body) view.(literal_rule_next).
Proof.
 intros found. split;[exact (literal_rule_declared_body _ _ view found)|].
 cbn [snd]. rw view.(literal_rule_constructors). reflexivity.
Qed.

Lemma literal_declared_body kind key md (view : literal_block_view kind key md) :
 lookup_env Σ.1 key = Some (InductiveDecl md) ->
 declared_inductive Σ (mkInd key 0) md view.(literal_body).
Proof.
 intros found. split.
 - apply declared_minductive_from_gen. exact found.
 - cbn [inductive_ind]. rw view.(literal_bodies). reflexivity.
Qed.

Lemma literal_declared_zero kind key md (view : literal_block_view kind key md) :
 lookup_env Σ.1 key = Some (InductiveDecl md) ->
 declared_constructor Σ (mkInd key 0,0) md view.(literal_body) view.(literal_zero).
Proof.
 intros found. split;[exact (literal_declared_body _ _ _ view found)|].
 cbn [snd]. rw view.(literal_constructors). reflexivity.
Qed.

Lemma literal_declared_next kind key md (view : literal_block_view kind key md) :
 lookup_env Σ.1 key = Some (InductiveDecl md) ->
 declared_constructor Σ (mkInd key 0,1) md view.(literal_body) view.(literal_next).
Proof.
 intros found. split;[exact (literal_declared_body _ _ _ view found)|].
 cbn [snd]. rw view.(literal_constructors). reflexivity.
Qed.

Lemma literal_successor_walk Γ key md body ctor
 (field : literal_constructor_view key ctor) t :
 md.(ind_params) = [] -> wf_local Σ Γ ->
 declared_constructor Σ (mkInd key 0,1) md body ctor ->
 consistent_instance_ext Σ md.(ind_universes) [] ->
 typing Σ Γ t (literal_nat_type key) ->
 ctx_inst (typing Σ) Γ [t] (List.rev (cstr_telescope (mkInd key 0) md ctor [])).
Proof.
 intros params local declared instance typed.
 destruct field as [d args no_body indices self].
 destruct d as [na bo A sd];cbn in no_body,self,args;subst bo.
 pose proof (conv_boundary_cstr_telescope (wfΣ := wfΣ) local declared instance) as fields.
 unfold cstr_telescope in fields |- *. rw params args in fields |- *.
 change (wf_local Σ (Γ ,, vass na sd@[[]] A@[[]])) in fields.
 destruct (All_local_env_tip fields).2 as [_ [s [sorted _]]].
 change (ctx_inst (typing Σ) Γ [t] [vass na sd@[[]] A@[[]]]).
 apply ctx_inst_ass;[|constructor].
 exact (literal_self_argument Γ key _ (literal_self_instance key A self []) _ t sorted typed).
Qed.

Lemma literal_rule_type_typing Γ key md (view : literal_nat_rule_view key md) :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_nat_type key) (tSort Sort.type1).
Proof.
 intros local found. pose proof view.(literal_rule_header) as header.
 destruct header as [_ [_ [params [free [_ [indices [sort rest]]]]]]].
 pose proof (literal_rule_declared_body _ _ view found) as declared.
 change (typing Σ Γ (tInd (mkInd key 0) [] []) (tSort Sort.type1)).
 replace Sort.type1 with (subst_instance [] view.(literal_rule_body).(ind_sort)) by (rw sort;apply closedu_subst_instance_univ;reflexivity).
 eapply type_Ind;[exact local|exact declared|now apply literal_empty_instance|].
 unfold ind_telescope. rw params indices. constructor.
Qed.

Lemma literal_rule_zero_typing Γ key md (view : literal_nat_rule_view key md) :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_nat_zero key) (literal_nat_type key).
Proof.
 intros local found. pose proof view.(literal_rule_header) as header.
 destruct header as [_ [_ [params [free rest]]]].
 destruct view.(literal_rule_zero_empty) as [args indices].
 pose proof (literal_rule_declared_zero _ _ view found) as declared.
 change (typing Σ Γ (tConstruct (mkInd key 0) 0 [] []) (literal_nat_type key)).
 replace (literal_nat_type key) with
   (cstr_node_type (mkInd key 0) md view.(literal_rule_zero) [] []) by
   (unfold cstr_node_type,cstr_node_indices,literal_nat_type;rw params indices;reflexivity).
 eapply type_Construct;[exact local|exact declared|now apply literal_empty_instance|].
 unfold cstr_telescope. rw params args. constructor.
Qed.

Lemma literal_rule_next_typing Γ key md (view : literal_nat_rule_view key md) t :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ t (literal_nat_type key) ->
 typing Σ Γ (literal_nat_next key t) (literal_nat_type key).
Proof.
 intros local found typed. pose proof view.(literal_rule_header) as header.
 destruct header as [_ [_ [params [free rest]]]].
 pose proof (literal_rule_declared_next _ _ view found) as declared.
 pose proof view.(literal_rule_next_view) as field.
 change (literal_constructor_view key view.(literal_rule_next)) in field.
 change (typing Σ Γ (tConstruct (mkInd key 0) 1 [] [t]) (literal_nat_type key)).
 replace (literal_nat_type key) with
   (cstr_node_type (mkInd key 0) md view.(literal_rule_next) [] [t]) by
   (unfold cstr_node_type,cstr_node_indices,literal_nat_type;
    rw params field.(literal_field_indices);reflexivity).
 eapply type_Construct;[exact local|exact declared|now apply literal_empty_instance|].
 exact (literal_successor_walk _ _ _ _ _ field t params local declared
   (literal_empty_instance _ free) typed).
Qed.

Lemma literal_rule_view_typing Γ key md (view : literal_nat_rule_view key md) value :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (nat_literal_view (mkInd key 0) value) (literal_nat_type key).
Proof.
 intros local found. unfold nat_literal_view.
 destruct (NatLit.pred_view value) as [previous|].
 - eapply literal_rule_next_typing with (view := view);[exact local|exact found|].
   eapply type_Nat with (view := view);eassumption.
 - eapply literal_rule_zero_typing with (view := view); eassumption.
Qed.

Lemma literal_rule_conversion Γ key md (view : literal_nat_rule_view key md) value :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 convSpec0 typing Σ Γ (tNat (mkInd key 0) value)
   (nat_literal_view (mkInd key 0) value) (literal_nat_type key).
Proof.
 intros local found. apply conv_nat_view.
 - eapply type_Nat with (view := view); eassumption.
 - eapply literal_rule_view_typing with (view := view); eassumption.
Qed.

Theorem literal_rule_expansion_typing Γ key md (view : literal_nat_rule_view key md) n :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_nat_expansion key n) (literal_nat_type key).
Proof.
 intros local found. induction n;cbn [literal_nat_expansion].
 - exact (literal_rule_zero_typing _ _ _ view local found).
 - exact (literal_rule_next_typing _ _ _ view _ local found IHn).
Qed.

Theorem literal_rule_denotation_typing Γ key md (view : literal_nat_rule_view key md) value :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_denotation key value) (literal_nat_type key).
Proof. apply literal_rule_expansion_typing;exact view. Qed.


(** Compatibility with the stricter completed registration format. *)
Lemma literal_nat_type_typing Γ key md (view : literal_block_view LiteralNat key md) :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_nat_type key) (tSort Sort.type1).
Proof. intros; eapply literal_rule_type_typing with
 (view := literal_nat_rule_view_of_block _ _ view); eauto. Qed.

Lemma literal_nat_zero_typing Γ key md (view : literal_block_view LiteralNat key md) :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_nat_zero key) (literal_nat_type key).
Proof. intros; eapply literal_rule_zero_typing with
 (view := literal_nat_rule_view_of_block _ _ view); eauto. Qed.

Lemma literal_nat_next_typing Γ key md (view : literal_block_view LiteralNat key md) t :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ t (literal_nat_type key) ->
 typing Σ Γ (literal_nat_next key t) (literal_nat_type key).
Proof. intros; eapply literal_rule_next_typing with
 (view := literal_nat_rule_view_of_block _ _ view); eauto. Qed.

Theorem literal_nat_expansion_typing Γ key md (view : literal_block_view LiteralNat key md) n :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_nat_expansion key n) (literal_nat_type key).
Proof. intros; eapply literal_rule_expansion_typing with
 (view := literal_nat_rule_view_of_block _ _ view); eauto. Qed.

Theorem literal_denotation_typing Γ key md (view : literal_block_view LiteralNat key md) value :
 wf_local Σ Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
 typing Σ Γ (literal_denotation key value) (literal_nat_type key).
Proof. intros; eapply literal_rule_denotation_typing with
 (view := literal_nat_rule_view_of_block _ _ view); eauto. Qed.

Theorem registered_literal_denotation_typing Γ requests key value :
 literal_registry_view Σ.1 requests -> requested requests LiteralNat = Some key ->
 wf_local Σ Γ -> ∥ typing Σ Γ (literal_denotation key value) (literal_nat_type key) ∥.
Proof.
 intros registry selected local.
 destruct (registry LiteralNat key selected) as [[md [found view]]].
 constructor. exact (literal_denotation_typing _ _ _ view value local found).
Qed.
End Typing.


(** The unchanged value remains typed after exposing one constructor,
    including when its typing ended in conversion, raising or lowering. *)
Lemma literal_view_preserves_typing
 {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} :
 forall Σ Γ t A, typing Σ Γ t A -> wf Σ ->
 match t return Type with
 | tNat ind value => typing Σ Γ (nat_literal_view ind value) A
 | _ => unit
 end.
Proof.
 fix recurse 5. intros Σ Γ t A typed. destruct typed; intros wf_environment;
 cbn; try exact tt.
 all: try (destruct t; try exact tt).
 all: try match goal with
 | old : typing ?E ?G (tNat ?ind ?value) ?A |- _ =>
   pose proof (recurse E G (tNat ind value) A old wf_environment) as previous;
   cbn in previous
 end.
 all: try (first [eapply type_Conv; eassumption
            |eapply type_Raise; eassumption
            |eapply type_Lower; eassumption]).
 eapply literal_rule_view_typing with (view := view) (wfΣ := wf_environment);eassumption.
Qed.

Lemma literal_native_view_typing
 {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {Γ ind value A} :
 wf Σ -> typing Σ Γ (tNat ind value) A -> typing Σ Γ (nat_literal_view ind value) A.
Proof. intros environment typed; exact (literal_view_preserves_typing _ _ _ _ typed environment). Qed.
