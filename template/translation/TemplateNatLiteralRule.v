(* Distributed under the terms of the MIT license. *)
(** The literal typing rule validates member zero, including after a harmless
    extension of its mutual block. Registration itself stays singleton-only. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatLiteralShape PCUICNatRegistration.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate
 PCUICNatRegistrationBridge PCUICNatLiteralViewBridge.
From Stdlib Require Import ssreflect ssrbool Lia.

Definition template_literal_successor_atb self (c : TE.constructor_body) :=
 LiteralMetadata.nilb c.(TE.cstr_indices) &&
 match c.(TE.cstr_args) with
 | [d] => match d.(TemplateBasicAst.decl_body),d.(TemplateBasicAst.decl_type) with
   | None,T.tRel n => Nat.eqb n self
   | _,_ => false end
 | _ => false end.
Definition template_nat_rule_shapeb (md : TE.mutual_inductive_body) :=
 match md.(TE.ind_bodies) with
 | b :: rest => template_literal_headerb md b &&
   match b.(TE.ind_ctors) with
   | [zero;next] => template_literal_nullaryb zero &&
     template_literal_successor_atb (length rest) next
   | _ => false end
 | [] => false end.

Lemma literal_abstract_application_not_rel_count key count f a args n :
 abstract_inductive_block key count 0 [] (T.mkApps f (a :: args)) <> T.tRel n.
Proof.
 destruct f;cbn [T.mkApps abstract_inductive_block];
 try apply literal_mkApps_nonempty_not_rel.
 rw map_app. apply literal_mkApps_not_rel. intros bad.
 apply List.app_eq_nil in bad;destruct bad as [_ bad];discriminate bad.
Qed.
Lemma literal_self_view_recover_count key tail A :
 literal_self_no_arity_lift A = true ->
 abstract_inductive_block key (S tail) 0 [] (trans A) = T.tRel tail ->
 literal_self_view key A.
Proof.
 induction A;cbn [trans map abstract_inductive_block T.mkApps literal_self_no_arity_lift];intros guarded erased;
 try discriminate erased; try discriminate guarded.
 - exfalso;injection erased;lia.
 - apply literal_self_up;exact (IHA guarded erased).
 - exfalso;eapply literal_abstract_application_not_rel_count;exact erased.
 - destruct args as [|a args];cbn [map T.mkApps abstract_inductive_block] in erased.
   + destruct ind as [mind index];cbn [inductive_mind inductive_ind] in erased.
     destruct (eqb mind key) eqn:same;[apply eqb_eq in same;subst mind|cbn in erased;discriminate].
     try rw eqb_refl in erased.
     destruct (index <? S tail) eqn:range;cbn in erased;[|discriminate].
     destruct (eqb ui []) eqn:instance;[apply eqb_eq in instance;subst ui|discriminate].
     injection erased as position. apply Nat.ltb_lt in range.
     assert (index = 0) by lia;subst index;constructor.
   + destruct ((inductive_mind ind == key) && (inductive_ind ind <? S tail) && (ui == []));discriminate.
 - destruct args as [|a args];cbn [map T.mkApps abstract_inductive_block] in erased;discriminate.
 - destruct prim as [kind model];destruct model;cbn [trans_prim abstract_inductive_block] in erased;discriminate.
Qed.
Lemma literal_successor_at_recover key tail c
 (guarded : forall d, c.(PE.cstr_args) = [d] -> d.(BasicAst.decl_body) = None ->
   literal_self_no_arity_lift d.(BasicAst.decl_type) = true) :
 template_literal_successor_atb tail (trans_constructor_body key (S tail) 0 [] c) = true ->
 literal_constructor_view key c.
Proof.
 unfold template_literal_successor_atb;intros valid.
 apply Bool.andb_true_iff in valid;destruct valid as [indices valid].
 unfold trans_constructor_body in indices;cbn [TE.cstr_indices] in indices.
 rw literal_nilb_map in indices;apply LiteralMetadata.nilb_spec in indices.
 unfold trans_constructor_body in valid;cbn [TE.cstr_args] in valid.
 unfold abstract_block_context,trans_local in valid.
 destruct c.(PE.cstr_args) as [|d rest] eqn:args;cbn in valid;[discriminate|].
 destruct rest as [|d' rest];cbn in valid;[|discriminate].
 destruct d.(BasicAst.decl_body) as [term|] eqn:body;cbn in valid;[discriminate|].
 assert (self : abstract_inductive_block key (S tail) 0 [] (trans d.(BasicAst.decl_type)) = T.tRel tail).
 { change (match abstract_inductive_block key (S tail) 0 [] (trans d.(BasicAst.decl_type)) with
     | T.tRel n => Nat.eqb n tail | _ => false end = true) in valid.
   destruct (abstract_inductive_block key (S tail) 0 [] (trans d.(BasicAst.decl_type)));try discriminate.
   apply Nat.eqb_eq in valid;now subst. }
 refine {| literal_field := d;literal_field_arguments := args;literal_field_body := body;
   literal_field_indices := indices;literal_field_self := literal_self_view_recover_count key tail _ (guarded d eq_refl body) self |}.
Qed.

Lemma literal_rule_view_recover key md raw (guarded : literal_recovery_guard key md) :
 trans_minductive_body key md = Some raw -> template_nat_rule_shapeb raw = true ->
 literal_nat_rule_view key md.
Proof.
 intros erased valid;pose proof erased as saved.
 unfold trans_minductive_body in erased.
 destruct md.(PE.ind_bodies) as [|b rest] eqn:bodies.
 - cbn [map map_option_out option_map] in erased;injection erased as <-;discriminate valid.
 - cbn [map length] in erased.
   destruct (trans_one_ind_body key (S (length rest)) (length md.(PE.ind_params))
     (Instance.of_level_instance (abstract_instance md.(PE.ind_universes))) b) as [rb|] eqn:body;
     cbn [map_option_out option_map] in erased;[|discriminate].
   match type of erased with context [map_option_out ?xs] =>
     destruct (map_option_out xs) as [rbs|] eqn:tail end;
     cbn [option_map] in erased;[|discriminate].
   assert (count : length rest = length rbs).
   { pose proof (map_option_out_length _ _ tail) as count;now rw length_map in count. }
   injection erased as <-;pose proof body as saved_body.
   unfold trans_one_ind_body in body;destruct b.(PE.ind_kelim) as [kelim|] eqn:ready;[|discriminate].
   cbn [option_map] in body;injection body as <-.
   cbn [template_nat_rule_shapeb TE.ind_bodies TE.ind_ctors] in valid.
   apply Bool.andb_true_iff in valid;destruct valid as [header ctors].
   apply template_literal_header_spec in header.
   assert (source : PCUICLiteralRegistration.header md b).
   { eapply literal_header_recover;[exact saved|exact saved_body|exact header]. }
   pose proof source as saved_header.
   destruct source as (finite & npars & params & univs & variance & indices & sorted & relevant & complete & projs).
   pose proof (literal_abstract_instance_empty _ univs) as instance.
   rw params instance -count in ctors;cbn [length] in ctors.
   destruct b.(PE.ind_ctors) as [|zero xs] eqn:constructors;cbn [map] in ctors;[discriminate|].
   destruct xs as [|next xs];cbn [map] in ctors;[discriminate|].
   destruct xs as [|extra xs];cbn [map] in ctors;[|discriminate].
   apply Bool.andb_true_iff in ctors;destruct ctors as [zero_shape next_shape].
   rw literal_nullary_test in zero_shape;apply PCUICLiteralRegistration.nullary_spec in zero_shape.
   assert (next_guard : forall d, next.(PE.cstr_args) = [d] -> d.(BasicAst.decl_body) = None ->
     literal_self_no_arity_lift d.(BasicAst.decl_type) = true).
   { intros d args no_body. apply (guarded b next); try assumption.
     - now rewrite bodies.
     - now rewrite constructors. }
   refine {| literal_rule_body := b;literal_rule_zero := zero;literal_rule_next := next;
     literal_rule_body_lookup := _;literal_rule_header := saved_header;
     literal_rule_constructors := constructors;literal_rule_zero_empty := zero_shape;
     literal_rule_next_view := literal_successor_at_recover key (length rest) next next_guard next_shape |}.
   rw bodies;reflexivity.
Qed.

Lemma literal_self_view_erases_count key tail A (view : literal_self_view key A) :
 abstract_inductive_block key (S tail) 0 [] (trans A) = T.tRel tail.
Proof.
 induction view;[|exact IHview].
 change (abstract_inductive_block key (S tail) 0 [] (T.tInd (mkInd key 0) []) = T.tRel tail).
 cbn [abstract_inductive_block inductive_mind inductive_ind].
 assert (range : (0 <? S tail) = true) by (apply Nat.ltb_lt;lia).
 rw !eqb_refl range;cbn. f_equal;lia.
Qed.
Lemma literal_field_erases_count key tail c (view : literal_constructor_view key c) :
 template_literal_successor_atb tail (trans_constructor_body key (S tail) 0 [] c) = true.
Proof.
 destruct view as [field args body indices self].
 unfold template_literal_successor_atb,trans_constructor_body.
 cbn [TE.cstr_args TE.cstr_indices]. rw indices args.
 cbn [map abstract_block_context trans_local mapi mapi_rec length Nat.pred
   trans_decl TemplateBasicAst.map_decl TemplateBasicAst.decl_body TemplateBasicAst.decl_type].
 rw body;cbn. rw (literal_self_view_erases_count key tail _ self). apply Nat.eqb_refl.
Qed.
Lemma literal_rule_view_erases key md raw (view : literal_nat_rule_view key md) :
 trans_minductive_body key md = Some raw -> template_nat_rule_shapeb raw = true.
Proof.
 destruct view as [b zero next member header constructors zero_empty next_view].
 pose proof header as source.
 destruct header as (finite & npars & params & univs & variance & indices & sorted & relevant & complete & projs).
 pose proof (literal_abstract_instance_empty _ univs) as instance.
 intros erased;unfold trans_minductive_body in erased.
 destruct md.(PE.ind_bodies) as [|b' rest] eqn:bodies;[discriminate member|].
 cbn in member;injection member as same;subst b'.
 cbn [map length] in erased.
 destruct (trans_one_ind_body key (S (length rest)) (length md.(PE.ind_params))
   (Instance.of_level_instance (abstract_instance md.(PE.ind_universes))) b) as [rb|] eqn:body;
   cbn [map_option_out option_map] in erased;[|discriminate].
 match type of erased with context [map_option_out ?xs] =>
   destruct (map_option_out xs) as [rbs|] eqn:tail end;
   cbn [option_map] in erased;[|discriminate].
 assert (count : length rest = length rbs).
 { pose proof (map_option_out_length _ _ tail) as count;now rw length_map in count. }
 injection erased as <-.
 unfold trans_one_ind_body in body;destruct b.(PE.ind_kelim) as [kelim|] eqn:ready;[|discriminate].
 cbn [option_map] in body;injection body as <-.
 cbn [template_nat_rule_shapeb TE.ind_bodies TE.ind_ctors].
 apply Bool.andb_true_iff;split.
 - apply template_literal_header_spec;unfold template_literal_header.
   cbn [TE.ind_finite TE.ind_npars TE.ind_params TE.ind_universes TE.ind_variance
     TE.ind_indices TE.ind_sort TE.ind_relevance TE.ind_projs].
   rw params indices projs;cbn [trans_local map].
   repeat split;assumption || reflexivity.
 - rw constructors params instance -count;cbn [map length].
   apply Bool.andb_true_iff;split.
   + rw literal_nullary_test;now apply PCUICLiteralRegistration.nullary_spec.
   + exact (literal_field_erases_count key (length rest) next next_view).
Qed.
