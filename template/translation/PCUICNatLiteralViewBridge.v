(* Distributed under the terms of the MIT license. *)
(** Recover the recursive-field view, rather than incorrectly inverting
    exact syntax after universe-lift erasure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatLiteralView PCUICNatRegistration.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICNatRegistrationBridge.
From Stdlib Require Import ssreflect ssrbool.

Lemma literal_mkApps_nonempty_not_rel f a args n :
 Ast.mkApps f (a :: args) <> Ast.tRel n.
Proof. destruct f;cbn [Ast.mkApps];discriminate. Qed.

Lemma literal_mkApps_not_rel f args n : args <> [] -> Ast.mkApps f args <> Ast.tRel n.
Proof. destruct args;[contradiction|intros _;apply literal_mkApps_nonempty_not_rel]. Qed.

Lemma literal_self_view_erasure key A : literal_self_view key A ->
 abstract_inductive_block key 1 0 [] (trans A) = Ast.tRel 0.
Proof.
 intros view;induction view;[|exact IHview].
 change (abstract_inductive_block key 1 0 [] (Ast.tInd (mkInd key 0) []) = Ast.tRel 0).
 cbn [abstract_inductive_block inductive_mind inductive_ind].
 try rw !eqb_refl;reflexivity.
Qed.

Lemma literal_abstract_application_not_rel key f a args n :
 abstract_inductive_block key 1 0 [] (Ast.mkApps f (a :: args)) <> Ast.tRel n.
Proof.
 destruct f;cbn [Ast.mkApps T.mkApps abstract_inductive_block];
 try apply literal_mkApps_nonempty_not_rel.
 rw map_app. apply literal_mkApps_not_rel. intros bad. apply List.app_eq_nil in bad. destruct bad as [_ bad];discriminate bad.
Qed.

Lemma literal_self_view_recover key A :
 abstract_inductive_block key 1 0 [] (trans A) = Ast.tRel 0 ->
 literal_self_view key A.
Proof.
 induction A;cbn [trans map abstract_inductive_block Ast.mkApps T.mkApps];intros erased;
 try discriminate erased.
 - apply literal_self_up. exact (IHA erased).
 - exfalso. eapply literal_abstract_application_not_rel. exact erased.
 - destruct args as [|a args];cbn [map Ast.mkApps T.mkApps abstract_inductive_block] in erased.
   + destruct ind as [mind index]. cbn [inductive_mind inductive_ind] in erased.
     destruct (eqb mind key) eqn:same;[apply eqb_eq in same;subst mind|cbn in erased;discriminate erased].
     try rw eqb_refl in erased. destruct index;[|discriminate erased].
     cbn in erased. destruct (eqb ui []) eqn:same;[apply eqb_eq in same;subst ui;constructor|discriminate erased].
   + destruct ((inductive_mind ind == key) && (inductive_ind ind <? 1) && (ui == []));discriminate erased.
 - destruct args as [|a args];cbn [map Ast.mkApps T.mkApps abstract_inductive_block] in erased;discriminate erased.
 - destruct prim as [kind model];destruct model;cbn [trans_prim abstract_inductive_block] in erased;discriminate erased.
Qed.

Lemma literal_nilb_map {A B} (f : A -> B) xs :
 LiteralMetadata.nilb (map f xs) = LiteralMetadata.nilb xs.
Proof. destruct xs;reflexivity. Qed.
Lemma literal_nilb_mapi {A B} (f : nat -> A -> B) xs :
 LiteralMetadata.nilb (mapi f xs) = LiteralMetadata.nilb xs.
Proof. destruct xs;reflexivity. Qed.

Lemma literal_nullary_test key ni np ui c :
 template_literal_nullaryb (trans_constructor_body key ni np ui c) =
 PCUICLiteralRegistration.nullaryb c.
Proof.
 unfold template_literal_nullaryb,PCUICLiteralRegistration.nullaryb,
   trans_constructor_body,abstract_block_context,trans_local.
 cbn [TE.cstr_args TE.cstr_indices].
 rw literal_nilb_mapi !literal_nilb_map. reflexivity.
Qed.

Lemma literal_header_recover key md raw b rb ni np ui :
 trans_minductive_body key md = Some raw ->
 trans_one_ind_body key ni np ui b = Some rb ->
 template_literal_header raw rb -> PCUICLiteralRegistration.header md b.
Proof.
 intros block body.
 unfold trans_minductive_body in block.
 destruct (map_option_out _) as [bodies|];[|discriminate block].
 cbn [option_map] in block;injection block as <-.
 unfold trans_one_ind_body in body. destruct b.(PE.ind_kelim) as [kelim|] eqn:ready;[|discriminate body].
 cbn [option_map] in body;injection body as <-.
 unfold template_literal_header,PCUICLiteralRegistration.header;cbn.
 intros (finite & npars & params & univs & variance & indices & sorted & relevant & projs).
 unfold trans_local in params,indices.
 apply List.map_eq_nil in params;apply List.map_eq_nil in indices;apply List.map_eq_nil in projs.
 repeat split;try assumption;congruence.
Qed.

Lemma literal_successor_recover key c :
 template_literal_successorb (trans_constructor_body key 1 0 [] c) = true ->
 literal_constructor_view key c.
Proof.
 unfold template_literal_successorb.
 intros valid. apply Bool.andb_true_iff in valid;destruct valid as [indices valid].
 unfold trans_constructor_body in indices. cbn [TE.cstr_indices] in indices.
 rw literal_nilb_map in indices. apply LiteralMetadata.nilb_spec in indices.
 unfold trans_constructor_body in valid. cbn [TE.cstr_args] in valid.
 unfold abstract_block_context,trans_local in valid.
 destruct c.(PE.cstr_args) as [|d rest] eqn:args;cbn in valid.
 - change (false = true) in valid. discriminate valid.
 - destruct rest as [|d' rest].
   + destruct d.(BasicAst.decl_body) as [term|] eqn:body;cbn in valid.
     * change (false = true) in valid. discriminate valid.
     * change (template_literal_selfb (abstract_inductive_block key 1 0 [] (trans d.(BasicAst.decl_type))) = true) in valid.
       apply template_literal_self_spec in valid.
       refine {| literal_field := d; literal_field_arguments := args;
         literal_field_body := body; literal_field_indices := indices;
         literal_field_self := literal_self_view_recover key _ valid |}.
   + change (false = true) in valid. discriminate valid.
Qed.

Lemma literal_block_bodies_count key md raw :
 trans_minductive_body key md = Some raw ->
 length md.(PE.ind_bodies) = length raw.(TE.ind_bodies).
Proof.
 unfold trans_minductive_body.
 destruct (map_option_out _) as [bodies|] eqn:converted;[|discriminate].
 cbn [option_map];intros same;injection same as <-;cbn [TE.ind_bodies].
 pose proof (map_option_out_length _ _ converted) as count.
 now rw length_map in count.
Qed.

Lemma literal_block_view_recover kind key md raw :
 trans_minductive_body key md = Some raw ->
 template_literal_shapeb kind raw = true -> literal_block_view kind key md.
Proof.
 intros erased valid.
 assert (count : length md.(PE.ind_bodies) = 1).
 { rw (literal_block_bodies_count _ _ _ erased).
   apply template_literal_shape_spec in valid.
   destruct valid as [b [z [s [same rest]]]]. rw same;reflexivity. }
 destruct md.(PE.ind_bodies) as [|b rest] eqn:bodies;cbn in count;[discriminate count|].
 destruct rest as [|b' rest];cbn in count;[|discriminate count].
 pose proof erased as erased_saved.
 unfold trans_minductive_body in erased. rw bodies in erased. cbn [map length] in erased.
 destruct (trans_one_ind_body key 1 (length md.(PE.ind_params))
   (Instance.of_level_instance (abstract_instance md.(PE.ind_universes))) b) as [rb|] eqn:body;
   cbn [map_option_out option_map] in erased;[|discriminate erased].
 injection erased as <-. pose proof body as body_saved.
 unfold trans_one_ind_body in body. destruct b.(PE.ind_kelim) as [kelim|] eqn:ready;[|discriminate body].
 cbn [option_map] in body;injection body as <-.
 cbn [template_literal_shapeb TE.ind_bodies TE.ind_ctors] in valid.
 apply Bool.andb_true_iff in valid;destruct valid as [header constructors].
 apply template_literal_header_spec in header.
 assert (source_header : PCUICLiteralRegistration.header md b).
 { eapply literal_header_recover;[exact erased_saved|exact body_saved|exact header]. }
 pose proof source_header as source_header_saved.
 destruct source_header as (finite & npars & params & univs & variance & indices & sorted & relevant & complete & projs).
 pose proof (literal_abstract_instance_empty _ univs) as instance.
 rw params instance in constructors;cbn [length] in constructors.
 destruct b.(PE.ind_ctors) as [|zero rest] eqn:ctors;cbn [map] in constructors;[discriminate constructors|].
 destruct rest as [|next rest];cbn [map] in constructors;[discriminate constructors|].
 destruct rest as [|extra rest];cbn [map] in constructors;[|discriminate constructors].
 apply Bool.andb_true_iff in constructors;destruct constructors as [zero_shape next_shape].
 rw literal_nullary_test in zero_shape. apply PCUICLiteralRegistration.nullary_spec in zero_shape.
 refine {| literal_body := b; literal_zero := zero; literal_next := next;
   literal_bodies := bodies; literal_header := source_header_saved;
   literal_constructors := ctors; literal_zero_empty := zero_shape |}.
 destruct kind;cbn in next_shape.
 - exact (literal_successor_recover key next next_shape).
 - rw literal_nullary_test in next_shape. now apply PCUICLiteralRegistration.nullary_spec.
Qed.

Lemma represented_literal_registry_views Σ requests :
 erased_literal_registry Σ requests -> literal_registry_view Σ requests.
Proof.
 intros represented kind key req.
 destruct (represented _ _ req) as [md [raw [found [erased shape]]]].
 apply sq. exists md;split;[exact found|].
 apply (literal_block_view_recover kind key md raw erased).
 now apply template_literal_shape_spec.
Qed.
