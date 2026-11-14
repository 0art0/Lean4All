(* Distributed under the terms of the MIT license. *)
(** Recover the recursive-field view, rather than incorrectly inverting
    exact syntax after universe-lift erasure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatLiteralView PCUICNatRegistration
 PCUICTyping PCUICNatLiteralTyping PCUICConversionBoundary PCUICLiftSubst PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICErasedMovable.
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

(** Arity lifts erase too, but cannot be types of constructor fields. Keep
    this distinction explicit in recovery; ordinary universe lifts are valid. *)
Fixpoint literal_self_no_arity_lift (A : PCUICAst.term) : bool :=
 match A with
 | PCUICAst.tUp _ _ B => literal_self_no_arity_lift B
 | PCUICAst.tUpA _ _ _ => false
 | _ => true
 end.

Lemma literal_self_guard_instance u A :
 literal_self_no_arity_lift (subst_instance u A) = literal_self_no_arity_lift A.
Proof. induction A; cbn; try reflexivity; assumption. Qed.

Lemma literal_self_sorted_guard {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : PE.global_env_ext}
 (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) Γ A s :
 typing Σ Γ A (PCUICAst.tSort s) -> literal_self_no_arity_lift A = true.
Proof.
 revert s. induction A; intros result_sort typed; cbn; try reflexivity.
 - destruct (inversion_tUp typed) as [inner rest]. exact (IHA _ inner).
 - exfalso. exact (upA_not_sorted wfΣ hNorm hInj typed).
Qed.

Definition literal_recovery_guard (key : kername) (md : PE.mutual_inductive_body) : Prop :=
 forall b c, nth_error md.(PE.ind_bodies) 0 = Some b ->
 nth_error b.(PE.ind_ctors) 1 = Some c -> PCUICLiteralRegistration.header md b ->
 forall d, c.(PE.cstr_args) = [d] -> d.(BasicAst.decl_body) = None ->
 literal_self_no_arity_lift d.(BasicAst.decl_type) = true.

Lemma literal_recovery_guard_typed {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : PE.global_env_ext}
 (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) key md :
 lookup_env Σ.1 key = Some (PE.InductiveDecl md) -> literal_recovery_guard key md.
Proof.
 intros found b c body ctor header d args no_body.
 destruct header as [_ [_ [params [free rest]]]].
 assert (declared : declared_constructor Σ (mkInd key 0,1) md b c).
 { split; [apply declared_inductive_from_gen; split; assumption|exact ctor]. }
 pose proof (conv_boundary_cstr_telescope (wfΣ := wfΣ) localenv_nil declared
   (literal_empty_instance _ free)) as fields.
 unfold cstr_telescope in fields. rewrite params args in fields.
 destruct d as [na bo A sd]; cbn in no_body; subst bo.
 change (wf_local Σ [PE.vass na sd@[[]] A@[[]]]) in fields.
 destruct (All_local_env_tip fields).2 as [_ [s [sorted _]]].
 change (literal_self_no_arity_lift A = true).
 rewrite <- (literal_self_guard_instance [] A).
 exact (literal_self_sorted_guard wfΣ hNorm hInj [] _ s sorted).
Qed.

Lemma literal_self_view_recover key A :
 literal_self_no_arity_lift A = true ->
 abstract_inductive_block key 1 0 [] (trans A) = Ast.tRel 0 ->
 literal_self_view key A.
Proof.
 induction A;cbn [trans map abstract_inductive_block Ast.mkApps T.mkApps literal_self_no_arity_lift];intros guarded erased;
 try discriminate erased; try discriminate guarded.
 - apply literal_self_up. exact (IHA guarded erased).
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

Lemma literal_successor_recover key c
 (guarded : forall d, c.(PE.cstr_args) = [d] -> d.(BasicAst.decl_body) = None ->
   literal_self_no_arity_lift d.(BasicAst.decl_type) = true) :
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
         literal_field_self := literal_self_view_recover key _ (guarded d eq_refl body) valid |}.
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

Lemma literal_block_view_recover kind key md raw
 (guarded : match kind with LiteralNat => literal_recovery_guard key md | LiteralBool => True end) :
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
 - apply (literal_successor_recover key next); [|exact next_shape].
   intros d args no_body. apply (guarded b next); try assumption.
   + now rewrite bodies.
   + now rewrite ctors.
 - rw literal_nullary_test in next_shape. now apply PCUICLiteralRegistration.nullary_spec.
Qed.

Lemma represented_literal_registry_views Σ requests
 (guarded : forall key md, lookup_env Σ key = Some (PE.InductiveDecl md) -> literal_recovery_guard key md) :
 erased_literal_registry Σ requests -> literal_registry_view Σ requests.
Proof.
 intros represented kind key req.
 destruct (represented _ _ req) as [md [raw [found [erased shape]]]].
 apply sq. exists md;split;[exact found|].
 apply (literal_block_view_recover kind key md raw).
 - destruct kind; [now apply guarded|exact I].
 - exact erased.
 - now apply template_literal_shape_spec.
Qed.
