(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICClosed.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCaptureMinimality.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Common.BasicAst.
Require MetaRocq.Common.Universes MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.SetModel.Nested.NestedUniformInstantiation.
Require MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.Common.config.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Typing.PCUICClosedTyp.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICCaseInstantiation.
Require MetaRocq.SafeChecker.PCUICNestedPositivitySyntax.
Require MetaRocq.SafeChecker.TemplateNestedPositivityReflection.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Require MetaRocq.SetModel.Nested.NestedGenericExpansion.

(* ---- run 212: merged from NestedCaptureBinders.v ---- *)
Module NestedCaptureBinders.
(** Reify scoped, nonrecursive captures as declaration-assembly binders.
    Typing is deliberately not inferred from syntactic scope. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICClosed.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCaptureMinimality.
Import MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".

Definition nested_context_binder d :=
 {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := d.(decl_type) |}.
Definition nested_context_binders Γ := map nested_context_binder (List.rev Γ).
Lemma nested_context_binder_decl d : d.(decl_body) = None ->
 nested_binder_decl (nested_context_binder d) = d.
Proof. destruct d as [na [b|] A s]; cbn; [discriminate|reflexivity]. Qed.
Lemma nested_context_binders_context Γ : All (fun d => d.(decl_body) = None) Γ ->
 nested_binders_context (nested_context_binders Γ) = Γ.
Proof.
 intro assumptions. unfold nested_binders_context, nested_context_binders.
 rw map_map -map_rev List.rev_involutive.
 induction assumptions as [|d Γ head tail IH]; [reflexivity|].
 change (nested_binder_decl (nested_context_binder d) ::
   map (fun x => nested_binder_decl (nested_context_binder x)) Γ = d :: Γ).
 f_equal; [now apply nested_context_binder_decl|exact IH].
Qed.
Lemma nested_binders_valid_app source target Γ bs bs' :
 nested_binders_valid source target Γ bs ->
 nested_binders_valid source target (nested_binders_context bs ++ Γ) bs' ->
 nested_binders_valid source target Γ (bs ++ bs').
Proof.
 intros valid. induction valid as [Γ|Γ b bs head tail IH]; cbn [app]; intro rest; [exact rest|].
 constructor; [exact head|]. apply IH.
 unfold nested_binders_context in rest. cbn [map List.rev] in rest.
 rw -app_assoc in rest. exact rest.
Qed.
Theorem nested_context_binders_valid source target Γ :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ ->
 All (fun d => capture_block_free source d) Γ ->
 All (fun d => capture_block_free target d) Γ ->
 nested_binders_valid source target [] (nested_context_binders Γ).
Proof.
 induction Γ as [|d Γ IH]; intros assumptions scoped source_free target_free; [constructor|].
 inversion assumptions as [|? ? body_none tail_assumptions]; subst.
 inversion source_free as [|? ? head_source tail_source]; subst.
 inversion target_free as [|? ? head_target tail_target]; subst.
 rw closedn_ctx_cons in scoped. move/andP: scoped=> [tail_scoped head_scoped].
 unfold nested_context_binders. cbn [List.rev]. rw map_app.
 apply nested_binders_valid_app.
 - apply IH; assumption.
 - rw (nested_context_binders_context Γ tail_assumptions) app_nil_r.
   constructor; [|constructor].
   unfold nested_retained, no_block_occ, capture_block_free in *.
   cbn [nested_context_binder nb_type] in *.
   unfold closed_decl in head_scoped. rw body_none in head_scoped, head_source, head_target.
   cbn in head_scoped, head_source, head_target.
   rw andb_true_r in head_source. rw andb_true_r in head_target.
   apply/andP; split; [apply/andP; split|]; assumption.
Qed.
Lemma capture_context_assumptions_only mask Γ : All (fun d => d.(decl_body) = None) Γ ->
 All (fun d => d.(decl_body) = None) (capture_context mask Γ).
Proof.
 induction Γ as [|d Γ IH] in mask |- *; destruct mask as [|b mask]; cbn; intro assumptions;
 try constructor.
 inversion assumptions as [|? ? body_none tail]; subst.
 destruct b; cbn; [constructor; [cbn; now rw body_none|]|]; now apply IH.
Qed.
Lemma capture_context_block_free_all kn mask Γ : All (fun d => capture_block_free kn d) Γ ->
 All (fun d => capture_block_free kn d) (capture_context mask Γ).
Proof.
 induction Γ as [|d Γ IH] in mask |- *; destruct mask as [|b mask]; cbn; intro free;
 try constructor.
 inversion free as [|? ? head tail]; subst.
 destruct b; cbn; [constructor; [now apply capture_block_free_rename|]|]; now apply IH.
Qed.
Definition nested_capture_binders mask Γ := nested_context_binders (capture_context mask Γ).
Theorem nested_capture_binders_checked source target Γ roots protected mask :
 capture_prune Γ roots protected = Some mask ->
 All (fun d => d.(decl_body) = None) Γ ->
 All (fun d => capture_block_free source d) (capture_context mask Γ) ->
 All (fun d => capture_block_free target d) Γ ->
 (nested_binders_context (nested_capture_binders mask Γ) = capture_context mask Γ) *
 nested_binders_valid source target [] (nested_capture_binders mask Γ).
Proof.
 intros computed assumptions source_free target_free.
 pose proof (capture_context_assumptions_only mask Γ assumptions) as captured_assumptions.
 split; [now apply nested_context_binders_context|].
 apply nested_context_binders_valid; [exact captured_assumptions| |exact source_free|].
 - pose proof (capture_prune_valid _ _ _ _ computed) as valid.
   unfold capture_check in valid. move/andP: valid=> [dependencies _]. move/andP: dependencies=> [deps _].
   now apply capture_context_scoped.
 - now apply capture_context_block_free_all.
Qed.
End NestedCaptureBinders.

(* ---- run 212: merged from NestedGenericCaptureInstance.v ---- *)
Module NestedGenericCaptureInstance.
(** Capture compression commutes with generic opening, including its residual
    parameter telescope. The original formal constructor remains unchanged. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICSigmaCalculus.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedUniformInstantiation MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedCapturePruning.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedCaptureInstantiation.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".

Lemma nested_generic_instance_prefix u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 nested_generic_constructor_instance u nrec args container body abstracted =
 nested_constructor_instance u (firstn nrec args)
   (nested_uniform_source nrec container.(ind_params) body.(ind_sort) abstracted).
Proof.
 intros prefix enough parameters. unfold nested_generic_constructor_instance.
 have count : #|firstn container.(ind_npars) args| = context_assumptions container.(ind_params).
 { rw length_firstn (Nat.min_l _ _ enough). exact parameters. }
 rw -(nested_uniform_source_instance u nrec (firstn container.(ind_npars) args)
   container.(ind_params) body.(ind_sort) abstracted count).
 now rw firstn_firstn (Nat.min_l _ _ prefix).
Qed.

Lemma nested_generic_capture_source_scoped nrec (args:list term) container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 closedn #|firstn nrec args| (nested_uniform_source nrec container.(ind_params) body.(ind_sort) abstracted).
Proof.
 intros prefix enough parameters context_scope source_scope.
 rw length_firstn (Nat.min_l nrec #|args| ltac:(lia)).
 apply nested_uniform_source_scoped; rw ?smash_context_length -?parameters; assumption.
Qed.

Theorem capture_generic_constructor_instance mask u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 capture_term mask (nested_generic_constructor_instance u nrec args container body abstracted) =
 nested_generic_constructor_instance u nrec (map (capture_term mask) args) container body abstracted.
Proof.
 intros prefix enough parameters context_scope source_scope.
 rw (nested_generic_instance_prefix u nrec args container body abstracted prefix enough parameters).
 have mapped_count : container.(ind_npars) <= #|map (capture_term mask) args| by now rw length_map.
 rw (nested_generic_instance_prefix u nrec (map (capture_term mask) args) container body abstracted
   prefix mapped_count parameters).
 rw firstn_map. apply capture_constructor_instance.
 eapply nested_generic_capture_source_scoped; eassumption.
Qed.

Theorem capture_generic_constructor_support mask u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 forallb (on_free_vars (capture_selected mask)) (firstn nrec args) ->
 on_free_vars (capture_selected mask) (nested_generic_constructor_instance u nrec args container body abstracted).
Proof.
 intros prefix enough parameters context_scope source_scope supported.
 rw (nested_generic_instance_prefix u nrec args container body abstracted prefix enough parameters).
 apply capture_constructor_support.
 - exact supported.
 - eapply nested_generic_capture_source_scoped; eassumption.
Qed.

Lemma nested_generic_constructor_scoped u nrec args container body abstracted depth :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted -> forallb (closedn depth) args ->
 closedn depth (nested_generic_constructor_instance u nrec args container body abstracted).
Proof.
 intros prefix enough parameters context_scope source_scope actual_scope.
 rw (nested_generic_instance_prefix u nrec args container body abstracted prefix enough parameters).
 pose proof (nested_generic_capture_source_scoped nrec args container body abstracted
   prefix enough parameters context_scope source_scope) as scoped.
 unfold nested_constructor_instance. apply closedn_subst0.
 - rw forallb_rev. apply All_forallb, All_firstn, forallb_All, actual_scope.
 - rw closedn_subst_instance List.length_rev.
   eapply closed_upwards; [exact scoped|lia].
Qed.

Definition generic_capture_instance_certificate mask Γ u nrec args container body abstracted :=
 let instance := nested_generic_constructor_instance u nrec args container body abstracted in
 ((closedn_ctx 0 (capture_context mask Γ) = true) *
  (closedn (capture_count mask) (capture_term mask instance) = true) *
  (rename (capture_up mask) (capture_term mask instance) = instance) *
  (capture_term mask instance = nested_generic_constructor_instance u nrec
     (map (capture_term mask) args) container body abstracted))%type.

Theorem generic_capture_instance_correct mask Γ protected u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 capture_prune Γ (firstn nrec args) protected = Some mask ->
 generic_capture_instance_certificate mask Γ u nrec args container body abstracted.
Proof.
 intros prefix enough parameters context_scope source_scope computed.
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [dependencies roots] protection].
 pose proof (capture_generic_constructor_support mask u nrec args container body abstracted
   prefix enough parameters context_scope source_scope roots) as support.
 unfold generic_capture_instance_certificate. repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
 - eapply capture_generic_constructor_instance; eassumption.
Qed.
End NestedGenericCaptureInstance.

(* ---- run 212: host file NestedGenericCopyCaptures.v ---- *)
(** Scoped source origins for generic copies. Residual parameters remain in
    child constructor telescopes throughout expansion and capture planning. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICOnFreeVars
 PCUICClosedTyp PCUICGuardSpecification PCUICCaseInstantiation PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax TemplateNestedPositivityReflection.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedGenericPositivity NestedGenericExpansion NestedGenericActiveRefinement NestedCaptureMinimality
 NestedMutualSyntax NestedMutualDeclarations NestedCapturePruning.
Import MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedGenericNumbering NestedGenericCopyCaptures.NestedCaptureBinders MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive MetaRocq.SetModel.Nested.NestedCapturePruning.NestedCaptureInstantiation MetaRocq.SetModel.Nested.NestedExpansionNumbering.NestedCaptureSourceScope NestedGenericCopyCaptures.NestedGenericCaptureInstance.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section Origins.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Record generic_copy_origin (copy : nested_numbered_copy) := {
 gco_context : context;
 gco_heads : list nesting_head;
 gco_context_assumptions : All (fun d => d.(decl_body) = None) gco_context;
 gco_context_scoped : closedn_ctx 0 gco_context;
 gco_arguments_scoped : forallb (closedn #|gco_context|) copy.(nncopy_arguments);
 gco_block : mutual_inductive_body;
 gco_body : one_inductive_body;
 gco_uniform : nat;
 gco_declared : declared_inductive Σ copy.(nncopy_ind) gco_block gco_body;
 gco_single : gco_block.(ind_bodies) = [gco_body];
 gco_parameters : gco_block.(ind_npars) = context_assumptions gco_block.(ind_params);
 gco_prefix : gco_uniform <= gco_block.(ind_npars);
 gco_enough : gco_block.(ind_npars) <= #|copy.(nncopy_arguments)|;
 gco_arity : #|copy.(nncopy_arguments)| = ind_realargs gco_body;
 gco_parameters_scoped : closedn_ctx 0 (smash_context [] gco_block.(ind_params));
 gco_indices : nested_indices_nonrecursive owner copy.(nncopy_instance) gco_block.(ind_params)
   (firstn gco_block.(ind_npars) copy.(nncopy_arguments)) gco_body;
 gco_constructors : All2 (fun cd child => ∑ abstracted,
   (closedn gco_block.(ind_npars) abstracted = true) *
   abstract_nested_constructor Σ copy.(nncopy_ind) copy.(nncopy_marker)
     (abstract_ind_instance gco_block) gco_uniform
     (firstn gco_uniform (to_extended_list (smash_context [] gco_block.(ind_params))))
     (smash_context [] gco_block.(ind_params))
     (nested_constructor_source copy.(nncopy_ind).(inductive_mind) gco_block gco_body cd) abstracted *
   generic_container_expansion Σ owner md ((copy.(nncopy_marker),copy.(nncopy_instance))::gco_heads)
     gco_context copy.(nncopy_marker) copy.(nncopy_instance)
     (nested_generic_constructor_instance copy.(nncopy_instance) gco_uniform copy.(nncopy_arguments) gco_block gco_body abstracted)
     (nested_numbered_constructor_erase child))%type gco_body.(ind_ctors) copy.(nncopy_constructors)
}.

Context {gcc : GuardCheckerCorrect} (wfΣ : wf Σ).
Fixpoint generic_field_copy_origins heads Γ t f
 (expanded : generic_field_expansion Σ owner md heads Γ t f) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ ->
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_field_numbering bindings next f numbered ->
 All (fun entry => generic_copy_origin entry.2) (nested_numbered_field_copies numbered)
with generic_constructor_copy_origins heads Γ marker u t c
 (expanded : generic_container_expansion Σ owner md heads Γ marker u t c) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ ->
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_constructor_numbering bindings next c numbered ->
 All (fun entry => generic_copy_origin entry.2) (nested_numbered_constructor_copies numbered).
Proof.
 - destruct expanded as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent expanded |
    heads Γ na s b A B T f expanded |heads Γ t reduct f reduced expanded |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed missing different fresh_heads fresh_args children_ok |
    heads Γ s s' A f expanded |heads Γ T s' A f expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn.
     eapply generic_field_copy_origins; [exact expanded|constructor; [reflexivity|exact assumptions]| | |eassumption].
     * rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
       move/andP: absent=> [scoped _]. exact scoped.
     * cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
   + eapply generic_field_copy_origins; [exact expanded|exact assumptions|exact context_scope| |exact numbering].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply generic_field_copy_origins; [exact expanded|exact assumptions|exact context_scope| |exact numbering].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
   + inversion numbering; subst.
     cbn [nested_numbered_field_copies].
     have enough : container.(ind_npars) <= #|args|.
     { rw count (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared) -parameters. cbn. lia. }
     have params_scope : closedn_ctx 0 (smash_context [] container.(ind_params)).
     { apply closedn_smash_context. exact (declared_inductive_closed_params (wfΣ := wfΣ) declared). }
     pose proof (nested_copy_sources_scoped Σ wfΣ _ _ _ _ declared zero parameters count) as sources_scope.
     rw length_firstn (Nat.min_l _ _ enough) in sources_scope.
     (* Traverse source constructors and their numbered expansions together. *)
     assert (children_origins : forall cds cs,
       All (fun cd => closedn container.(ind_npars)
         (nested_constructor_source ind.(inductive_mind) container body cd)) cds ->
       All2 (fun cd child => ∑ abstracted,
         abstract_nested_constructor Σ ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
         generic_container_expansion Σ owner md ((marker,u)::heads) Γ marker u
           (nested_generic_constructor_instance u nrec args container body abstracted) child)%type cds cs ->
       forall start numbered, nested_constructors_numbering (((marker,u),next)::bindings) start cs numbered ->
       (All2 (fun cd child => ∑ abstracted,
         (closedn container.(ind_npars) abstracted = true) *
         abstract_nested_constructor Σ ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
         generic_container_expansion Σ owner md ((marker,u)::heads) Γ marker u
           (nested_generic_constructor_instance u nrec args container body abstracted)
           (nested_numbered_constructor_erase child))%type cds numbered *
        All (fun entry => generic_copy_origin entry.2) (nested_numbered_constructors_copies numbered))%type).
     { intros cds cs scopes checked. revert cds cs checked scopes. fix loop 3.
       intros cds cs checked scopes start numbered numbered_ok.
       destruct checked as [|cd c cds cs [abstracted [abstraction expanded]] tail].
       - inversion numbered_ok; subst. split; constructor.
       - inversion scopes as [|? ? source_scope scopes_tail]; subst.
         inversion numbered_ok as [|? ? ? ? first others first_numbered others_numbered]; subst.
         destruct (loop _ _ tail scopes_tail _ _ others_numbered) as [sources origins].
         split.
         + constructor; [|exact sources]. exists abstracted. split.
           * split; [eapply nested_constructor_abstraction_closed; eassumption|exact abstraction].
           * rw ((proj1 (proj2 nested_numbering_erases)) _ _ _ _ first_numbered). exact expanded.
         + cbn. apply All_app_inv; [|exact origins].
           eapply generic_constructor_copy_origins; [exact expanded|exact assumptions|exact context_scope| |exact first_numbered].
           eapply nested_generic_constructor_scoped; [exact prefix|exact enough|exact parameters|exact params_scope| |exact closed].
           eapply nested_constructor_abstraction_closed; eassumption.
     }
     match goal with numbered_ok : nested_constructors_numbering _ _ children ?numbered_children |- _ =>
       destruct (children_origins _ _ sources_scope children_ok _ _ numbered_ok) as [sources origins]
     end.
     constructor; [|exact origins].
     exact (@Build_generic_copy_origin
       {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args;
          nncopy_marker := marker; nncopy_constructors := numbered0 |}
       Γ heads assumptions context_scope closed container body nrec declared single parameters prefix enough count params_scope independent sources).
   + inversion numbering; subst. cbn.
     eapply generic_field_copy_origins; [exact expanded|exact assumptions|exact context_scope| |eassumption].
     exact term_scope.
   + inversion numbering; subst. cbn.
     eapply generic_field_copy_origins; [exact expanded|exact assumptions|exact context_scope| |eassumption].
     cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
 - destruct expanded as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c expanded |heads Γ marker u t reduct c reduced expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn.
     apply All_app_inv.
     * eapply generic_field_copy_origins; [exact field_ok|exact assumptions|exact context_scope| |eassumption].
       cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
     * eapply generic_constructor_copy_origins; [exact rest_ok|constructor; [reflexivity|exact assumptions]| | |eassumption].
       -- rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
          cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
       -- cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
   + eapply generic_constructor_copy_origins; [exact expanded|exact assumptions|exact context_scope| |exact numbering].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply generic_constructor_copy_origins; [exact expanded|exact assumptions|exact context_scope| |exact numbering].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
Defined.


Definition generic_copy_abstraction copy (origin : generic_copy_origin copy) cd abstracted :=
 abstract_nested_constructor Σ copy.(nncopy_ind) copy.(nncopy_marker)
     (abstract_ind_instance (gco_block _ origin)) (gco_uniform _ origin)
     (firstn (gco_uniform _ origin)
       (to_extended_list (smash_context [] (gco_block _ origin).(ind_params))))
     (smash_context [] (gco_block _ origin).(ind_params))
     (nested_constructor_source copy.(nncopy_ind).(inductive_mind)
       (gco_block _ origin) (gco_body _ origin) cd) abstracted.
Definition generic_copy_child_expansion copy (origin : generic_copy_origin copy) child abstracted :=
 generic_container_expansion Σ owner md ((copy.(nncopy_marker),copy.(nncopy_instance))::gco_heads _ origin)
     (gco_context _ origin) copy.(nncopy_marker) copy.(nncopy_instance)
     (nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ origin)
       copy.(nncopy_arguments) (gco_block _ origin) (gco_body _ origin) abstracted)
     (nested_numbered_constructor_erase child).
Definition generic_copy_capture_certificate copy (origin : generic_copy_origin copy) mask :=
 All2 (fun cd child => ∑ abstracted,
   generic_copy_abstraction copy origin cd abstracted *
   generic_copy_child_expansion copy origin child abstracted *
   generic_capture_instance_certificate mask (gco_context _ origin) copy.(nncopy_instance)
     (gco_uniform _ origin) copy.(nncopy_arguments) (gco_block _ origin) (gco_body _ origin) abstracted)%type
   (gco_body _ origin).(ind_ctors) copy.(nncopy_constructors).

Theorem generic_copy_capture_correct copy (origin : generic_copy_origin copy) protected mask :
 capture_prune (gco_context _ origin) (firstn (gco_uniform _ origin) copy.(nncopy_arguments)) protected = Some mask ->
 generic_copy_capture_certificate copy origin mask.
Proof.
 intro computed. unfold generic_copy_capture_certificate.
 eapply All2_impl; [exact (gco_constructors _ origin)|].
 intros cd child [abstracted [[scoped abstraction] expanded]].
 exists abstracted. split; [now split|].
 eapply generic_capture_instance_correct;
   [exact (gco_prefix _ origin)|exact (gco_enough _ origin)|exact (gco_parameters _ origin)|
    exact (gco_parameters_scoped _ origin)|exact scoped|exact computed].
Qed.

Definition generic_copy_capture_plan copy protected :=
 ∑ origin : generic_copy_origin copy, ∑ mask,
   (capture_prune (gco_context _ origin) (firstn (gco_uniform _ origin) copy.(nncopy_arguments)) protected = Some mask) *
   generic_copy_capture_certificate copy origin mask.
Theorem generic_copy_capture_total copy (origin : generic_copy_origin copy) protected :
 generic_copy_capture_plan copy protected.
Proof.
 have roots_scope : forallb (closedn #|gco_context _ origin|)
   (firstn (gco_uniform _ origin) copy.(nncopy_arguments)).
 { apply All_box_forallb, All_firstn, forallb_All_box. exact (gco_arguments_scoped _ origin). }
 destruct (capture_prune_total _ _ protected (gco_context_scoped _ origin) roots_scope)
   as [mask computed].
 exists origin, mask. split; [exact computed|]. now eapply generic_copy_capture_correct.
Defined.
(** The positive branch is directly consumable by declaration assembly. The
    negative branch rules out every dependency-preserving mask for this fixed
    prefix and protection policy; it is not a typing-refutation theorem. *)
Theorem generic_copy_capture_binders copy (origin : generic_copy_origin copy) protected mask target :
 capture_prune (gco_context _ origin)
   (firstn (gco_uniform _ origin) copy.(nncopy_arguments)) protected = Some mask ->
 All (fun d => capture_block_free target d) (gco_context _ origin) ->
 (((nested_binders_context (nested_capture_binders mask (gco_context _ origin)) =
      capture_context mask (gco_context _ origin)) *
    nested_binders_valid owner target [] (nested_capture_binders mask (gco_context _ origin))) +
  (forall other, capture_check (gco_context _ origin)
     (firstn (gco_uniform _ origin) copy.(nncopy_arguments)) protected other ->
     capture_only (capture_block_free owner) other (gco_context _ origin) = false))%type.
Proof.
 intros computed target_free.
 destruct (capture_prune_nonrecursive_decision owner _ _ _ _ computed) as [free|impossible].
 - left. eapply nested_capture_binders_checked;
     [exact computed|exact (gco_context_assumptions _ origin)|exact free|exact target_free].
 - now right.
Defined.
End Origins.

Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).

Lemma generic_numbered_block_origins expanded numbered next :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 All2 (fun source c => generic_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md) expanded ->
 nested_constructors_numbering [] next expanded numbered ->
 All (fun entry => generic_copy_origin Σ owner md entry.2)
   (nested_numbered_constructors_copies numbered).
Proof.
 intros scopes sources. revert next numbered scopes.
 induction sources as [|source c sources cs first rest IH]; intros next numbered scopes numbering.
 - inversion numbering; subst. constructor.
 - inversion scopes as [|? ? first_scope rest_scopes]; subst.
   inversion numbering as [|? ? ? ? first_numbered rest_numbered first_ok rest_ok]; subst.
   cbn. apply All_app_inv.
   + eapply (@generic_constructor_copy_origins cf gc Σ owner md gcc wfΣ);
       [exact first|constructor|reflexivity|exact first_scope|exact first_ok].
   + exact (IH _ _ rest_scopes rest_ok).
Qed.

Theorem generic_capture_block (protected : nat -> nat -> bool) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => generic_copy_capture_plan Σ owner md entry.2 (protected entry.1))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_number_block Σ owner md positive) as [expanded [numbered [sources numbering]]].
 exists expanded, numbered. split; [now split|].
 pose proof (generic_numbered_block_origins _ _ _ scopes sources numbering) as origins.
 eapply All_impl; [exact origins|]. intros entry origin.
 exact (generic_copy_capture_total Σ owner md entry.2 origin (protected entry.1)).
Defined.
End Blocks.

Definition generic_capture_checked_block {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect} (base : global_env) (wfbase : wf base)
 (owner : kername) (md : mutual_inductive_body) (protected : nat -> nat -> bool)
 (fresh : fresh_global owner base.(declarations))
 (universes : on_udecl base.(universes) md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (base,md.(ind_universes)) owner md)
 (positive : generic_block_positive (base,md.(ind_universes)) owner md) :=
 generic_capture_block (base,md.(ind_universes)) wfbase owner md protected
   (nested_checked_constructor_scopes base wfbase owner md fresh universes checked) positive.

(* ---- run 212: merged from NestedGenericOpeningOrigin.v ---- *)
Module NestedGenericOpeningOrigin.
(** Recover an opening's origin before visiting its descendants. This makes its
    capture plan available when constructing lexical bindings for those children. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICCaseInstantiation.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SafeChecker.PCUICNestedPositivitySyntax MetaRocq.SafeChecker.TemplateNestedPositivityReflection.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion.
Import MetaRocq.SetModel.Nested.NestedExpansionNumbering.NestedCaptureSourceScope.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Section Opening.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Definition generic_opening_origin Γ heads ind u args container body nrec marker children
 bindings next start numbered
 (assumptions : All (fun d => d.(decl_body) = None) Γ)
 (context_scope : closedn_ctx 0 Γ)
 (arguments_scope : forallb (closedn #|Γ|) args)
 (declared : declared_inductive Σ ind container body)
 (single : container.(ind_bodies) = [body])
 (independent : nested_indices_nonrecursive owner u container.(ind_params)
   (firstn container.(ind_npars) args) body)
 (zero : ind.(inductive_ind) = 0)
 (parameters : container.(ind_npars) = context_assumptions container.(ind_params))
 (prefix : nrec <= container.(ind_npars))
 (count : #|args| = ind_realargs body)
 (children_ok : All2 (fun cd child => ∑ abstracted,
   abstract_nested_constructor Σ ind marker (abstract_ind_instance container) nrec
     (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
     (smash_context [] container.(ind_params))
     (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
   generic_container_expansion Σ owner md ((marker,u)::heads) Γ marker u
     (nested_generic_constructor_instance u nrec args container body abstracted) child)%type
   body.(ind_ctors) children)
 (numbered_ok : nested_constructors_numbering (((marker,u),next)::bindings) start children numbered) :
 generic_copy_origin Σ owner md
   {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args;
      nncopy_marker := marker; nncopy_constructors := numbered |}.
Proof.
 assert (enough : container.(ind_npars) <= #|args|).
 { rw count (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared) -parameters. cbn. lia. }
 assert (params_scope : closedn_ctx 0 (smash_context [] container.(ind_params))).
 { apply closedn_smash_context. exact (declared_inductive_closed_params (wfΣ := wfΣ) declared). }
 refine (@Build_generic_copy_origin Σ owner md
   {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args; nncopy_marker := marker; nncopy_constructors := numbered |} Γ heads assumptions context_scope arguments_scope
   container body nrec declared single parameters prefix enough count params_scope independent _).
 pose proof (nested_copy_sources_scoped Σ wfΣ _ _ _ _ declared zero parameters count) as sources_scope.
 rw length_firstn (Nat.min_l _ _ enough) in sources_scope.
 cbn [nncopy_ind nncopy_instance nncopy_arguments nncopy_marker nncopy_constructors].
 revert numbered start numbered_ok sources_scope.
 induction children_ok as [|cd child cds cs [abstracted [abstraction expanded]] tail IH];
   intros numbered start numbering scopes; inversion numbering; subst.
 - constructor.
 - inversion scopes as [|? ? scoped scopes_tail]; subst. constructor.
   + exists abstracted. split.
     * split; [eapply nested_constructor_abstraction_closed; eassumption|exact abstraction].
     * rw ((proj1 (proj2 nested_numbering_erases)) _ _ _ _ ltac:(eassumption)). exact expanded.
   + eapply IH; eassumption.
Defined.
End Opening.
End NestedGenericOpeningOrigin.
