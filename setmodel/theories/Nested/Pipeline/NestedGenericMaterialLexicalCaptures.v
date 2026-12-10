(* Distributed under the terms of the MIT license. *)
(** Recompute ancestor bindings from material masks along the expansion tree. An opening is planned
    before its children, and its self binding is popped before the next sibling.
    Products lift the inherited prefixes; no external binding policy is used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax TemplateNestedPositivityReflection.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedGenericPositivity NestedGenericExpansion NestedGenericActiveRefinement NestedGenericCopyCaptures NestedGenericHeadCaptures NestedGenericMaterialCaptures
 NestedCapturePruning.
Import MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedGenericNumbering MetaRocq.SetModel.Nested.Pipeline.NestedGenericCopyCaptures.NestedGenericOpeningOrigin MetaRocq.SetModel.Nested.Pipeline.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedExpansionNumbering.NestedCaptureSourceScope MetaRocq.SetModel.Nested.Pipeline.NestedGenericCopyCaptures.NestedGenericCaptureInstance.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Section Planning.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner target : kername) (md : mutual_inductive_body)
 (target_instance : Instance.t) (protected : nat -> nat -> bool).
Definition generic_material_lexical_copy_plan (entry : nat * nested_numbered_copy) :=
 ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ external,
 generic_material_capture_plan Σ owner md entry.2 origin external (protected entry.1).

Fixpoint generic_material_lexical_field heads Γ t f
 (expanded : generic_field_expansion Σ owner md heads Γ t f) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_field_numbering bindings next f numbered ->
 forall external, forallb (closedn #|Γ|) (nested_head_capture_roots external) ->
 All generic_material_lexical_copy_plan (nested_numbered_field_copies numbered)
with generic_material_lexical_constructor heads Γ marker u t c
 (expanded : generic_container_expansion Σ owner md heads Γ marker u t c) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_constructor_numbering bindings next c numbered ->
 forall external, forallb (closedn #|Γ|) (nested_head_capture_roots external) ->
 All generic_material_lexical_copy_plan (nested_numbered_constructor_copies numbered).
Proof.
 - destruct expanded as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent expanded |
    heads Γ na s b A B T f expanded |heads Γ t reduct f reduced expanded |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed missing different fresh_heads fresh_args children_ok |
    heads Γ s s' A f expanded |heads Γ T s' A f expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering external external_scope.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn.
     eapply generic_material_lexical_field with (external := nested_lift_head_bindings 1 external);
       [exact expanded|constructor; [reflexivity|exact assumptions]| | |eassumption|].
     * rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
       move/andP: absent=> [scoped _]. exact scoped.
     * cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
     * cbn. rw -Nat.add_1_r. now apply nested_lift_head_scope.
   + eapply generic_material_lexical_field; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact external_scope].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply generic_material_lexical_field; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact external_scope].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
   + inversion numbering; subst. cbn [nested_numbered_field_copies].
     match goal with numbered_ok : nested_constructors_numbering _ _ children ?numbered_children |- _ =>
       pose (origin := generic_opening_origin Σ wfΣ owner md Γ heads ind u args container body nrec marker children
         bindings next (S next) numbered_children assumptions context_scope closed declared single independent zero
         parameters prefix count children_ok numbered_ok)
     end.
     pose (copy := {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args;
                      nncopy_marker := marker; nncopy_constructors := numbered0 |}).
     destruct (generic_material_capture_total Σ owner md copy origin
       external (protected next) external_scope) as [sources mask computed].
     pose (inside := generic_copy_head_bindings copy (mkInd target (#|md.(ind_bodies)|+next)) target_instance mask external).
     assert (inside_scope : forallb (closedn #|Γ|) (nested_head_capture_roots inside)).
     { eapply nested_self_binding_scope; [exact computed|exact external_scope]. }
     constructor.
     * exists origin, external. exact {| gmcp_sources := sources; gmcp_mask := mask; gmcp_computed := computed |}.
     * assert (walk : forall cds cs,
         All2 (fun cd child => ∑ abstracted,
           abstract_nested_constructor Σ ind marker (abstract_ind_instance container) nrec
             (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
             (smash_context [] container.(ind_params))
             (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
           generic_container_expansion Σ owner md ((marker,u)::heads) Γ marker u
             (nested_generic_constructor_instance u nrec args container body abstracted) child)%type cds cs ->
         All (fun cd => closedn container.(ind_npars)
           (nested_constructor_source ind.(inductive_mind) container body cd)) cds ->
         forall start numbered, nested_constructors_numbering (((marker,u),next)::bindings) start cs numbered ->
         All generic_material_lexical_copy_plan (nested_numbered_constructors_copies numbered)).
       { intros cds cs checked. revert cds cs checked. fix loop 3.
         intros cds cs checked scopes start numbered numbered_ok.
         destruct checked as [|cd c cds cs [abstracted [abstraction expanded]] tail].
         - inversion numbered_ok; subst. constructor.
         - pose (source_scope := nested_lexical_all_head scopes).
           pose (scopes_tail := nested_lexical_all_tail scopes).
           inversion numbered_ok as [|? ? ? ? first others first_numbered others_numbered]; subst.
           cbn. apply All_app_inv.
           + eapply generic_material_lexical_constructor; [exact expanded|exact assumptions|exact context_scope| |exact first_numbered|exact inside_scope].
             eapply nested_generic_constructor_scoped; [exact prefix|exact (gco_enough _ _ _ _ origin)|exact parameters|
               exact (gco_parameters_scoped _ _ _ _ origin)| |exact closed].
             eapply nested_constructor_abstraction_closed; eassumption.
           + eapply loop; eassumption.
       }
       eapply walk; [exact children_ok| |eassumption].
       pose proof (nested_copy_sources_scoped Σ wfΣ _ _ _ _ declared zero parameters count) as scoped.
       rw length_firstn (Nat.min_l _ _ (gco_enough _ _ _ _ origin)) in scoped. exact scoped.
   + inversion numbering; subst. cbn [nested_numbered_field_copies].
     eapply generic_material_lexical_field; [exact expanded|exact assumptions|exact context_scope| |eassumption|exact external_scope].
     cbn in term_scope. exact term_scope.
   + inversion numbering; subst. cbn [nested_numbered_field_copies].
     eapply generic_material_lexical_field; [exact expanded|exact assumptions|exact context_scope| |eassumption|exact external_scope].
     cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
 - destruct expanded as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c expanded |heads Γ marker u t reduct c reduced expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering external external_scope.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn. apply All_app_inv.
     * eapply generic_material_lexical_field; [exact field_ok|exact assumptions|exact context_scope| |eassumption|exact external_scope].
       cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
     * eapply generic_material_lexical_constructor with (external := nested_lift_head_bindings 1 external);
         [exact rest_ok|constructor; [reflexivity|exact assumptions]| | |eassumption|].
       -- rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
          cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
       -- cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
       -- cbn. rw -Nat.add_1_r. now apply nested_lift_head_scope.
   + eapply generic_material_lexical_constructor; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact external_scope].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply generic_material_lexical_constructor; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact external_scope].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
Defined.

Definition generic_material_lexical_forest expanded numbered next :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 All2 (fun source c => generic_container_expansion Σ owner md [] []
    (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
    (nested_block_constructor_sources md) expanded ->
 nested_constructors_numbering [] next expanded numbered ->
 All generic_material_lexical_copy_plan (nested_numbered_constructors_copies numbered).
Proof.
 intros scopes sources. revert numbered next scopes.
 induction sources as [|source expanded sources forest checked rest IH];
   intros numbered next scopes numbering; inversion numbering; subst.
 - constructor.
 - pose (scoped := nested_lexical_all_head scopes).
   pose (scopes_tail := nested_lexical_all_tail scopes). cbn. apply All_app_inv.
   + eapply generic_material_lexical_constructor with (external := nested_original_head_bindings
       owner (abstract_ind_instance md) target target_instance #|md.(ind_bodies)|);
       [exact checked|constructor|reflexivity|exact scoped|eassumption|].
     rw nested_original_head_roots. reflexivity.
   + eapply IH; eassumption.
Defined.
Theorem generic_material_lexical_capture_block :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All generic_material_lexical_copy_plan (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_number_block Σ owner md positive) as [expanded [numbered [sources numbering]]].
 exists expanded, numbered. split; [now split|].
 exact (generic_material_lexical_forest expanded numbered 0 scopes sources numbering).
Defined.
End Planning.


Definition generic_material_lexical_capture_checked_block {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect} (base : global_env) (wfbase : wf base)
 (owner target : kername) (md : mutual_inductive_body) (target_instance : Instance.t)
 (protected : nat -> nat -> bool)
 (fresh : fresh_global owner base.(declarations))
 (universes : on_udecl base.(universes) md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (base,md.(ind_universes)) owner md)
 (positive : generic_block_positive (base,md.(ind_universes)) owner md) :=
 generic_material_lexical_capture_block (base,md.(ind_universes)) wfbase owner target md target_instance protected
   (nested_checked_constructor_scopes base wfbase owner md fresh universes checked) positive.
