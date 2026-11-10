(* Distributed under the terms of the MIT license. *)
(** Recover the checked source and scoped local context of every numbered copy,
    then prune its captures using the actual opening arguments. This preserves
    instantiated constructor syntax; typing strengthening and removal of
    recursive dependencies are separate obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICOnFreeVars PCUICClosedTyp
 PCUICGuardSpecification PCUICCaseInstantiation PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import NestedFreshMarkers NestedPositivityExpansion NestedExpansionNumbering NestedCapturePruning NestedCaptureOpening NestedCaptureMinimality NestedCaptureNonrecursive.
From MetaRocq.SetModel Require Export NestedCaptureSourceScope.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma nested_assumption_context_All Γ : assumption_context Γ -> All (fun d => d.(decl_body) = None) Γ.
Proof.
 induction Γ as [|d Γ IH]; intro h; constructor.
 - inversion h; subst; reflexivity.
 - apply IH. inversion h; assumption.
Qed.
Lemma nested_open_context_assumptions u container nrec args :
 All (fun d => d.(decl_body) = None) (nested_open_context u container nrec args).
Proof.
 unfold nested_open_context. apply nested_assumption_context_All, assumption_context_subst_ctx.
 pose proof (nested_assumption_context_All _ (assumption_context_smash_nil container.(ind_params))) as smashed.
 apply (All_firstn (n := container.(ind_npars) - nrec)) in smashed.
 move: smashed. generalize (firstn (container.(ind_npars) - nrec) (smash_context [] container.(ind_params))) as L.
 induction 1 as [|d Δ none rest IH]; cbn; [constructor|].
 destruct d as [na [b|] ty sd]; cbn in *; [discriminate|]. constructor. exact IH.
Qed.
Lemma nested_open_context_scoped {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) ind container body u nrec args n :
 declared_inductive Σ ind container body -> container.(ind_npars) = context_assumptions container.(ind_params) ->
 nrec <= container.(ind_npars) -> nrec <= #|args| -> forallb (closedn n) args ->
 closedn_ctx n (nested_open_context u container nrec args).
Proof.
 intros declared parameters prefix enough closed.
 have params_scope : closedn_ctx 0 (smash_context [] container.(ind_params)).
 { apply closedn_ctx_spec. apply (closed_smash_context_unfold 0 _).
   apply closedn_ctx_spec. exact (declared_inductive_closed_params (wfΣ := wfΣ) declared). }
 rw -(firstn_skipn (container.(ind_npars) - nrec) (smash_context [] container.(ind_params))) in params_scope.
 change (firstn ?k ?l ++ skipn ?k ?l) with (skipn k l ,,, firstn k l) in params_scope.
 rw closedn_ctx_app in params_scope. move/andP: params_scope=> [_ top].
 rw length_skipn smash_context_length -parameters in top.
 unfold nested_open_context.
 replace n with (n + 0) by lia. apply closedn_ctx_subst.
 - rw closedn_subst_instance_context List.length_rev length_firstn (Nat.min_l _ _ enough).
   eapply closedn_ctx_upwards; [exact top|]. cbn. lia.
 - rw forallb_rev. apply All_forallb, All_firstn, forallb_All. exact closed.
Qed.

Section Origins.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Record nested_copy_origin (copy : nested_numbered_copy) := {
 nco_context : context;
 nco_heads : list nesting_head;
 nco_context_assumptions : All (fun d => d.(decl_body) = None) nco_context;
 nco_context_scoped : closedn_ctx 0 nco_context;
 nco_arguments_scoped : forallb (closedn #|nco_context|) copy.(nncopy_arguments);
 nco_block : mutual_inductive_body;
 nco_body : one_inductive_body;
 nco_uniform : nat;
 nco_declared : declared_inductive Σ copy.(nncopy_ind) nco_block nco_body;
 nco_single : nco_block.(ind_bodies) = [nco_body];
 nco_indices : nested_indices_nonrecursive owner copy.(nncopy_instance) nco_block.(ind_params)
   (firstn nco_block.(ind_npars) copy.(nncopy_arguments)) nco_body;
 nco_constructors : All2 (fun cd child => ∑ abstracted,
   (closedn #|firstn nco_block.(ind_npars) copy.(nncopy_arguments)| abstracted = true) *
   comparison_abstract_nested_constructor (convSpec0 typing)
     (Σ.1,nco_block.(ind_universes)) copy.(nncopy_ind) copy.(nncopy_marker)
     (abstract_ind_instance nco_block) nco_uniform
     (firstn nco_uniform (to_extended_list (smash_context [] nco_block.(ind_params))))
     (smash_context [] nco_block.(ind_params))
     (nested_constructor_source copy.(nncopy_ind).(inductive_mind) nco_block nco_body cd) abstracted *
   nested_container_expansion Σ owner md ((copy.(nncopy_marker),copy.(nncopy_instance))::nco_heads)
     (nco_context ,,, nested_open_context copy.(nncopy_instance) nco_block nco_uniform copy.(nncopy_arguments))
     copy.(nncopy_marker) copy.(nncopy_instance)
     (nested_constructor_instance copy.(nncopy_instance)
       (nested_open_arguments nco_block nco_uniform copy.(nncopy_arguments)) abstracted)
     (nested_numbered_constructor_erase child))%type nco_body.(ind_ctors) copy.(nncopy_constructors);
 nco_capture_free : nested_capture_free Σ nco_context
   (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments))
}.

Context {gcc : GuardCheckerCorrect} (wfΣ : wf Σ).

(** The same traversal, carrying an invariant [Inv] of the expanded (context,
    term) pairs from the root to every copy origin.  [Inv] is abstract: the
    supported fragment instantiates it with its syntactic restriction
    ([NestedFaithfulExpansion.v]); a later generalisation only has to supply
    another [expansion_invariant]. *)
Section InvariantOrigins.
Context (Inv : context -> term -> Type).
Record expansion_invariant : Type := {
 ei_product {Γ na sA sB A B} : Inv Γ (tProd na sA sB A B) -> Inv (vass na sA A :: Γ) B;
 ei_domain {Γ na sA sB A B} : Inv Γ (tProd na sA sB A B) -> Inv Γ A;
 ei_let {Γ na s b A B T} : Inv Γ (tLetIn na s b A B T) -> Inv Γ (subst [b] 0 B);
 ei_reduction {Γ t reduct} : positivity_red Σ Γ t reduct -> Inv Γ t -> Inv Γ reduct;
 ei_up {Γ s s' A} : Inv Γ (tUp s s' A) -> Inv Γ A;
 ei_upA {Γ T s' f} : Inv Γ (tUpA T s' f) -> Inv Γ f;
 ei_open {heads Γ ind u args container body nrec marker} :
   declared_inductive Σ ind container body ->
   container.(ind_npars) = context_assumptions container.(ind_params) -> nrec <= container.(ind_npars) ->
   #|args| = ind_realargs body ->
   specialization_marker_fresh Σ.1 owner heads args
     (map (nested_constructor_source ind.(inductive_mind) container body) body.(ind_ctors)) marker ->
   Inv Γ (tInd ind u args) ->
   All (fun cd => forall abstracted,
     comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
       (abstract_ind_instance container) nrec
       (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
       (smash_context [] container.(ind_params))
       (nested_constructor_source ind.(inductive_mind) container body cd) abstracted ->
     Inv (Γ ,,, nested_open_context u container nrec args)
       (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)) body.(ind_ctors)
}.
Context (inv : expansion_invariant).
Definition nested_inv_origin copy := ∑ origin : nested_copy_origin copy,
 Inv (nco_context _ origin) (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments)).
Fixpoint nested_field_copy_origins_inv heads Γ t f
 (expanded : nested_field_expansion Σ owner md heads Γ t f) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ ->
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_field_numbering bindings next f numbered -> Inv Γ t ->
 All (fun entry => nested_inv_origin entry.2) (nested_numbered_field_copies numbered)
with nested_constructor_copy_origins_inv heads Γ marker u t c
 (expanded : nested_container_expansion Σ owner md heads Γ marker u t c) {struct expanded} :
 All (fun d => d.(decl_body) = None) Γ ->
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forall bindings next numbered, nested_constructor_numbering bindings next c numbered -> Inv Γ t ->
 All (fun entry => nested_inv_origin entry.2) (nested_numbered_constructor_copies numbered).
Proof.
 - destruct expanded as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent expanded |
    heads Γ na s b A B T f expanded |heads Γ t reduct f reduced expanded |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed capture_free fresh children_ok |
    heads Γ s s' A f expanded |heads Γ T s' A f expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering inv_t.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn.
     eapply nested_field_copy_origins_inv; [exact expanded|constructor; [reflexivity|exact assumptions]| | |eassumption|exact (ei_product inv inv_t)].
     * rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
       move/andP: absent=> [scoped _]. exact scoped.
     * cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
   + eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_let inv inv_t)].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_reduction inv reduced inv_t)].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
   + inversion numbering; subst.
     cbn [nested_numbered_field_copies].
     pose proof (nested_copy_sources_scoped Σ wfΣ _ _ _ _ declared zero parameters count) as sources_scope.
     have enough : container.(ind_npars) <= #|args|.
     { rw count (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared) -parameters. cbn. lia. }
     have open_length : #|firstn container.(ind_npars) args| = #|nested_open_arguments container nrec args|.
     { rw nested_open_arguments_length //. rw length_firstn. lia. }
     have open_assumptions : All (fun d => d.(decl_body) = None) (Γ ,,, nested_open_context u container nrec args).
     { apply All_app_inv; [|exact assumptions]. apply nested_open_context_assumptions. }
     have open_scope : closedn_ctx 0 (Γ ,,, nested_open_context u container nrec args).
     { rw closedn_ctx_app. apply/andP; split; [exact context_scope|].
       eapply nested_open_context_scoped; [exact wfΣ|exact declared|exact parameters|exact prefix|lia|].
       move: closed => /= closed. exact closed. }
     have open_closed : forallb (closedn #|Γ ,,, nested_open_context u container nrec args|)
       (nested_open_arguments container nrec args).
     { rw app_context_length nested_open_context_length //.
       apply nested_open_arguments_closed. move: closed => /= closed. exact closed. }
     (* Traverse source constructors and their numbered expansions together. *)
     pose proof (ei_open inv declared parameters prefix count fresh inv_t) as children_inv.
     assert (children_origins : forall cds cs,
       All (fun cd => closedn #|firstn container.(ind_npars) args|
         (nested_constructor_source ind.(inductive_mind) container body cd)) cds ->
       All (fun cd => forall abstracted,
         comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted ->
         Inv (Γ ,,, nested_open_context u container nrec args)
           (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)) cds ->
       All2 (fun cd child => ∑ abstracted,
         comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
         nested_container_expansion Σ owner md ((marker,u)::heads) (Γ ,,, nested_open_context u container nrec args) marker u
           (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted) child)%type cds cs ->
       forall start numbered, nested_constructors_numbering (((marker,u),next)::bindings) start cs numbered ->
       (All2 (fun cd child => ∑ abstracted,
         (closedn #|firstn container.(ind_npars) args| abstracted = true) *
         comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,container.(ind_universes)) ind marker
           (abstract_ind_instance container) nrec
           (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
           (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
         nested_container_expansion Σ owner md ((marker,u)::heads) (Γ ,,, nested_open_context u container nrec args) marker u
           (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)
           (nested_numbered_constructor_erase child))%type cds numbered *
        All (fun entry => nested_inv_origin entry.2) (nested_numbered_constructors_copies numbered))%type).
     { intros cds cs scopes invs checked. revert cds cs checked scopes invs. fix loop 3.
       intros cds cs checked scopes invs start numbered numbered_ok.
       destruct checked as [|cd c cds cs [abstracted [abstraction expanded]] tail].
       - inversion numbered_ok; subst. split; constructor.
       - inversion scopes as [|? ? source_scope scopes_tail]; subst.
         inversion invs as [|? ? inv_head invs_tail]; subst.
         inversion numbered_ok as [|? ? ? ? first others first_numbered others_numbered]; subst.
         destruct (loop _ _ tail scopes_tail invs_tail _ _ others_numbered) as [sources origins].
         split.
         + constructor; [|exact sources]. exists abstracted. split.
           * split; [eapply nested_comparison_abstraction_closed; eassumption|exact abstraction].
           * rw ((proj1 (proj2 nested_numbering_erases)) _ _ _ _ first_numbered). exact expanded.
         + cbn. apply All_app_inv; [|exact origins].
           eapply nested_constructor_copy_origins_inv; [exact expanded|exact open_assumptions|exact open_scope| |exact first_numbered|exact (inv_head abstracted abstraction)].
           eapply nested_comparison_constructor_instance_closed; [exact abstraction| |exact open_closed].
           rw -open_length. exact source_scope.
     }
     match goal with numbered_ok : nested_constructors_numbering _ _ children ?numbered_children |- _ =>
       destruct (children_origins _ _ sources_scope children_inv children_ok _ _ numbered_ok) as [sources origins]
     end.
     constructor; [|exact origins].
     refine (existT _ (@Build_nested_copy_origin
       {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args;
          nncopy_marker := marker; nncopy_constructors := numbered0 |}
       Γ heads assumptions context_scope closed container body nrec declared single independent sources capture_free) inv_t).
   + inversion numbering; subst. cbn.
     eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |eassumption|exact (ei_up inv inv_t)].
     exact term_scope.
   + inversion numbering; subst. cbn.
     eapply nested_field_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |eassumption|exact (ei_upA inv inv_t)].
     cbn in term_scope. now move/andP: term_scope=> [_ term_scope].
 - destruct expanded as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c expanded |heads Γ marker u t reduct c reduced expanded];
    intros assumptions context_scope term_scope bindings next numbered numbering inv_t.
   + inversion numbering; subst. constructor.
   + inversion numbering; subst. cbn.
     apply All_app_inv.
     * eapply nested_field_copy_origins_inv; [exact field_ok|exact assumptions|exact context_scope| |eassumption|exact (ei_domain inv inv_t)].
       cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
     * eapply nested_constructor_copy_origins_inv; [exact rest_ok|constructor; [reflexivity|exact assumptions]| | |eassumption|exact (ei_product inv inv_t)].
       -- rw closedn_ctx_cons. apply/andP; split; [exact context_scope|].
          cbn in term_scope. move/andP: term_scope=> [scoped _]. exact scoped.
       -- cbn in term_scope. move/andP: term_scope=> [_ scoped]. exact scoped.
   + eapply nested_constructor_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_let inv inv_t)].
     exact (nested_capture_let_scoped _ _ _ _ _ _ _ term_scope).
   + eapply nested_constructor_copy_origins_inv; [exact expanded|exact assumptions|exact context_scope| |exact numbering|exact (ei_reduction inv reduced inv_t)].
     exact (positivity_reduction_closed _ _ _ _ reduced _ term_scope).
Defined.
End InvariantOrigins.

Definition nested_unit_invariant : expansion_invariant (fun _ _ => unit).
Proof.
 constructor; intros; try exact tt.
 match goal with |- All _ ?l => generalize l end.
 intro l. induction l as [|? ? IH]; constructor; [intros; exact tt|exact IH].
Defined.

Definition nested_field_copy_origins heads Γ t f
 (expanded : nested_field_expansion Σ owner md heads Γ t f)
 (assumptions : All (fun d => d.(decl_body) = None) Γ)
 (context_scope : closedn_ctx 0 Γ) (term_scope : closedn #|Γ| t)
 bindings next numbered (numbering : nested_field_numbering bindings next f numbered) :
 All (fun entry => nested_copy_origin entry.2) (nested_numbered_field_copies numbered) :=
 All_impl (nested_field_copy_origins_inv _ nested_unit_invariant heads Γ t f expanded assumptions
   context_scope term_scope bindings next numbered numbering tt) (fun _ o => projT1 o).

Definition nested_constructor_copy_origins heads Γ marker u t c
 (expanded : nested_container_expansion Σ owner md heads Γ marker u t c)
 (assumptions : All (fun d => d.(decl_body) = None) Γ)
 (context_scope : closedn_ctx 0 Γ) (term_scope : closedn #|Γ| t)
 bindings next numbered (numbering : nested_constructor_numbering bindings next c numbered) :
 All (fun entry => nested_copy_origin entry.2) (nested_numbered_constructor_copies numbered) :=
 All_impl (nested_constructor_copy_origins_inv _ nested_unit_invariant heads Γ marker u t c expanded
   assumptions context_scope term_scope bindings next numbered numbering tt) (fun _ o => projT1 o).


Definition nested_copy_abstraction copy (origin : nested_copy_origin copy) cd abstracted :=
 comparison_abstract_nested_constructor (convSpec0 typing)
   (Σ.1,(nco_block _ origin).(ind_universes)) copy.(nncopy_ind) copy.(nncopy_marker)
   (abstract_ind_instance (nco_block _ origin)) (nco_uniform _ origin)
   (firstn (nco_uniform _ origin)
     (to_extended_list (smash_context [] (nco_block _ origin).(ind_params))))
   (smash_context [] (nco_block _ origin).(ind_params))
   (nested_constructor_source copy.(nncopy_ind).(inductive_mind)
     (nco_block _ origin) (nco_body _ origin) cd) abstracted.
Definition nested_copy_child_expansion copy (origin : nested_copy_origin copy) child abstracted :=
 nested_container_expansion Σ owner md ((copy.(nncopy_marker),copy.(nncopy_instance))::nco_heads _ origin)
   (nco_context _ origin ,,, nested_open_context copy.(nncopy_instance) (nco_block _ origin)
     (nco_uniform _ origin) copy.(nncopy_arguments))
   copy.(nncopy_marker) copy.(nncopy_instance)
   (nested_constructor_instance copy.(nncopy_instance)
     (nested_open_arguments (nco_block _ origin) (nco_uniform _ origin) copy.(nncopy_arguments)) abstracted)
   (nested_numbered_constructor_erase child).
Definition nested_copy_capture_certificate copy (origin : nested_copy_origin copy) mask :=
 All2 (fun cd child => ∑ abstracted,
   nested_copy_abstraction copy origin cd abstracted *
   nested_copy_child_expansion copy origin child abstracted *
   capture_instance_certificate mask (nco_context _ origin) copy.(nncopy_instance)
     (firstn (nco_block _ origin).(ind_npars) copy.(nncopy_arguments)) abstracted)%type
   (nco_body _ origin).(ind_ctors) copy.(nncopy_constructors).

Theorem nested_copy_capture_correct copy (origin : nested_copy_origin copy) protected mask :
 capture_prune (nco_context _ origin) copy.(nncopy_arguments) protected = Some mask ->
 nested_copy_capture_certificate copy origin mask.
Proof.
 intro computed. pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [dependencies roots] protection].
 assert (parameters : forallb (on_free_vars (capture_selected mask))
   (firstn (nco_block _ origin).(ind_npars) copy.(nncopy_arguments))).
 { apply All_forallb, All_firstn, forallb_All, roots. }
 pose proof (nco_constructors _ origin) as sources.
 unfold nested_copy_capture_certificate. eapply All2_impl; [exact sources|].
 intros cd child [abstracted [[scoped abstraction] expanded]].
 exists abstracted. split; [now split|].
 pose proof (capture_constructor_support _ copy.(nncopy_instance) _ _ parameters scoped) as support.
 unfold capture_instance_certificate. repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
 - now apply capture_constructor_instance.
Qed.

Definition nested_copy_capture_plan copy protected :=
 ∑ origin : nested_copy_origin copy, ∑ mask,
   (capture_prune (nco_context _ origin) copy.(nncopy_arguments) protected = Some mask) *
   nested_copy_capture_certificate copy origin mask.
Theorem nested_copy_capture_total copy (origin : nested_copy_origin copy) protected :
 nested_copy_capture_plan copy protected.
Proof.
 destruct (capture_prune_total _ _ protected (nco_context_scoped _ origin)
   (nco_arguments_scoped _ origin)) as [mask computed].
 exists origin, mask. split; [exact computed|]. now eapply nested_copy_capture_correct.
Defined.

(** Keep the successful capture plan even when nonrecursion is impossible.
    A negative assessment is a proved obstruction, not a typing rejection. *)
Definition nested_copy_capture_assessment copy (origin : nested_copy_origin copy) mask protected :=
 ((All (fun d => capture_block_free owner d) (capture_context mask (nco_context _ origin))) +
 (forall other, capture_check (nco_context _ origin) copy.(nncopy_arguments) protected other ->
   capture_only (capture_block_free owner) other (nco_context _ origin) = false))%type.
Definition nested_copy_capture_assessed_plan copy protected :=
 ∑ origin : nested_copy_origin copy, ∑ mask,
   (capture_prune (nco_context _ origin) copy.(nncopy_arguments) protected = Some mask) *
   nested_copy_capture_certificate copy origin mask *
   nested_copy_capture_assessment copy origin mask protected.
Theorem nested_copy_capture_assess_plan copy protected :
 nested_copy_capture_plan copy protected -> nested_copy_capture_assessed_plan copy protected.
Proof.
 intros [origin [mask [computed correct]]]. exists origin,mask.
 split; [now split|]. exact (capture_prune_nonrecursive_decision owner _ _ _ _ computed).
Defined.
End Origins.

Section CheckedCaptures.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (owner : kername) (md : mutual_inductive_body).
Let Σ := (base,md.(ind_universes)).

Lemma nested_numbered_block_origins expanded numbered next :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 All2 (fun source c => nested_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md) expanded ->
 nested_constructors_numbering [] next expanded numbered ->
 All (fun entry => nested_copy_origin Σ owner md entry.2)
   (nested_numbered_constructors_copies numbered).
Proof.
 intros scopes sources. revert next numbered scopes.
 induction sources as [|source c sources cs first rest IH]; intros next numbered scopes numbering.
 - inversion numbering; subst. constructor.
 - inversion scopes as [|? ? first_scope rest_scopes]; subst.
   inversion numbering as [|? ? ? ? first_numbered rest_numbered first_ok rest_ok]; subst.
   cbn. apply All_app_inv.
   + eapply (@nested_constructor_copy_origins cf gc Σ owner md gcc wfbase); [exact first|constructor|reflexivity|exact first_scope|exact first_ok].
   + exact (IH _ _ rest_scopes rest_ok).
Qed.

(** Capture masks are computed for every copy, with independently selectable
    protected variables. The original checked block supplies all scope premises. *)
Theorem nested_capture_checked_block
 (protected : nat -> nat -> bool) :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => nested_copy_capture_plan Σ owner md entry.2 (protected entry.1))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked.
 destruct (nested_number_checked_block Σ owner md checked) as [expanded [numbered [sources numbering]]].
 exists expanded, numbered. split; [now split|].
 pose proof (nested_checked_constructor_scopes base wfbase owner md fresh universes checked) as scopes.
 pose proof (nested_numbered_block_origins _ _ _ scopes sources numbering) as origins.
 eapply All_impl; [exact origins|]. intros entry origin.
 exact (nested_copy_capture_total Σ owner md entry.2 origin (protected entry.1)).
Defined.

Theorem nested_capture_checked_block_assessed (protected : nat -> nat -> bool) :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => nested_copy_capture_assessed_plan Σ owner md entry.2 (protected entry.1))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked.
 destruct (nested_capture_checked_block protected fresh universes checked)
   as [expanded [numbered [[sources assigned] plans]]].
 exists expanded,numbered. split; [now split|].
 eapply All_impl; [exact plans|]. intros entry plan. now apply nested_copy_capture_assess_plan.
Defined.
End CheckedCaptures.
