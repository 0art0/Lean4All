(* Distributed under the terms of the MIT license. *)
(** Certificate-directed source selection for arbitrary accepted constructors.
    Reduction and let witnesses are retained in the selection relation. Nested
    leaves carry the original opening obligations; no fresh marker, capture
    telescope, or specialized-copy number is guessed here. This is the first
    translation pass, not a completed mutualization algorithm. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Selection.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Record nested_opening_request := {
 nor_context : context;
 nor_ind : inductive;
 nor_instance : Instance.t;
 nor_arguments : list term;
 nor_block : mutual_inductive_body;
 nor_body : one_inductive_body;
 nor_uniform : nat;
 nor_declared : declared_inductive Σ nor_ind nor_block nor_body;
 nor_single : nor_block.(ind_bodies) = [nor_body];
 nor_indices : nested_indices_nonrecursive owner nor_instance nor_block.(ind_params)
   (firstn nor_block.(ind_npars) nor_arguments) nor_body;
 nor_index : nor_ind.(inductive_ind) = 0;
 nor_foreign : nor_ind.(inductive_mind) <> owner;
 nor_parameters : nor_block.(ind_npars) = context_assumptions nor_block.(ind_params);
 nor_bounded : nor_uniform <= nor_block.(ind_npars);
 nor_arity : #|nor_arguments| = ind_realargs nor_body;
 nor_suffix : All (no_block_occ owner nor_context) (skipn nor_uniform nor_arguments);
 nor_scoped : closedn #|nor_context| (tInd nor_ind nor_instance nor_arguments);
 nor_captures : nested_capture_free Σ nor_context (tInd nor_ind nor_instance nor_arguments);
 nor_open : forall marker,
   lookup_env Σ marker.(inductive_mind) = None ->
   marker.(inductive_mind) <> owner -> marker.(inductive_ind) = 0 ->
   All (no_ind_occ marker.(inductive_mind)) nor_arguments ->
   All (fun cd => no_ind_occ marker.(inductive_mind)
     (nested_constructor_source nor_ind.(inductive_mind) nor_block nor_body cd)) nor_body.(ind_ctors) ->
   All (fun cd => ∑ abstracted,
     comparison_abstract_nested_constructor (convSpec0 typing)
       (Σ.1, nor_block.(ind_universes)) nor_ind marker (abstract_ind_instance nor_block) nor_uniform
       (firstn nor_uniform (to_extended_list (smash_context [] nor_block.(ind_params))))
       (smash_context [] nor_block.(ind_params))
       (nested_constructor_source nor_ind.(inductive_mind) nor_block nor_body cd) abstracted *
     comparison_positive_container (convSpec0 typing) Σ owner md [(marker,nor_instance)]
       (nor_context ,,, nested_open_context nor_instance nor_block nor_uniform nor_arguments) marker nor_instance
       (nested_constructor_instance nor_instance (nested_open_arguments nor_block nor_uniform nor_arguments) abstracted)) nor_body.(ind_ctors)
}.

Inductive nested_selected_field :=
| nsf_constant (t : term)
| nsf_recursive (i : nat) (args : list term)
| nsf_product (na : aname) (sA sB : sort) (A : term) (B : nested_selected_field)
| nsf_nested (request : nested_opening_request).

Inductive nested_field_selection : context -> term -> nested_selected_field -> Type :=
| nfs_constant Γ t : no_block_occ owner Γ t -> nested_field_selection Γ t (nsf_constant t)
| nfs_recursive Γ i args body :
 nth_error md.(ind_bodies) i = Some body -> #|args| = ind_realargs body ->
 All (no_block_occ owner Γ) args ->
 nested_field_selection Γ (tInd (mkInd owner i) (abstract_ind_instance md) args) (nsf_recursive i args)
| nfs_product Γ na sA sB A B selected : no_block_occ owner Γ A ->
 nested_field_selection (vass na sA A :: Γ) B selected ->
 nested_field_selection Γ (tProd na sA sB A B) (nsf_product na sA sB A selected)
| nfs_let Γ na s b A B T selected : nested_field_selection Γ (subst [b] 0 B) selected ->
 nested_field_selection Γ (tLetIn na s b A B T) selected
| nfs_reduction Γ t reduct selected : positivity_red Σ Γ t reduct ->
 nested_field_selection Γ reduct selected -> nested_field_selection Γ t selected
| nfs_nested request : nested_field_selection request.(nor_context)
 (tInd request.(nor_ind) request.(nor_instance) request.(nor_arguments)) (nsf_nested request)
| nfs_up Γ s s' A selected : nested_field_selection Γ A selected ->
 nested_field_selection Γ (tUp s s' A) selected
| nfs_upA Γ T s' f selected : nested_field_selection Γ f selected ->
 nested_field_selection Γ (tUpA T s' f) selected.

Theorem nested_select_positive_argument rootΓ root :
 comparison_positive_argument (convSpec0 typing) Σ owner md [] rootΓ root ->
 ∑ selected, nested_field_selection rootΓ root selected.
Proof.
 assert (extract : forall heads Γ t, heads = [] ->
   comparison_positive_argument (convSpec0 typing) Σ owner md heads Γ t ->
   ∑ selected, nested_field_selection Γ t selected).
 { fix extract 5. intros heads0 Γ0 t0 empty positive.
   destruct positive as
    [heads Γ t free | heads Γ args ind body count free current |
     heads Γ na sA sB A B free positive | heads Γ na s b A B T positive |
     heads Γ t reduct reduction positive | heads Γ ind u args member free |
     heads Γ ind u args container body nrec declared single indices index foreign parameters bounded arity absent scoped captures opened |
     heads Γ s s' A positive | heads Γ T s' f positive]; subst heads.
   - exists (nsf_constant t). now constructor.
   - destruct current as [same found]. destruct ind as [name i]; cbn in same, found. subst name.
     exists (nsf_recursive i args). eapply nfs_recursive; try eassumption. exact (All_impl free (fun _ h => unbox h)).
   - destruct (extract _ _ _ eq_refl positive) as [selected evidence].
     exists (nsf_product na sA sB A selected). now constructor.
   - destruct (extract _ _ _ eq_refl positive) as [selected evidence].
     exists selected. now apply nfs_let.
   - destruct (extract _ _ _ eq_refl positive) as [selected evidence].
     exists selected. eapply nfs_reduction; eassumption.
   - contradiction.
   - unshelve epose (request := {| nor_context := Γ; nor_ind := ind; nor_instance := u;
       nor_arguments := args; nor_block := container; nor_body := body; nor_uniform := nrec;
       nor_declared := declared; nor_single := single; nor_indices := indices; nor_index := index;
       nor_foreign := foreign; nor_parameters := parameters; nor_bounded := bounded;
       nor_arity := arity; nor_suffix := All_impl absent (fun _ h => unbox h); nor_scoped := scoped;
       nor_captures := captures; nor_open := _ |}).
     { intros marker missing different zero arguments sources.
       exact (opened marker missing different zero All_nil (All_impl arguments (fun _ h => box h)) (All_impl sources (fun _ h => box h))). }
     exists (nsf_nested request). exact (nfs_nested request).
   - destruct (extract _ _ _ eq_refl positive) as [selected evidence].
     exists selected. now apply nfs_up.
   - destruct (extract _ _ _ eq_refl positive) as [selected evidence].
     exists selected. now apply nfs_upA.
 }
 exact (extract [] rootΓ root eq_refl).
Qed.

Lemma nested_selected_argument_positive Γ t selected : nested_field_selection Γ t selected ->
 comparison_positive_argument (convSpec0 typing) Σ owner md [] Γ t.
Proof.
 induction 1.
 - now constructor.
 - eapply cpa_recursive; [eassumption|eapply All_impl; [eassumption|intros; constructor; assumption]|split; [reflexivity|eassumption]].
 - now apply cpa_product.
 - now apply cpa_let.
 - eapply cpa_reduction; eassumption.
 - destruct request. cbn in *. eapply cpa_nested; try eassumption.
   all: try exact (All_impl nor_suffix0 (fun _ h => box h)).
   intros marker missing different zero active arguments sources.
   exact (nor_open0 marker missing different zero (All_impl arguments (fun _ h => unbox h)) (All_impl sources (fun _ h => unbox h))).
 - now apply cpa_up.
 - now apply cpa_upA.
Qed.

Inductive nested_selected_constructor :=
| nsc_result (args : list term)
| nsc_argument (na : aname) (sA sB : sort) (field : nested_selected_field) (rest : nested_selected_constructor).
Inductive nested_constructor_selection (result : nat) : context -> term -> nested_selected_constructor -> Type :=
| ncs_result Γ args : All (no_block_occ owner Γ) args ->
 nested_constructor_selection result Γ (tInd (mkInd owner result) (abstract_ind_instance md) args) (nsc_result args)
| ncs_argument Γ na sA sB A B field rest :
 nested_field_selection Γ A field -> nested_constructor_selection result (vass na sA A :: Γ) B rest ->
 nested_constructor_selection result Γ (tProd na sA sB A B) (nsc_argument na sA sB field rest)
| ncs_let Γ na s b A B T selected : nested_constructor_selection result Γ (subst [b] 0 B) selected ->
 nested_constructor_selection result Γ (tLetIn na s b A B T) selected.
Theorem nested_select_positive_constructor result Γ t :
 comparison_positive_constructor (convSpec0 typing) Σ owner md result Γ t ->
 ∑ selected, nested_constructor_selection result Γ t selected.
Proof.
 induction 1.
 - exists (nsc_result args). constructor. eapply All_impl; [eassumption|intros ? []; assumption].
 - destruct (nested_select_positive_argument _ _ c) as [field hf].
   destruct IHX as [rest hr]. exists (nsc_argument na sA sB field rest). now constructor.
 - destruct IHX as [selected hs]. exists selected. now apply ncs_let.
Qed.
Lemma nested_selected_constructor_positive result Γ t selected :
 nested_constructor_selection result Γ t selected ->
 comparison_positive_constructor (convSpec0 typing) Σ owner md result Γ t.
Proof.
 induction 1.
 - constructor. eapply All_impl; [eassumption|intros; constructor; assumption].
 - apply cpc_outer_product; [eapply nested_selected_argument_positive; eassumption|assumption].
 - now apply cpc_outer_let.
Qed.

(** Read the production certificates directly out of declaration validation.
    These theorems apply to every constructor in an arbitrary checked block. *)
Lemma nested_select_checked_constructors result body indices constructors levels :
 All2 (on_constructor (lift_typing typing) Σ owner md result body indices) constructors levels ->
 All (fun cd => ∑ selected, nested_constructor_selection result [] cd.(cstr_type) selected) constructors.
Proof.
 induction 1 as [|cd ss cds levels checked rest IH]; constructor; [|exact IH].
 apply nested_select_positive_constructor. exact (on_ctype_positive checked).
Qed.
Theorem nested_select_checked_block : on_inductive (lift_typing typing) Σ owner md ->
 Alli (fun result body => All (fun cd => ∑ selected,
   nested_constructor_selection result [] cd.(cstr_type) selected) body.(ind_ctors)) 0 md.(ind_bodies).
Proof.
 intro checked. eapply Alli_impl; [exact (onInductives checked)|].
 intros result body valid. eapply nested_select_checked_constructors. exact (onConstructors valid).
Qed.

(** Only the uniformly fixed prefix disappears. Remaining parameters become
    indices, as in the marker application produced by [canc_recursive].
    Copy/capture assignment is deliberately a separate pass. This total map
    makes no assertion that an arbitrary assignment is well typed or valid. *)
Context (assign : nested_opening_request -> list term * nat).
Fixpoint nested_materialize_field selected : nested_field_view :=
 match selected with
 | nsf_constant t => nfv_constant t
 | nsf_recursive i args => nfv_recursive i args
 | nsf_product na sA sB A B => nfv_product na sA sB A (nested_materialize_field B)
 | nsf_nested request => nfv_container request.(nor_ind) request.(nor_instance)
     (firstn request.(nor_uniform) request.(nor_arguments)) (assign request).1
     (skipn request.(nor_uniform) request.(nor_arguments)) (assign request).2
 end.
Fixpoint nested_materialize_constructor selected : nested_constructor_view :=
 match selected with
 | nsc_result args => ncv_result args
 | nsc_argument na sA sB field rest => ncv_argument na sA sB (nested_materialize_field field)
     (nested_materialize_constructor rest)
 end.
End Selection.

Arguments nor_context {cf gc Σ owner md} _.
Arguments nor_ind {cf gc Σ owner md} _.
Arguments nor_instance {cf gc Σ owner md} _.
Arguments nor_arguments {cf gc Σ owner md} _.
Arguments nor_block {cf gc Σ owner md} _.
Arguments nor_body {cf gc Σ owner md} _.
Arguments nor_uniform {cf gc Σ owner md} _.
Arguments nor_foreign {cf gc Σ owner md} _.
