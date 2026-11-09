(* Distributed under the terms of the MIT license. *)
(** Declaration assembly from explicit specialization views. Shared parameters
    are retained as parameters; captures precede the old indices. Telescopes
    contain assumptions (source lets must be expanded before making a view).
    Sort annotations are recomputed when constructor telescopes are assembled.
    This is not yet a translation from well-typed source declarations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Record nested_binder := { nb_name : aname; nb_sort : sort; nb_type : term }.
Definition nested_binder_decl b := vass b.(nb_name) b.(nb_sort) b.(nb_type).
Definition nested_binders_context bs := List.rev (map nested_binder_decl bs).
Fixpoint nested_binders_sort bs s :=
 match bs with [] => s | b :: bs => Sort.sort_of_product b.(nb_sort) (nested_binders_sort bs s) end.
Fixpoint nested_binders_product bs s t :=
 match bs with [] => t | b :: bs => tProd b.(nb_name) b.(nb_sort)
   (nested_binders_sort bs s) b.(nb_type) (nested_binders_product bs s t) end.
Lemma nested_binders_sort_correct bs s :
 nested_binders_sort bs s = it_sort_of_prod (nested_binders_context bs) s.
Proof.
 induction bs; [reflexivity|]. unfold nested_binders_context in *. cbn [map List.rev nested_binders_sort nested_binders_product].
 rw it_sort_of_prod_app. cbn. now rw IHbs.
Qed.
Lemma nested_binders_product_correct bs s t :
 nested_binders_product bs s t = it_mkProd_or_LetIn (nested_binders_context bs) s t.
Proof.
 induction bs; [reflexivity|]. unfold nested_binders_context in *. cbn [map List.rev nested_binders_sort nested_binders_product].
 rw it_mkProd_or_LetIn_app. cbn. rw IHbs nested_binders_sort_correct. reflexivity.
Qed.
Lemma nested_binders_context_app xs ys :
 nested_binders_context (xs ++ ys) = nested_binders_context ys ++ nested_binders_context xs.
Proof. unfold nested_binders_context. now rw map_app List.rev_app_distr. Qed.
Lemma nested_binders_context_assumptions bs :
 context_assumptions (nested_binders_context bs) = #|bs|.
Proof.
 induction bs; [reflexivity|]. unfold nested_binders_context in *. cbn [map List.rev nested_binders_sort nested_binders_product].
 rw context_assumptions_app IHbs. cbn. lia.
Qed.

Inductive nested_binders_valid source target (Γ : context) : list nested_binder -> Type :=
| nbv_nil : nested_binders_valid source target Γ []
| nbv_cons b bs : nested_retained source target Γ b.(nb_type) ->
    nested_binders_valid source target (nested_binder_decl b :: Γ) bs ->
    nested_binders_valid source target Γ (b :: bs).
Lemma nested_binders_product_scoped source target Γ bs s t :
 nested_binders_valid source target Γ bs ->
 closedn (#|nested_binders_context bs| + #|Γ|) t ->
 closedn #|Γ| (nested_binders_product bs s t).
Proof.
 intro valid. induction valid as [Γ|Γ b bs dom valid IH]; cbn; [intro h; exact h|]. intro ht. apply/andP; split.
 - exact (nested_retained_closed source target Γ (nb_type b) dom).
 - apply IH. unfold nested_binders_context in *. cbn in *. rw length_app in ht. cbn in ht. rw Nat.add_1_r Nat.add_succ_l in ht. now rw Nat.add_succ_r.
Qed.
Lemma nested_binders_product_absent source target Γ bs s t :
 nested_binders_valid source target Γ bs -> no_ind_occ source t -> no_ind_occ target t ->
 no_ind_occ source (nested_binders_product bs s t) /\ no_ind_occ target (nested_binders_product bs s t).
Proof.
 induction 1 as [Γ|Γ b bs dom valid IH]; cbn; intros hs ht; [now split|].
 destruct (IH hs ht) as [hs' ht']. unfold nested_retained, no_block_occ in dom.
 move/andP: dom=> [/andP [_ doms] domt]. split; apply/andP; now split.
Qed.

Fixpoint nested_constructor_sort s view :=
 match view with ncv_result _ => s | ncv_argument _ sA _ _ rest => Sort.sort_of_product sA (nested_constructor_sort s rest) end.
Fixpoint nested_constructor_canonical s view :=
 match view with
 | ncv_result args => ncv_result args
 | ncv_argument na sA sB field rest => ncv_argument na sA (nested_constructor_sort s rest)
     field (nested_constructor_canonical s rest)
 end.
Lemma nested_constructor_canonical_valid source target md originals Γ s view :
 nested_constructor_valid source target md originals Γ view ->
 nested_constructor_valid source target md originals Γ (nested_constructor_canonical s view).
Proof. induction 1; cbn; constructor; assumption. Qed.
Lemma nested_constructor_sort_correct target u originals s view :
 nested_constructor_sort s view =
 it_sort_of_prod (List.rev (nested_constructor_fields target u originals view)) s.
Proof. induction view; cbn [nested_constructor_sort nested_constructor_fields List.rev]; [reflexivity|]. rw it_sort_of_prod_app. cbn. now rw IHview. Qed.
Lemma nested_constructor_canonical_type target u originals result s view :
 nested_constructor_target target u originals result (nested_constructor_canonical s view) =
 it_mkProd_or_LetIn (List.rev (nested_constructor_fields target u originals view)) s
   (tInd (mkInd target result) u (nested_constructor_result view)).
Proof. induction view; cbn [nested_constructor_target nested_constructor_canonical nested_constructor_fields nested_constructor_result List.rev]; [reflexivity|]. rw it_mkProd_or_LetIn_app. cbn. now rw IHview (nested_constructor_sort_correct target u originals). Qed.
Fixpoint nested_parameters_prepend bs view :=
 match bs with [] => view | b :: bs => ncv_argument b.(nb_name) b.(nb_sort) Sort.type0
    (nfv_constant b.(nb_type)) (nested_parameters_prepend bs view) end.
Lemma nested_parameters_prepend_valid source target md originals Γ bs view :
 nested_binders_valid source target Γ bs ->
 nested_constructor_valid source target md originals (nested_binders_context bs ++ Γ) view ->
 nested_constructor_valid source target md originals Γ (nested_parameters_prepend bs view).
Proof.
 intro valid. induction valid; cbn; [intro h; exact h|]. intro hv.
 constructor; [constructor; assumption|]. apply IHvalid.
 unfold nested_binders_context in *. cbn in hv. now rw -app_assoc in hv.
Qed.
Lemma nested_parameters_prepend_type target u originals result s bs view :
 nested_constructor_target target u originals result
   (nested_constructor_canonical s (nested_parameters_prepend bs view)) =
 nested_binders_product bs (nested_constructor_sort s view)
   (nested_constructor_target target u originals result (nested_constructor_canonical s view)).
Proof.
 assert (hs : forall bs, nested_constructor_sort s (nested_parameters_prepend bs view) = nested_binders_sort bs (nested_constructor_sort s view)).
 { intro xs. induction xs; cbn; [reflexivity|now rw IHxs]. }
 induction bs; cbn; [reflexivity|]. now rw IHbs hs.
Qed.

Record nested_body_view := {
 nbv_name : ident;
 nbv_captures : list nested_binder;
 nbv_indices : list nested_binder;
 nbv_sort : sort;
 nbv_elimination : allowed_eliminations;
 nbv_relevance : relevance;
 nbv_constructors : list (ident * nested_constructor_view)
}.
Definition nested_body_indices view := nested_binders_context (view.(nbv_captures) ++ view.(nbv_indices)).
Definition nested_declaration_constructor target u originals params result s (ctor : ident * nested_constructor_view) : constructor_body :=
 {| cstr_name := ctor.1;
    cstr_args := List.rev (nested_constructor_fields target u originals ctor.2);
    cstr_indices := skipn #|params| (nested_constructor_result ctor.2);
    cstr_type := nested_constructor_target target u originals result
      (nested_constructor_canonical s (nested_parameters_prepend params ctor.2));
    cstr_arity := context_assumptions (List.rev (nested_constructor_fields target u originals ctor.2)) |}.
Definition nested_declaration_body target u originals params result view : one_inductive_body :=
 {| ind_name := view.(nbv_name);
    ind_indices := nested_body_indices view;
    ind_sort := view.(nbv_sort);
    ind_type := nested_binders_product params
      (nested_binders_sort (view.(nbv_captures) ++ view.(nbv_indices)) (Sort.super view.(nbv_sort)))
      (nested_binders_product (view.(nbv_captures) ++ view.(nbv_indices)) (Sort.super view.(nbv_sort)) (tSort view.(nbv_sort)));
    ind_type_sort := nested_binders_sort params (nested_binders_sort (view.(nbv_captures) ++ view.(nbv_indices)) (Sort.super view.(nbv_sort)));
    ind_kelim := Some view.(nbv_elimination);
    ind_ctors := map (nested_declaration_constructor target u originals params result view.(nbv_sort)) view.(nbv_constructors);
    ind_projs := []; ind_relevance := view.(nbv_relevance) |}.
Definition nested_declaration_block target universes params originals copies : mutual_inductive_body :=
 {| ind_finite := Finite;
    ind_npars := #|params|; ind_npars_rec := #|params|;
    ind_params := nested_binders_context params;
    ind_bodies := mapi (nested_declaration_body target (Instance.of_level_instance (abstract_instance universes)) #|originals| params) (originals ++ copies);
    ind_universes := universes;
    ind_variance := None |}.

(** Uniform parameter arguments are checked in the constructor's final
    context. This is an explicit certificate, not inferred from source data. *)
Definition nested_constructor_parameters target u originals params view : Prop :=
 nested_constructor_result view =
 to_extended_list_k (nested_binders_context params) #|nested_constructor_fields target u originals view| ++
 skipn #|params| (nested_constructor_result view).
Lemma nested_declaration_constructor_arity target u originals params result s ctor :
 context_assumptions (cstr_args (nested_declaration_constructor target u originals params result s ctor)) =
 cstr_arity (nested_declaration_constructor target u originals params result s ctor).
Proof. reflexivity. Qed.
Lemma nested_declaration_body_arity target u originals params result view :
 ind_type (nested_declaration_body target u originals params result view) =
 it_mkProd_or_LetIn (nested_binders_context params)
   (it_sort_of_prod (nested_body_indices view) (Sort.super view.(nbv_sort)))
   (it_mkProd_or_LetIn (nested_body_indices view) (Sort.super view.(nbv_sort)) (tSort view.(nbv_sort))).
Proof. cbn. now rw !nested_binders_product_correct !nested_binders_sort_correct. Qed.
Lemma nested_declaration_body_sort target u originals params result view :
 ind_type_sort (nested_declaration_body target u originals params result view) =
 it_sort_of_prod (nested_binders_context params)
   (it_sort_of_prod (nested_body_indices view) (Sort.super view.(nbv_sort))).
Proof. cbn. now rw !nested_binders_sort_correct. Qed.
Theorem nested_declaration_constructor_positive source target md originals Σ params result s ctor :
 nested_binders_valid source target [] params ->
 nested_constructor_valid source target md originals (nested_binders_context params) ctor.2 ->
 positive_cstr Σ target md result []
 (cstr_type (nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor)).
Proof.
 intros hp hc. cbn. apply nested_constructor_target_positive with (source := source).
 apply nested_constructor_canonical_valid, nested_parameters_prepend_valid; [exact hp|].
 now rw app_nil_r.
Qed.
Theorem nested_declaration_constructor_shape target md originals params result s ctor :
 md.(ind_params) = nested_binders_context params ->
 nested_constructor_parameters target (abstract_ind_instance md) originals params ctor.2 ->
 cstr_type (nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor) =
 it_mkProd_or_LetIn md.(ind_params)
  (it_sort_of_prod (cstr_args (nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor)) s)
  (it_mkProd_or_LetIn (cstr_args (nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor)) s
    (cstr_concl target md result (nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor))).
Proof.
 intros hparams uniform. cbn [nested_declaration_constructor cstr_type cstr_args].
 rw nested_parameters_prepend_type nested_binders_product_correct nested_constructor_canonical_type (nested_constructor_sort_correct target (abstract_ind_instance md) originals).
 unfold cstr_concl. cbn. rw hparams. unfold nested_constructor_parameters in uniform.
 now rw List.length_rev -uniform.
Qed.

Lemma nested_binders_product_app xs ys s t :
 nested_binders_product (xs ++ ys) s t =
 nested_binders_product xs (nested_binders_sort ys s) (nested_binders_product ys s t).
Proof.
 assert (hs : forall xs, nested_binders_sort (xs ++ ys) s = nested_binders_sort xs (nested_binders_sort ys s)).
 { intro zs. induction zs; cbn; [reflexivity|now rw IHzs]. }
 induction xs; cbn; [reflexivity|]. now rw IHxs hs.
Qed.
Theorem nested_declaration_body_scoped source target u originals params result view :
 nested_binders_valid source target [] (params ++ view.(nbv_captures) ++ view.(nbv_indices)) ->
 closedn 0 (ind_type (nested_declaration_body target u originals params result view)).
Proof.
 intro valid. cbn. rw -nested_binders_product_app.
 apply (nested_binders_product_scoped source target [] _ _ _ valid). reflexivity.
Qed.
Theorem nested_declaration_body_nonrecursive source target u originals params result view :
 nested_binders_valid source target [] (params ++ view.(nbv_captures) ++ view.(nbv_indices)) ->
 no_ind_occ source (ind_type (nested_declaration_body target u originals params result view)) /\
 no_ind_occ target (ind_type (nested_declaration_body target u originals params result view)).
Proof.
 intro valid. cbn. rw -nested_binders_product_app.
 eapply nested_binders_product_absent; [exact valid|reflexivity|reflexivity].
Qed.
Lemma nested_declaration_body_realargs target u originals params result view :
 ind_realargs (nested_declaration_body target u originals params result view) =
 #|params| + #|view.(nbv_captures)| + #|view.(nbv_indices)|.
Proof.
 unfold ind_realargs. cbn [ind_type].
 rw nested_declaration_body_arity !destArity_it_mkProd_or_LetIn.
 cbn [destArity]. rw smash_context_length. cbn.
 rw context_assumptions_app /nested_body_indices !nested_binders_context_assumptions length_app app_context_nil_l nested_binders_context_assumptions. lia.
Qed.
Theorem nested_declaration_constructor_closed source target md originals params result s ctor :
 nested_binders_valid source target [] params ->
 nested_constructor_valid source target md originals (nested_binders_context params) ctor.2 ->
 closedn 0 (cstr_type (nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor)).
Proof.
 intros hp hc. cbn. apply (nested_constructor_target_scoped source target md originals [] result _).
 apply nested_constructor_canonical_valid, nested_parameters_prepend_valid; [exact hp|].
 now rw app_nil_r.
Qed.
Corollary nested_declaration_constructor_production {cf : checker_flags} {gc : GuardChecker}
 source target md originals Σ params result s ctor :
 nested_binders_valid source target [] params ->
 nested_constructor_valid source target md originals (nested_binders_context params) ctor.2 ->
 comparison_positive_constructor (cumulSpec0 typing) Σ target md result []
 (cstr_type (nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor)).
Proof. intros hp hc. apply positive_constructor_is_comparison_nested. eapply nested_declaration_constructor_positive; eassumption. Qed.
Lemma nested_declaration_block_parameters target universes params originals copies :
 context_assumptions (ind_params (nested_declaration_block target universes params originals copies)) =
 ind_npars (nested_declaration_block target universes params originals copies).
Proof. apply nested_binders_context_assumptions. Qed.
Lemma nested_declaration_constructor_indices target u originals params result s ctor n :
 #|nested_constructor_result ctor.2| = #|params| + n ->
 #|cstr_indices (nested_declaration_constructor target u originals params result s ctor)| = n.
Proof. cbn. intro h. rw length_skipn h. lia. Qed.
Lemma nested_declaration_block_lookup target universes params originals copies i view :
 nth_error (originals ++ copies) i = Some view ->
 nth_error (ind_bodies (nested_declaration_block target universes params originals copies)) i =
 Some (nested_declaration_body target (Instance.of_level_instance (abstract_instance universes)) #|originals| params i view).
Proof. intro h. cbn. now rw nth_error_mapi h. Qed.
