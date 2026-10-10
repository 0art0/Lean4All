(* Distributed under the terms of the MIT license. *)
(** * Typing a telescope's product, the construction direction

    [PCUICTelescopeWf] inverts a typed [it_mkProd_or_LetIn]: from the product
    it reads off the well-formedness of the context.  An environment checker
    needs the converse.  An inductive's arity and a constructor's type are
    not elaborated freely: the fields [ind_arity_eq], [ind_type_sort_eq] and
    [cstr_eq] of the kernel's records pin them down as [it_mkProd_or_LetIn] of
    the block's contexts, so a checker BUILDS them from the contexts it has
    elaborated and then has to type what it built.

    Two things make the iteration go through.  A telescope is stored with its
    innermost declaration first and [it_mkProd_or_LetIn] folds from the left,
    so the recursion is the list's own.  And a let's product is
    [tLetIn na s b ty t (tSort s')], whose type by [type_LetIn] is
    [(tSort s'){0 := b}], which is [tSort s']: that is why
    [sort_of_prod_or_LetIn] keeps the body's sort at a let. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICWfUniverses PCUICLiftSubst PCUICContextSubst PCUICSubslet
  PCUICSubstitution.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The two folds, one declaration at a time *)

Lemma it_mkProd_or_LetIn_cons d Δ s t :
  it_mkProd_or_LetIn (d :: Δ) s t
  = it_mkProd_or_LetIn Δ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t).
Proof. reflexivity. Qed.

Lemma it_sort_of_prod_cons d Δ s :
  it_sort_of_prod (d :: Δ) s = it_sort_of_prod Δ (sort_of_prod_or_LetIn d s).
Proof. reflexivity. Qed.

(** ** Relevance

    A telescope does not change what its body's sort is relevant for: a let
    keeps the body's sort outright, and a product's sort is the body's
    whenever the body is propositional and a [sup] otherwise, which has the
    body's relevance either way. *)
Lemma relevance_sort_of_prod_or_LetIn d s :
  relevance_of_sort (sort_of_prod_or_LetIn d s) = relevance_of_sort s.
Proof.
  destruct d as [na [b|] ty ds]; [reflexivity|].
  cbn. destruct ds, s; reflexivity.
Qed.

Lemma relevance_it_sort_of_prod Δ s :
  relevance_of_sort (it_sort_of_prod Δ s) = relevance_of_sort s.
Proof.
  induction Δ as [|d Δ ih] in s |- *; [reflexivity|].
  rw it_sort_of_prod_cons ih relevance_sort_of_prod_or_LetIn. reflexivity.
Qed.

Section Telescope.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** ** One declaration *)
Lemma type_mkProd_or_LetIn {Γ d B sB} :
  on_local_decl (lift_typing typing Σ) Γ d ->
  typing Σ (Γ ,, d) B (tSort sB) ->
  typing Σ Γ (mkProd_or_LetIn d sB B) (tSort (sort_of_prod_or_LetIn d sB)).
Proof.
  intros hd hB. destruct d as [na [b|] ty ds]; cbn in hd |- *.
  - (* a let: substituting into a sort changes nothing *)
    refine (type_LetIn Σ Γ na b ty B (tSort sB) ds (Sort.super sB) hd _ hB).
    apply type_Sort; [exact (typing_wf_local hB)|exact (typing_wf_sort wfΣ hB)].
  - exact (type_Prod Σ Γ na ty B ds sB hd hB).
Qed.

(** ** The whole telescope *)
Lemma type_it_mkProd_or_LetIn (Δ : context) :
  forall Γ B sB,
    wf_local Σ (Γ ,,, Δ) ->
    typing Σ (Γ ,,, Δ) B (tSort sB) ->
    typing Σ Γ (it_mkProd_or_LetIn Δ sB B) (tSort (it_sort_of_prod Δ sB)).
Proof.
  induction Δ as [|d Δ ih]; intros Γ B sB hw hB.
  - exact hB.
  - rw it_mkProd_or_LetIn_cons it_sort_of_prod_cons.
    destruct (All_local_env_tip hw) as [hwΔ hd].
    exact (ih Γ _ _ hwΔ (type_mkProd_or_LetIn hd hB)).
Qed.

(** ** The sorts a context records

    [sorts_local_ctx] asks for each assumption to be typed AT the sort its
    declaration records, and that is exactly what [wf_local] stores, since
    [on_local_decl] takes the judgement at the recorded sort.  So the two
    differ only in that the first names the assumptions' sorts in a list,
    which is what a block's [ind_cunivs] is built from. *)
Fixpoint assumption_sorts (Δ : context) : list sort :=
  match Δ with
  | [] => []
  | d :: Δ =>
      match d.(decl_body) with
      | None => d.(decl_sort) :: assumption_sorts Δ
      | Some _ => assumption_sorts Δ
      end
  end.

Lemma sorts_local_ctx_of_wf_local {Γ} (Δ : context) :
  wf_local Σ (Γ ,,, Δ) ->
  sorts_local_ctx (lift_typing typing) Σ Γ Δ (assumption_sorts Δ).
Proof.
  induction Δ as [|d Δ ih]; cbn; intro hw; [exact tt|].
  destruct (All_local_env_tip hw) as [hwΔ hd].
  destruct d as [na [b|] ty ds]; cbn in hd |- *.
  - exact (ih hwΔ, hd).
  - exact (ih hwΔ, (hd, eq_refl)).
Qed.

(** ** An inductive's arity

    This is the shape [ind_arity_eq] and [ind_type_sort_eq] demand, so a
    declaration built this way satisfies both by [eq_refl]. *)
Definition ind_arity (params indices : context) (s : Sort.t) : term :=
  it_mkProd_or_LetIn params (it_sort_of_prod indices (Sort.super s))
    (it_mkProd_or_LetIn indices (Sort.super s) (tSort s)).

Definition ind_arity_sort (params indices : context) (s : Sort.t) : Sort.t :=
  it_sort_of_prod params (it_sort_of_prod indices (Sort.super s)).

Lemma type_ind_arity {params indices s} :
  wf_local Σ (params ,,, indices) -> wf_sort Σ s ->
  typing Σ [] (ind_arity params indices s)
    (tSort (ind_arity_sort params indices s)).
Proof.
  intros hw hs.
  assert (hw0 : wf_local Σ ([] ,,, params ,,, indices)).
  { unfold app_context in hw |- *. rw app_nil_r. exact hw. }
  assert (hwp : wf_local Σ ([] ,,, params)).
  { exact (All_local_env_app_inv hw0).1. }
  refine (type_it_mkProd_or_LetIn params [] _ _ hwp _).
  refine (type_it_mkProd_or_LetIn indices ([] ,,, params) _ _ hw0 _).
  apply type_Sort; [exact hw0|exact hs].
Qed.

(** And the field [onArity] of [on_ind_body] asks for exactly this: the arity
    is typed in the empty context, at a sort whose relevance is a type's,
    which [relevance_it_sort_of_prod] and [relevance_super] supply. *)
Lemma arity_on_type_rel {params indices s} :
  wf_local Σ (params ,,, indices) -> wf_sort Σ s ->
  on_type_rel (lift_typing typing) Σ [] (ind_arity params indices s) rel_of_Type.
Proof.
  intros hw hs. split; [exact tt|].
  exists (ind_arity_sort params indices s).
  split; [exact (type_ind_arity hw hs)|].
  split; [exact Logic.I|].
  unfold ind_arity_sort.
  rw !relevance_it_sort_of_prod relevance_super. reflexivity.
Qed.

(** ** An arities-only body

    A constructor's arguments are elaborated in the environment EXTENDED with
    the block's arities, [arities_env], because a recursive occurrence is a
    [tInd] node naming the block and that node has to be looked up.  So the
    arities have to be checked first, as a block of their own with no
    constructors and no projections, and that is all this is.

    [arities_body] empties the constructors and the projections and sets the
    eliminations to [IntoNone], so three of [on_ind_body]'s fields become
    trivial, and the sort condition holds outright: with no constructor there
    is nothing to be smaller than the inductive's sort, and [IntoNone] is
    below every elimination. *)
Definition arity_body (params : context) (indices : context) (s : Sort.t)
    (name : ident) (kelim : allowed_eliminations) (r : relevance) :
    one_inductive_body :=
  {| ind_name := name;
     ind_indices := indices;
     ind_sort := s;
     ind_type := ind_arity params indices s;
     ind_type_sort := ind_arity_sort params indices s;
     ind_kelim := kelim;
     ind_ctors := [];
     ind_projs := [];
     ind_relevance := r |}.

Lemma check_ind_sorts_none finite s :
  check_ind_sorts Σ IntoNone [] finite s.
Proof.
  (* with no constructors the only elimination allowed is [IntoNone], which
     is the right branch of the disjunction the Prop and Type cases now
     carry *)
  unfold check_ind_sorts.
  destruct (Sort.to_family s).
  - reflexivity.
  - right. split; reflexivity.
  - split; [right; split; reflexivity|constructor].
Qed.

Lemma on_ind_body_arity {kn mdecl i params indices s name kelim r} :
  mdecl.(ind_params) = params ->
  wf_local Σ (params ,,, indices) -> wf_sort Σ s -> isSortRel s r ->
  on_ind_body (lift_typing typing) Σ kn mdecl i
    (arities_body (arity_body params indices s name kelim r)).
Proof.
  intros eparams hw hs hrel.
  refine {| ind_arity_eq := _; ind_type_sort_eq := _; onArity := _;
            ind_cunivs := []; onConstructors := _;
            onProjections := _; ind_sorts := _;
            ind_relevance_compat := _ |}.
  - cbn. rw eparams. reflexivity.
  - cbn. rw eparams. reflexivity.
  - exact (arity_on_type_rel hw hs).
  - exact All2_nil.
  - exact Logic.I.
  - exact (check_ind_sorts_none _ _).
  - exact hrel.
Qed.

(** ** Telescopes with their sortings

    [ctx_inst] types each argument at the telescope's head declaration, and
    the relation itself asks nothing about that declaration being a type.  A
    checker does: the elaborator checks a raw term against a type whose sort
    it has to supply.  [wf_tele] is that invariant, stated the way a telescope
    is consumed, each declaration sorted where it stands and the tail one
    binder further in. *)
Inductive wf_tele (Γ : context) : context -> Type :=
| wt_nil : wf_tele Γ []
| wt_cons d Ξ :
    on_local_decl (lift_typing typing Σ) Γ d ->
    wf_tele (Γ ,, d) Ξ -> wf_tele Γ (d :: Ξ).
Derive Signature for wf_tele.

Lemma wf_tele_tip {Γ d Ξ} :
  wf_tele Γ (d :: Ξ) ->
  on_local_decl (lift_typing typing Σ) Γ d × wf_tele (Γ ,, d) Ξ.
Proof. intro h. depelim h. split; assumption. Qed.

(** A context read backwards IS a telescope: its outermost declaration comes
    first, sorted in the ambient context, and the rest follows one binder
    further in.  [ctx_inst] walks telescopes, and the walks a block carries
    are over the reverse of a context, so this is how their well-formedness
    is obtained. *)
Lemma wf_tele_rev (Δ : context) : forall Γ,
  wf_local Σ (Γ ,,, Δ) -> wf_tele Γ (List.rev Δ).
Proof.
  induction Δ as [|x l ih] using rev_ind; intros Γ hw; [constructor|].
  rw rev_app_distr. cbn.
  assert (hw' : wf_local Σ ((Γ ,, x) ,,, l)).
  { unfold app_context in hw |- *. rw -app_assoc in hw. exact hw. }
  constructor.
  - exact (All_local_env_tip (All_local_env_app_inv hw').1).2.
  - exact (ih (Γ ,, x) hw').
Qed.

(** A declaration of the telescope, carried out of the context the
    substitution covers. *)
Lemma on_local_decl_subst {Γ Δ0 ss d} :
  subslet Σ Γ ss Δ0 ->
  on_local_decl (lift_typing typing Σ) (Γ ,,, Δ0) d ->
  on_local_decl (lift_typing typing Σ) Γ (map_decl (subst0 ss) d).
Proof. intros hss hd. exact (lift_typing_subst _ hss hd). Qed.

End Telescope.

(** Consuming one argument of a telescope that is already under a
    substitution is the same as extending that substitution, which is
    [subst_app_simpl] at every entry. *)
Lemma subst_telescope_cons_subst k ss a Ξ :
  subst_telescope [a] k (subst_telescope ss (S k) Ξ)
  = subst_telescope (a :: ss) k Ξ.
Proof.
  induction Ξ as [|d Ξ ih] in k |- *; [reflexivity|].
  rw !subst_telescope_cons ih. f_equal.
  unfold map_decl. cbn. f_equal.
  - destruct d.(decl_body) as [b|]; cbn; [|reflexivity].
    f_equal. rw -Nat.add_1_r -(subst_app_simpl [a] ss k b). reflexivity.
  - rw -Nat.add_1_r -(subst_app_simpl [a] ss k d.(decl_type)). reflexivity.
Qed.
