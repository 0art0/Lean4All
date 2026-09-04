(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import CRelationClasses.
From Equations.Type Require Import Relation Relation_Properties.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Definition cumul_predicate (cumul : context -> term -> term -> term -> Type) cumul_universe Γ p p' pty ps :=
  All3 (cumul Γ) p.(pparams) p'.(pparams) pty ×
  cmp_universe_instance cumul_universe p.(puinst) p'.(puinst) ×
  eq_context_upto_names p.(pcontext) p'.(pcontext) ×
  cumul (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) (tSort ps).

  (*
Definition cumul_predicate_dep {cumul cumul_universe Γ p p' pty ps}
  (H : cumul_predicate cumul cumul_universe Γ p p' pty ps)
  (cumul' : forall Γ p p' A, cumul Γ p p' A -> Type)
  cumul_universe'
  :=
  let '(Hparams, (Huinst, (Heq, Hcumul))) := H in
  All3_dep (cumul' Γ) Hparams ×
  cmp_universe_instance_dep cumul_universe cumul_universe' Huinst ×
  cumul' _ _ _ _ Hcumul.

Lemma cumul_predicate_undep {cumul cumul_universe Γ p p' H cumul' cumul_universe'} :
  @cumul_predicate cumul' cumul_universe' Γ p p' <~>
  @cumul_predicate_dep cumul cumul_universe Γ p p' H (fun Γ p p' _ => cumul' Γ p p') (fun x y _ => cumul_universe' x y).
Proof.
  cbv [cumul_predicate cumul_predicate_dep cmp_universe_instance cmp_universe_instance_dep] in *.
  split; intro; repeat destruct ?; subst; rdest; try assumption.
  all: repeat first [ assumption | toAll ].
Qed.
*)

Definition cumul_branch (cumul_term : context -> term -> term -> term -> Type) Γ p br br' ty :=
  eq_context_upto_names br.(bcontext) br'.(bcontext) ×
  cumul_term (Γ ,,, inst_case_branch_context p br) br.(bbody) br'.(bbody) ty.

Definition cumul_branches cumul_term Γ p brs brs' typs := All3 (cumul_branch cumul_term Γ p) brs brs' typs.

Definition cumul_mfixpoint (cumul_term : context -> term -> term -> term -> Type) Γ mfix mfix' :=
  All2 (fun d d' =>
    ∑ s, cumul_term Γ d.(dtype) d'.(dtype) (tSort s) ×
    cumul_term (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) d.(dtype) ×
    d.(rarg) = d'.(rarg) ×
    eq_binder_annot d.(dname) d'.(dname)
  ) mfix mfix'.

Reserved Notation " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤s[ pb ]  u : A ").

Definition cumul_Ind_univ {cf} (Σ : global_env_ext) pb i napp :=
  cmp_global_instance Σ (compare_universe Σ) pb (IndRef i) napp.

Definition cumul_Construct_univ {cf} (Σ : global_env_ext) pb  i k napp :=
  cmp_global_instance Σ (compare_universe Σ) pb (ConstructRef i k) napp.

Definition is_relevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type) 
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * isSortRel s Relevant.

Definition is_irrelevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type) 
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * isSortRel s Irrelevant.

Fixpoint make_projections ci c pparams puinst pcontext ctx ctx_args := 
  match ctx_args with 
  | [] => [] 
  | T :: ctx_args => 
    let proj_list := make_projections ci c pparams puinst pcontext ctx ctx_args in
    let Tsubst := subst0 proj_list T in
    tCase ci (mk_predicate pparams puinst pcontext Tsubst) c [mk_branch ctx (tRel (#|ctx| - (S #|ctx_args|)))] :: proj_list
  end.

(** ** Typing relation *)

Include PCUICEnvTyping.
(** * Definition of cumulativity and conversion relations *)
Local Unset Elimination Schemes.

Inductive cumulSpec0 {cf : checker_flags} 
  (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) Γ (pb : conv_pb) : term -> term -> term -> Type :=

(* transitivity *)

| cumul_Trans : forall t u v A,
    (* typing instead of is_closed_context *)
    is_closed_context Γ -> 
    Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
    Σ ;;; Γ ⊢ u ≤s[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤s[pb] v : A

(* symmetry *)

| cumul_Sym : forall t u A,
    Σ ;;; Γ ⊢ t ≤s[Conv] u : A ->
    Σ ;;; Γ ⊢ u ≤s[pb] t : A

(* reflexivity *)

| cumul_Refl : forall t A,
    typing Σ Γ t A ->
    Σ ;;; Γ ⊢ t ≤s[pb] t : A

(* Cumulativity rules *)

| cumul_Ind : forall i u u' A args args' typs,
    cumul_Ind_univ Σ pb i #|args| u u' ->
    All3 (fun t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) args args' typs ->
    Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤s[pb] mkApps (tInd i u') args' : A

| cumul_Construct : forall i k u u' A args args' typs,
    cumul_Construct_univ Σ pb i k #|args| u u' ->
    All3 (fun t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A ) args args' typs ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args ≤s[pb] mkApps (tConstruct i k u') args' : A

| cumul_Sort : forall s s',
    compare_sort Σ pb s s' ->
    Σ ;;; Γ ⊢ tSort s ≤s[pb] tSort s' : tSort (Sort.super s')

| cumul_Const : forall c u u' A,
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tConst c u ≤s[pb] tConst c u' : A

(* congruence rules *)

| cumul_App : forall t t' u u' na A B,
    Σ ;;; Γ ⊢ t ≤s[pb] t' : tProd na A B  ->
    Σ ;;; Γ ⊢ u ≤s[Conv] u' : A ->
    Σ ;;; Γ ⊢ tApp t u ≤s[pb] tApp t' u' : B{0 := u}

| cumul_Lambda : forall na na' ty ty' codom s t t',
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ ty ≤s[Conv] ty' : tSort s ->
    Σ ;;; Γ ,, vass na ty ⊢ t ≤s[Conv] t' : codom ->
    Σ ;;; Γ ⊢ tLambda na ty t ≤s[pb] tLambda na' ty' t' : tProd na ty codom

| cumul_Prod : forall na na' a a' b b' s1 s2,
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ a ≤s[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤s[pb] b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na a b ≤s[pb] tProd na' a' b' : tSort (Sort.sort_of_product s1 s2)

| cumul_LetIn : forall na na' t t' ty ty' codom s u u',
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ t ≤s[Conv] t' : ty ->
    Σ ;;; Γ ⊢ ty ≤s[Conv] ty' : tSort s ->
    Σ ;;; Γ ,, vdef na t ty ⊢ u ≤s[Conv] u' : codom ->
    Σ ;;; Γ ⊢ tLetIn na t ty u ≤s[pb] tLetIn na' t' ty' u' : tLetIn na t ty codom

| cumul_Case : forall ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) (compare_universe Σ Conv) Γ p p' pty ps ->
    Σ ;;; Γ ⊢ c ≤s[Conv] c' : (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    cumul_branches (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ p brs brs' typs ->
    Σ ;;; Γ ⊢ tCase ci p c brs ≤s[pb] tCase ci p' c' brs' : mkApps ptm (indices ++ [c])

| cumul_Proj : forall p c c' u mdecl idecl cdecl pdecl args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Σ ;;; Γ ⊢ c ≤s[Conv] c' : mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ ⊢ tProj p c ≤s[pb] tProj p c' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

| cumul_Fix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A ) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tFix mfix idx ≤s[pb] tFix mfix' idx : decl.(dtype)

| cumul_CoFix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤s[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤s[pb] tCoFix mfix' idx : decl.(dtype)

(* | cumul_Prim p p' :
  wf_local Σ Γ ->
  primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag p) cdecl ->
  primitive_typing_hyps typing Σ Γ p ->
  Σ ;;; Γ |- tPrim p : prim_type p prim_ty
  onPrims (fun x y => Σ ;;; Γ ⊢ x ≤s[Conv] y) (compare_universe Σ Conv) p p' ->
  Σ ;;; Γ ⊢ tPrim p ≤s[pb] tPrim p' 
*)

(** Reductions *)

(** Beta red *)
| cumul_beta : forall na A t a B,
    lift_typing typing Σ Γ (j_vass na A) ->
    typing Σ (Γ ,, vass na A) t B ->
    typing Σ Γ a A ->
    Σ ;;; Γ ⊢ tApp (tLambda na A t) a ≤s[pb] t {0 := a} : B {0 := a}

(** Let *)
| cumul_zeta : forall na A t a B,
    lift_typing typing Σ Γ (j_vass na A) ->
    typing Σ (Γ ,, vass na A) t B ->
    typing Σ Γ a A ->
    Σ ;;; Γ ⊢ tLetIn na a A t ≤s[pb] t {0 := a} : B {0 := a}

| cumul_rel i body decl :
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    nth_error Γ i = Some decl ->
    decl.(decl_body) = Some body ->
    Σ ;;; Γ ⊢ tRel i ≤s[pb] lift0 (S i) body : lift0 (S i) decl.(decl_type)

(** iota red for relevant types *)
| cumul_iota_rel : forall ci mdecl idecl c u args p brs br indices,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args) (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) ->
    is_relevant typing Σ Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Σ ;;; Γ ⊢ tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs  ≤s[pb] iota_red ci.(ci_npar) p args br 
      : mkApps ptm (indices ++ [tConstruct ci.(ci_ind) c u])

(** iota red for irrelevant types *)
(** following the paper https://nantes-universite.hal.science/hal-05688985/ *)
(** we just check that the return type of the match and the type of the (unique) branch coincide *)
| cumul_iota_irrel : forall ci mdecl idecl cdecl indices c p brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) ->
    is_irrelevant typing Σ Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams)++indices)) -> 
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    Σ ;;; Γ ,,, cbty.1 ⊢ lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) ≤s[pb] cbty.2 : tSort s ->
    let nargs := ci.(ci_npar) in
    let ci_br := mk_case_info ci.(ci_ind) nargs Irrelevant in
    let get_proj x := make_projections ci_br x p.(pparams) p.(puinst) p.(pcontext) cbty.1 (map decl_type cbty.1) in 
    Σ ;;; Γ ⊢ tCase ci p c brs ≤s[pb] iota_red nargs p (get_proj c) br : mkApps ptm (indices ++ [c])

(** Fix unfolding, with guard *)
| cumul_fix : forall mfix idx args narg fn T,
    (* only unfold relevant fixpoint to avoid undecidability *)
    typing Σ Γ (mkApps (tFix mfix idx) args) T ->
    is_relevant typing Σ Γ T ->
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg args = true ->
    Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤s[pb] mkApps fn args : T

(** CoFix-case unfolding *)
| cumul_cofix_case : forall ip p mfix idx args narg fn brs T,
    typing Σ Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs) T ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ ⊢ tCase ip p (mkApps (tCoFix mfix idx) args) brs ≤s[pb] tCase ip p (mkApps fn args) brs : T

(** CoFix-proj unfolding *)
| cumul_cofix_proj : forall p mfix idx args narg fn T,
    typing Σ Γ (tProj p (mkApps (tCoFix mfix idx) args)) T ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ ⊢ tProj p (mkApps (tCoFix mfix idx) args) ≤s[pb] tProj p (mkApps fn args) : T

(** Constant unfolding *)
| cumul_delta : forall c decl body (isdecl : declared_constant Σ c decl) u,
    typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
    decl.(cst_body) = Some body ->
    Σ ;;; Γ ⊢ tConst c u ≤s[pb] body@[u] : decl.(cst_type)@[u]

(** Proj *)
| cumul_proj : forall p args u arg T,
    typing Σ Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) T ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    Σ ;;; Γ ⊢ tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ≤s[pb] arg : T

(** Proof Irrelveance *)
| cumul_PI : forall t u A,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : A

(** η for functions *)
| cumul_η_fun : forall na t u A B,
    typing Σ Γ t (tProd na A B) ->
    typing Σ Γ u (tProd na A B) ->
    Σ ;;; Γ ,, vass na A ⊢ tApp (lift0 1 t) (tRel 0) ≤s[Conv] tApp (lift0 1 u) (tRel 0) : B ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : tProd na A B

(** η for records *)
| cumul_η_record : forall t u p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    let ind := p.(proj_ind) in
    typing Σ Γ t (mkApps (tInd ind univ) args) ->
    typing Σ Γ u (mkApps (tInd ind univ) args) ->
    let nargs := mdecl.(ind_npars) in
    let build_record := tConstruct ind 0 univ in
    let get_proj x i _ := tProj (mkProjection ind nargs i) x in
    Σ ;;; Γ ⊢ mkApps build_record
                (args ++ mapi (get_proj t) (idecl.(ind_projs))) 
         ≤s[Conv] mkApps build_record
                (args ++ mapi (get_proj u) (idecl.(ind_projs))) : (mkApps (tInd ind univ) args) ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : (mkApps (tInd ind univ) args)

where " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A" := (@cumulSpec0 _ _ Σ Γ pb t u A) : type_scope.

Definition convSpec `{checker_flags} typing (Σ : global_env_ext) Γ := cumulSpec0 typing Σ Γ Conv.
Definition cumulSpec `{checker_flags} typing (Σ : global_env_ext) Γ := cumulSpec0 typing Σ Γ Cumul.

Include PCUICConversion.

Module PCUICConversionParSpec <: EnvironmentTyping.ConversionParSig PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping.
  Definition cumul_gen := @cumulSpec0.
End PCUICConversionParSpec.


Notation " Σ ⊢ Γ ≤s[ pb ] Δ " := (@cumul_pb_context _ pb Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.
Notation " Σ ⊢ Γ ≤s Δ " := (@cumul_pb_context _ Cumul Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.
Notation " Σ ⊢ Γ =s Δ " := (@cumul_pb_context _ Conv Σ Γ Δ) (at level 50, Γ, Δ at next level) : type_scope.

Lemma cumul_spec_refl {cf:checker_flags} typing Σ Γ pb t T : typing Σ Γ t T -> cumulSpec0 typing Σ Γ pb t t T.
Proof. intro; constructor 3; eauto. Qed.

(* #[global]
Instance cumul_pb_decls_refl {cf:checker_flags} pb typing Σ Γ Γ' : Reflexive (cumul_pb_decls (cumulSpec0 typing) pb Σ Γ Γ').
Proof.
  intros x. destruct x as [na [b|] ty]; econstructor; auto.
  - constructor 3. 
  all:econstructor; try exact sProp. 
  - reflexivity.
Qed.

#[global]
Instance conv_decls_refl {cf:checker_flags} typing Σ Γ Γ' : Reflexive (conv_decls (cumulSpec0 typing) Σ Γ Γ') := _.
#[global]
Instance cumul_decls_refl {cf:checker_flags} typing Σ Γ Γ' : Reflexive (cumul_decls (cumulSpec0 typing) Σ Γ Γ') := _.
 
Section ContextConversion.
  Context {cf : checker_flags}.
  Context (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type).
  Context (Σ : global_env_ext).

  Abbreviation conv_context := (conv_context (cumulSpec0 typing) Σ).
  Abbreviation cumul_context := (cumul_context (cumulSpec0 typing) Σ).

  Global Instance cumul_pb_ctx_refl pb t T : typing Σ Γ t T -> cumul_pb_context (cumulSpec0 typing) pb Σ).
  Proof using Type.
    intro Γ; induction Γ; try econstructor; auto.
    reflexivity.
  Qed.

  Global Instance cumul_ctx_refl : Reflexive (cumul_context) := _.
  Global Instance conv_ctx_refl : Reflexive (conv_context) := _.

  Definition conv_ctx_refl' Γ : conv_context Γ Γ
  := conv_ctx_refl Γ.

  Definition cumul_ctx_refl' Γ : cumul_context Γ Γ
    := cumul_ctx_refl Γ.

End ContextConversion.

Lemma cumulSpec0_rect :
  forall cf typing (Σ : global_env_ext)
         (P : forall cf Σ Γ pb u v, @cumulSpec0 cf typing Σ Γ pb u v -> Type),

    (* beta *)
    (forall (Γ : context) (pb : conv_pb) (na : aname) (t b a : term),
        P cf Σ Γ pb (tApp (tLambda na t b) a) (b {0 := a}) (cumul_beta _ _ _ _ _ _ _ _)) ->

    (* let *)
    (forall (Γ : context) (pb : conv_pb) (na : aname) (b t b' : term),
        P cf Σ Γ pb (tLetIn na b t b') (b' {0 := b}) (cumul_zeta _ _ _ _ _ _ _ _)) ->

    (forall (Γ : context) (pb : conv_pb) (i : nat) (body : term)
            (pf : option_map decl_body (nth_error Γ i) = Some (Some body)),
        P cf Σ Γ pb (tRel i) ((lift0 (S i)) body) (cumul_rel _ _ _ _ _ _ pf)) ->

    (* iota_rel *)
    (forall (Γ : context) (pb : conv_pb) (ci : case_info) (c : nat) (u : Instance.t) (args : list term)
            (p : predicate term) (brs : list (branch term)) T br
            (Htyp : typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args) T)
            (Hrel : is_relevant typing Σ Γ T)
            (Hbrs : nth_error brs c = Some br)
            (Hnargs : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat),
        P cf Σ Γ pb (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
          (iota_red ci.(ci_npar) p args br)
          (cumul_iota_rel _ _ _ _ _ _ _ _ _ _ _ _ Htyp Hrel Hbrs Hnargs)) ->

    (* iota_irrel *)
    (forall (Γ : context) (pb : conv_pb) ci mdecl idecl cdecl params indices c p brs br,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    forall (Htyp : typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (params++indices)))
    (Hrel : is_irrelevant typing Σ Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (params++indices)))
    (Hbrs : nth_error (idecl.(ind_ctors)) 0 = Some cdecl)
    (Hbr : nth_error brs 0 = Some br),
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    let nargs := ci.(ci_npar) in
    let ci_br := mk_case_info ci.(ci_ind) nargs Irrelevant in
    let get_proj x := make_projections ci_br x p.(pparams) p.(puinst) p.(pcontext) cbty.1 (map decl_type cbty.1) in 
    forall (Hconv : Σ ;;; Γ ,,, cbty.1 ⊢ lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) ≤s[pb] cbty.2),
        P cf Σ Γ pb (tCase ci p c brs) (iota_red nargs p (get_proj c) br)
          (cumul_iota_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ Htyp Hrel Hbrs Hbr Hconv)) ->

    (* fix unfolding *)
    (forall (Γ : context) (pb : conv_pb) (mfix : mfixpoint term) (idx : nat) (args : list term) (narg : nat) (fn : term) T
            (Htyp : typing Σ Γ (mkApps (tFix mfix idx) args) T)
            (Hrel : is_relevant typing Σ Γ T)
            (Hufix : unfold_fix mfix idx = Some (narg, fn))
            (Hisctor : is_constructor narg args = true),
        P cf Σ Γ pb (mkApps (tFix mfix idx) args) (mkApps fn args)
          (cumul_fix _ _ _ _ _ _ _ _ _ _ Htyp Hrel Hufix Hisctor)) ->

    (* cofix unfolding *)
    (forall (Γ : context) (pb : conv_pb) ci (p : predicate term) (mfix : mfixpoint term) (idx : nat)
            (args : list term) (narg : nat) (fn : term) (brs : list (branch term))
            (Hucofix : unfold_cofix mfix idx = Some (narg, fn)),
        P cf Σ Γ pb (tCase ci p (mkApps (tCoFix mfix idx) args) brs) (tCase ci p (mkApps fn args) brs)
          (cumul_cofix_case _ _ _ _ _ _ _ _ _ _ _ _ Hucofix)) ->

    (forall (Γ : context) (pb : conv_pb) (p : projection) (mfix : mfixpoint term) (idx : nat) (args : list term)
            (narg : nat) (fn : term)
            (Hucofix : unfold_cofix mfix idx = Some (narg, fn)),
        P cf Σ Γ pb (tProj p (mkApps (tCoFix mfix idx) args)) (tProj p (mkApps fn args))
          (cumul_cofix_proj _ _ _ _ _ _ _ _ _ _ Hucofix)) ->

    (* constant unfolding *)
    (forall (Γ : context) (pb : conv_pb) c (decl : constant_body) (body : term)
            (Hdecl_decl : declared_constant Σ c decl)
            (u : Instance.t)
            (Hdecl_body : cst_body decl = Some body),
        P cf Σ Γ pb (tConst c u) (subst_instance u body)
          (cumul_delta _ _ _ _ _ _ _ Hdecl_decl _ Hdecl_body)) ->

    (* Proj *)
    (forall (Γ : context) (pb : conv_pb)p (args : list term) (u : Instance.t)
            (arg : term)
            (Hargs : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg),
        P cf Σ Γ pb (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg
          (cumul_proj _ _ _ _ _ _ _ _ Hargs)) ->

    (* transitivity *)
    (forall (Γ : context) (pb : conv_pb) (t u v A : term)
            (Hclosed_ctx : is_closed_context Γ) 
            (Ht : typing Σ Γ t A)
            (Hu : typing Σ Γ u A)
            (Hv : typing Σ Γ v A)
            (Htu : cumulSpec0 typing Σ Γ pb t u) (_ : P cf Σ Γ pb t u Htu)
            (Huv : cumulSpec0 typing Σ Γ pb u v) (_ : P cf Σ Γ pb u v Huv),
        P cf Σ Γ pb t v
          (cumul_Trans _ _ _ _ _ _ _ _ Hclosed_ctx Ht Hu Hv Htu Huv)) ->

    (* symmetry *)
    (forall (Γ : context) (pb : conv_pb) (t u : term)
            (Hut : cumulSpec0 typing Σ Γ Conv u t) (_ : P cf Σ Γ Conv u t Hut),
        P cf Σ Γ pb t u
          (cumul_Sym _ _ _ _ _ _ Hut)) ->

    (* reflexivity *)
    (forall (Γ : context) (pb : conv_pb) (t : term),
        P cf Σ Γ pb t t
          (cumul_Refl _ _ _ _ _)) ->

    (* congruence rules *)

    (forall (Γ : context) (pb : conv_pb) (t t' u u' : term)
            (Htt' : cumulSpec0 typing Σ Γ pb t t') (_ : P cf Σ Γ pb t t' Htt')
            (Huu' : cumulSpec0 typing Σ Γ Conv u u') (_ : P cf Σ Γ Conv u u' Huu'),
        P cf Σ Γ pb (tApp t u) (tApp t' u')
          (cumul_App _ _ _ _ _ _ _ _ Htt' Huu')) ->

    (forall (Γ : context) (pb : conv_pb) (na na' : aname) (ty ty' t t' : term)
            (Hna : eq_binder_annot na na')
            (Hty : cumulSpec0 typing Σ Γ Conv ty ty') (_ : P cf Σ Γ Conv ty ty' Hty)
            (Ht : cumulSpec0 typing Σ (Γ ,, vass na ty) Conv t t') ( _ : P cf Σ (Γ ,, vass na ty) Conv t t' Ht),
        P cf Σ Γ pb (tLambda na ty t) (tLambda na' ty' t')
          (cumul_Lambda _ _ _ _ _ _ _ _ _ _ Hna Hty Ht)) ->

    (forall (Γ : context) (pb : conv_pb) (na na' : binder_annot name) (a a' b b' : term)
            (Hna : eq_binder_annot na na')
            (Ha : cumulSpec0 typing Σ Γ Conv a a') (_ : P cf Σ Γ Conv a a' Ha)
            (Hb : cumulSpec0 typing Σ (Γ,, vass na a) pb b b') (_ : P cf Σ (Γ,, vass na a) pb b b' Hb),
        P cf Σ Γ pb (tProd na a b) (tProd na' a' b')
          (cumul_Prod _ _ _ _ _ _ _ _ _ _ Hna Ha Hb)) ->

    (forall (Γ : context) (pb : conv_pb) (na na' : binder_annot name) (t t' ty ty' u u' : term)
            (Hna : eq_binder_annot na na')
            (Ht : cumulSpec0 typing Σ Γ Conv t t') (_ : P cf Σ Γ Conv t t' Ht)
            (Hty : cumulSpec0 typing Σ Γ Conv ty ty') (_ : P cf Σ Γ Conv ty ty' Hty)
            (Hu : cumulSpec0 typing Σ (Γ,, vdef na t ty) Conv u u') (_ : P cf Σ (Γ,, vdef na t ty) Conv u u' Hu),
        P cf Σ Γ pb (tLetIn na t ty u) (tLetIn na' t' ty' u')
          (cumul_LetIn _ _ _ _ _ _ _ _ _ _ _ _ Hna Ht Hty Hu)) ->

    (forall (Γ : context) (pb : conv_pb) (indn : case_info) (p p' : predicate term)
            (c c' : term) (brs brs' : list (branch term))
            (Hp : cumul_predicate (fun Γ => cumulSpec0 typing Σ Γ Conv) (compare_universe Σ Conv) Γ p p')
            (_ : cumul_predicate_dep Hp (fun Γ => P cf Σ Γ Conv) (fun l l' _ => True))
            (Hc : cumulSpec0 typing Σ Γ Conv c c') (_ : P cf Σ Γ Conv c c' Hc)
            (Hbody : cumul_branches (fun Γ => cumulSpec0 typing Σ Γ Conv) Γ p brs brs')
            (_ : All2_dep
                   (fun br br' Hc => P cf Σ (Γ,,, inst_case_branch_context p br) Conv (bbody br) (bbody br') (snd Hc)) Hbody),
        P cf Σ Γ pb (tCase indn p c brs) (tCase indn p' c' brs')
          (cumul_Case _ _ _ _ _ _ _ _ _ _ _ Hp Hc Hbody)) ->

    (forall (Γ : context) (pb : conv_pb)
            (p : projection) (c c' : term)
            (Hc : cumulSpec0 typing Σ Γ Conv c c') (_ : P cf Σ Γ Conv c c' Hc),
        P cf Σ Γ pb (tProj p c) (tProj p c')
          (cumul_Proj _ _ _ _ _ _ _ Hc)) ->

    (forall (Γ : context) (pb : conv_pb)
            (mfix : mfixpoint term) (mfix' : list (def term)) (idx : nat)
            (H : All2
                   (fun x y : def term =>
                      (cumulSpec0 typing Σ Γ Conv (dtype x) (dtype y))
                      * ((cumulSpec0 typing Σ (Γ,,, fix_context mfix) Conv (dbody x) (dbody y))
                           × (rarg x = rarg y)
                           × eq_binder_annot (dname x) (dname y)))
                   mfix mfix')
            (_ : All2_dep
                   (fun x y H
                    => P cf Σ Γ Conv (dtype x) (dtype y) (fst H) × P cf Σ (Γ,,, fix_context mfix) Conv (dbody x) (dbody y) (fst (snd H)))
                   H),
        P cf Σ Γ pb (tFix mfix idx) (tFix mfix' idx)
          (cumul_Fix _ _ _ _ _ _ _ H)) ->

    (forall (Γ : context) (pb : conv_pb)
            (mfix : mfixpoint term) (mfix' : list (def term)) (idx : nat)
            (H : All2
                   (fun x y : def term =>
                      (cumulSpec0 typing Σ Γ Conv (dtype x) (dtype y))
                        × ((cumulSpec0 typing Σ (Γ,,, fix_context mfix) Conv (dbody x) (dbody y))
                             × (rarg x = rarg y)
                             × (eq_binder_annot (dname x) (dname y))))
                   mfix mfix')
            (_ : All2_dep
                   (fun x y H
                    => P cf Σ Γ Conv (dtype x) (dtype y) (fst H) × P cf Σ (Γ,,, fix_context mfix) Conv (dbody x) (dbody y) (fst (snd H)))
                   H),
        P cf Σ Γ pb (tCoFix mfix idx) (tCoFix mfix' idx)
          (cumul_CoFix _ _ _ _ _ _ _ H)) ->

    (forall Γ pb p p' (e : onPrims (cumulSpec0 typing Σ Γ Conv) (eq_universe Σ) p p'),
      onPrims_dep (cumulSpec0 typing Σ Γ Conv) (eq_universe Σ) (P cf Σ Γ Conv) (fun _ _ _ => True) p p' e ->
      P cf Σ Γ pb (tPrim p) (tPrim p') (cumul_Prim _ _ _ _ _ _ e)) ->

    (* cumulativity rules *)

    (forall (Γ : context) (pb : conv_pb) (i : inductive) (u u' : Instance.t)
            (args args' : list term)
            (Hu : cumul_Ind_univ Σ pb i #|args| u u')
            (Hargs : All2 (cumulSpec0 typing Σ Γ Conv) args args')
            (_ : All2_dep (P cf Σ Γ Conv) Hargs),
        P cf Σ Γ pb (mkApps (tInd i u) args) (mkApps (tInd i u') args')
          (cumul_Ind _ _ _ _ _ _ _ _ _ Hu Hargs)) ->

    (forall (Γ : context) (pb : conv_pb) (i : inductive) (k : nat)
            (u u' : Instance.t) (args args' : list term)
            (Hu : cumul_Construct_univ Σ pb i k #|args| u u')
            (Hargs : All2 (cumulSpec0 typing Σ Γ Conv) args args')
            (_ : All2_dep (P cf Σ Γ Conv) Hargs),
        P cf Σ Γ pb (mkApps (tConstruct i k u) args) (mkApps (tConstruct i k u') args')
          (cumul_Construct _ _ _ _ _ _ _ _ _ _ Hu Hargs)) ->

    (forall (Γ : context) (pb : conv_pb) (s s' : sort)
            (Hs : compare_sort Σ pb s s'),
        P cf Σ Γ pb (tSort s) (tSort s')
          (cumul_Sort _ _ _ _ _ _ Hs)) ->

    (forall (Γ : context) (pb : conv_pb) (c : kername) (u u' : Instance.t)
            (Hu : cmp_universe_instance (compare_universe Σ Conv) u u'),
        P cf Σ Γ pb (tConst c u) (tConst c u')
          (cumul_Const _ _ _ _ _ _ _ Hu)) ->

    (forall (Γ : context) (pb : conv_pb) t u A Ht Hu HA,
        P cf Σ Γ pb t u
          (cumul_PI _ _ _ _ t u A Ht Hu HA)) ->

    (forall (Γ : context) (pb : conv_pb) nA t u A B Ht Hu Hrec,
        P cf Σ (Γ ,, vass nA A) Conv _ _ Hrec ->
        P cf Σ Γ pb t u
          (cumul_η_fun _ _ _ _ nA t u A B Ht Hu Hrec)) ->

    (forall (Γ : context) (pb : conv_pb) t u p mdecl idecl cdecl pdecl univ args
     (Hdecl : declared_projection Σ p mdecl idecl cdecl pdecl), 
    let ind := p.(proj_ind) in
    forall 
    (Ht : typing Σ Γ t (mkApps (tInd ind univ) args))
    (Hu : typing Σ Γ u (mkApps (tInd ind univ) args)),
    let nargs := mdecl.(ind_npars) in
    let build_record := tConstruct ind 0 univ in
    let get_proj x i _ := tProj (mkProjection ind nargs i) x in
    forall 
    (Hrec : Σ ;;; Γ ⊢ mkApps build_record
                (args ++ mapi (get_proj t) (idecl.(ind_projs))) 
         ≤s[Conv] mkApps build_record
                (args ++ mapi (get_proj u) (idecl.(ind_projs)))),
      P cf Σ Γ Conv _ _ Hrec ->
      P cf Σ Γ pb t u
        (cumul_η_record _ _ _ _ t u p mdecl idecl cdecl pdecl univ args Hdecl Ht Hu Hrec)) ->

    forall (Γ : context) (pb : conv_pb) (t t0 : term) (Ht : @cumulSpec0 cf typing Σ Γ pb t t0), P cf Σ Γ pb t t0 Ht.
Proof.
  intros. rename Ht into Xlast.
  revert Γ pb t t0 Xlast.
  fix aux 5. intros Γ pb t u Xlast.
  move aux at top.
  destruct Xlast.
  - eapply X9; eauto.
  - eapply X10; eauto.
  - eapply X11; eauto.
  - eapply X21; eauto. clear -a aux.
    revert args args' a.
    fix aux' 3; destruct a; constructor; auto.
  - eapply X22; eauto. clear -a aux.
    revert args args' a.
    fix aux' 3; destruct a; constructor; auto.
  - eapply X23; eauto.
  - eapply X24; eauto.
  - eapply X12; eauto.
  - eapply X13; eauto.
  - eapply X14; eauto.
  - eapply X15; eauto.
  - eapply X16; eauto.
    + unfold cumul_predicate in *. destruct c0 as [c0 [cuniv [ccontext creturn]]].
      repeat split ; eauto.
      * revert c0. generalize (pparams p), (pparams p').
        fix aux' 3; destruct c0; constructor; auto.
      * apply Forall2_dep_from_nth_error; intros; exact I.
    + revert brs brs' c1.
      fix aux' 3; destruct c1; constructor; intuition auto.
  - eapply X17 ; eauto.
  - eapply X18 ; eauto.
    revert c. unfold cumul_mfixpoint.
    set (mfixAbs_context := fix_context mfix).
    clearbody mfixAbs_context.
    revert mfix mfix'.
    fix aux' 3; destruct c; constructor.
    + intuition auto.
    + auto.
  - eapply X19 ; eauto.
    revert c. unfold cumul_mfixpoint.
    set (mfixAbs_context := fix_context mfix).
    clearbody mfixAbs_context.
    revert mfix mfix'.
    fix aux' 3; destruct c; constructor.
    + intuition auto.
    + auto.
  - eapply X20; eauto.
    clear -o aux.
    induction o; constructor; auto.
    clear -a0 aux. revert a0.
    induction a0; constructor; auto.
  - eapply X; eauto.
  - eapply X0; eauto.
  - eapply X1; eauto.
  - eapply X2; eauto.
  - eapply X3; eauto.
  - eapply X4; eauto.
  - eapply X5; eauto.
  - eapply X6; eauto.
  - eapply X7; eauto.
  - eapply X8; eauto.
  - eapply X25; eauto.
  - eapply X26; eauto.
  - eapply X27; eauto.
Defined.
Register Scheme cumulSpec0_rect as rect_dep for cumulSpec0.

Abbreviation cumulSpec0_ind_all := cumulSpec0_rect (only parsing).

Definition cumulSpec0_rec
  : forall cf typing (Σ : global_env_ext)
           (P : forall cf Σ Γ pb u v, @cumulSpec0 cf typing Σ Γ pb u v -> Set),
    _
  := cumulSpec0_rect.

Definition cumulSpec0_ind
  : forall cf typing (Σ : global_env_ext)
           (P : forall cf Σ Γ pb u v, @cumulSpec0 cf typing Σ Γ pb u v -> Prop),
    _
  := cumulSpec0_rec.

Lemma convSpec0_ind_all :
  forall cf typing (Σ : global_env_ext)
         (P : forall cf Σ Γ pb u v, @cumulSpec0 cf typing Σ Γ pb u v -> Type),

        (* beta *)
       (forall (Γ : context) (na : aname) (t b a : term),
        P cf Σ Γ Conv (tApp (tLambda na t b) a) (b {0 := a}) (cumul_beta _ _ _ _ _ _ _ _)) ->

        (* let *)
       (forall (Γ : context) (na : aname) (b t b' : term), P cf Σ Γ Conv (tLetIn na b t b') (b' {0 := b}) (cumul_zeta _ _ _ _ _ _ _ _)) ->

       (forall (Γ : context) (i : nat) (body : term)
               (pf : option_map decl_body (nth_error Γ i) = Some (Some body)),
           P cf Σ Γ Conv (tRel i) ((lift0 (S i)) body) (cumul_rel _ _ _ _ _ _ pf)) ->

    (* iota_rel *)
    (forall (Γ : context) (pb : conv_pb) (ci : case_info) (c : nat) (u : Instance.t) (args : list term)
            (p : predicate term) (brs : list (branch term)) T br
            (Htyp : typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args) T)
            (Hrel : is_relevant typing Σ Γ T)
            (Hbrs : nth_error brs c = Some br)
            (Hnargs : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat),
        P cf Σ Γ pb (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
          (iota_red ci.(ci_npar) p args br)
          (cumul_iota_rel _ _ _ _ _ _ _ _ _ _ _ _ Htyp Hrel Hbrs Hnargs)) ->

    (* iota_irrel *)
    (forall (Γ : context) (pb : conv_pb) ci mdecl idecl cdecl params indices c p brs br,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    forall (Htyp : typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (params++indices)))
    (Hrel : is_irrelevant typing Σ Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (params++indices)))
    (Hbrs : nth_error (idecl.(ind_ctors)) 0 = Some cdecl)
    (Hbr : nth_error brs 0 = Some br),
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    let nargs := ci.(ci_npar) in
    let ci_br := mk_case_info ci.(ci_ind) nargs Irrelevant in
    let get_proj x := make_projections ci_br x p.(pparams) p.(puinst) p.(pcontext) cbty.1 (map decl_type cbty.1) in 
    forall (Hconv : Σ ;;; Γ ,,, cbty.1 ⊢ lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) ≤s[pb] cbty.2),
        P cf Σ Γ pb (tCase ci p c brs) (iota_red nargs p (get_proj c) br)
          (cumul_iota_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ Htyp Hrel Hbrs Hbr Hconv)) ->

    (* fix unfolding *)
    (forall (Γ : context) (pb : conv_pb) (mfix : mfixpoint term) (idx : nat) (args : list term) (narg : nat) (fn : term) T
            (Htyp : typing Σ Γ (mkApps (tFix mfix idx) args) T)
            (Hrel : is_relevant typing Σ Γ T)
            (Hufix : unfold_fix mfix idx = Some (narg, fn))
            (Hisctor : is_constructor narg args = true),
        P cf Σ Γ pb (mkApps (tFix mfix idx) args) (mkApps fn args)
          (cumul_fix _ _ _ _ _ _ _ _ _ _ Htyp Hrel Hufix Hisctor)) ->

      (* cofix unfolding *)
       (forall (Γ : context) ci (p : predicate term) (mfix : mfixpoint term) (idx : nat)
               (args : list term) (narg : nat) (fn : term) (brs : list (branch term))
               (Hucofix : unfold_cofix mfix idx = Some (narg, fn)),
           P cf Σ Γ Conv (tCase ci p (mkApps (tCoFix mfix idx) args) brs) (tCase ci p (mkApps fn args) brs)
             (cumul_cofix_case _ _ _ _ _ _ _ _ _ _ _ _ Hucofix)) ->

       (forall (Γ : context) (p : projection) (mfix : mfixpoint term) (idx : nat) (args : list term)
               (narg : nat) (fn : term)
               (Hucofix : unfold_cofix mfix idx = Some (narg, fn)),
           P cf Σ Γ Conv (tProj p (mkApps (tCoFix mfix idx) args)) (tProj p (mkApps fn args))
             (cumul_cofix_proj _ _ _ _ _ _ _ _ _ _ Hucofix)) ->

        (* constant unfolding *)
       (forall (Γ : context) c (decl : constant_body) (body : term)
               (Hdecl_decl : declared_constant Σ c decl)
               (u : Instance.t)
               (Hdecl_body : cst_body decl = Some body),
           P cf Σ Γ Conv (tConst c u) (subst_instance u body)
             (cumul_delta _ _ _ _ _ _ _ Hdecl_decl _ Hdecl_body)) ->

        (* Proj *)
       (forall (Γ : context)p (args : list term) (u : Instance.t)
               (arg : term)
               (Hargs : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg),
           P cf Σ Γ Conv (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg
             (cumul_proj _ _ _ _ _ _ _ _ Hargs)) ->

        (* transitivity *)
       (forall (Γ : context) (t u v A : term)
               (Hclosed_ctx : is_closed_context Γ) 
               (Ht : typing Σ Γ t A)
               (Hu : typing Σ Γ u A)
               (Hv : typing Σ Γ v A)
               (Htu : cumulSpec0 typing Σ Γ Conv t u) (_ : P cf Σ Γ Conv t u Htu)
               (Huv : cumulSpec0 typing Σ Γ Conv u v) (_ : P cf Σ Γ Conv u v Huv),
           P cf Σ Γ Conv t v
             (cumul_Trans _ _ _ _ _ _ _ _ Hclosed_ctx Ht Hu Hv Htu Huv)) ->

        (* symmetry *)
       (forall (Γ : context) (t u : term)
               (Hut : cumulSpec0 typing Σ Γ Conv u t) (_ : P cf Σ Γ Conv u t Hut),
           P cf Σ Γ Conv t u
             (cumul_Sym _ _ _ _ _ _ Hut)) ->

        (* reflexivity *)
        (forall (Γ : context) (t : term),
            P cf Σ Γ Conv t t
              (cumul_Refl _ _ _ _ _)) ->

        (* congruence rules *)

        (forall (Γ : context) (t t' u u' : term)
                (Htt' : cumulSpec0 typing Σ Γ Conv t t') (_ : P cf Σ Γ Conv t t' Htt')
                (Huu' : cumulSpec0 typing Σ Γ Conv u u') (_ : P cf Σ Γ Conv u u' Huu'),
            P cf Σ Γ Conv (tApp t u) (tApp t' u')
              (cumul_App _ _ _ _ _ _ _ _ Htt' Huu')) ->

        (forall (Γ : context) (na na' : aname) (ty ty' t t' : term)
                (Hna : eq_binder_annot na na')
                (Hty : cumulSpec0 typing Σ Γ Conv ty ty') (_ : P cf Σ Γ Conv ty ty' Hty)
                (Ht : cumulSpec0 typing Σ (Γ ,, vass na ty) Conv t t') ( _ : P cf Σ (Γ ,, vass na ty) Conv t t' Ht),
            P cf Σ Γ Conv (tLambda na ty t) (tLambda na' ty' t')
              (cumul_Lambda _ _ _ _ _ _ _ _ _ _ Hna Hty Ht)) ->

        (forall (Γ : context) (na na' : binder_annot name) (a a' b b' : term)
                (Hna : eq_binder_annot na na')
                (Ha : cumulSpec0 typing Σ Γ Conv a a') (_ : P cf Σ Γ Conv a a' Ha)
                (Hb : cumulSpec0 typing Σ (Γ,, vass na a) Conv b b') (_ : P cf Σ (Γ,, vass na a) Conv b b' Hb),
            P cf Σ Γ Conv (tProd na a b) (tProd na' a' b')
              (cumul_Prod _ _ _ _ _ _ _ _ _ _ Hna Ha Hb)) ->

     (forall (Γ : context) (na na' : binder_annot name) (t t' ty ty' u u' : term)
             (Hna : eq_binder_annot na na')
             (Ht : cumulSpec0 typing Σ Γ Conv t t') (_ : P cf Σ Γ Conv t t' Ht)
             (Hty : cumulSpec0 typing Σ Γ Conv ty ty') (_ : P cf Σ Γ Conv ty ty' Hty)
             (Hu : cumulSpec0 typing Σ (Γ,, vdef na t ty) Conv u u') (_ : P cf Σ (Γ,, vdef na t ty) Conv u u' Hu),
         P cf Σ Γ Conv (tLetIn na t ty u) (tLetIn na' t' ty' u')
           (cumul_LetIn _ _ _ _ _ _ _ _ _ _ _ _ Hna Ht Hty Hu)) ->

      (forall (Γ : context) (indn : case_info) (p p' : predicate term)
              (c c' : term) (brs brs' : list (branch term))
              (Hp : cumul_predicate (fun Γ => cumulSpec0 typing Σ Γ Conv) (compare_universe Σ Conv) Γ p p')
              (_ : cumul_predicate_dep Hp (fun Γ => P cf Σ Γ Conv) (fun l l' _ => True))
              (Hc : cumulSpec0 typing Σ Γ Conv c c') (_ : P cf Σ Γ Conv c c' Hc)
              (Hbody : cumul_branches (fun Γ => cumulSpec0 typing Σ Γ Conv) Γ p brs brs')
              (_ : All2_dep
                     (fun br br' Hc => P cf Σ (Γ,,, inst_case_branch_context p br) Conv (bbody br) (bbody br') (snd Hc)) Hbody),
          P cf Σ Γ Conv (tCase indn p c brs) (tCase indn p' c' brs')
            (cumul_Case _ _ _ _ _ _ _ _ _ _ _ Hp Hc Hbody)) ->

       (forall (Γ : context)
               (p : projection) (c c' : term)
               (Hc : cumulSpec0 typing Σ Γ Conv c c') (_ : P cf Σ Γ Conv c c' Hc),
           P cf Σ Γ Conv (tProj p c) (tProj p c')
             (cumul_Proj _ _ _ _ _ _ _ Hc)) ->

       (forall (Γ : context)
               (mfix : mfixpoint term) (mfix' : list (def term)) (idx : nat)
               (H : cumul_mfixpoint (fun Γ => cumulSpec0 typing Σ Γ Conv) Γ mfix mfix')
               (_ : All2_dep
                      (fun x y H
                       => P cf Σ Γ Conv (dtype x) (dtype y) (fst H) × P cf Σ (Γ,,, fix_context mfix) Conv (dbody x) (dbody y) (fst (snd H)))
                      H),
           P cf Σ Γ Conv (tFix mfix idx) (tFix mfix' idx)
             (cumul_Fix _ _ _ _ _ _ _ H)) ->

       (forall (Γ : context)
               (mfix : mfixpoint term) (mfix' : list (def term)) (idx : nat)
               (H : cumul_mfixpoint (fun Γ => cumulSpec0 typing Σ Γ Conv) Γ mfix mfix')
               (_ : All2_dep
                      (fun x y H
                       => P cf Σ Γ Conv (dtype x) (dtype y) (fst H) × P cf Σ (Γ,,, fix_context mfix) Conv (dbody x) (dbody y) (fst (snd H)))
                      H),
           P cf Σ Γ Conv (tCoFix mfix idx) (tCoFix mfix' idx)
             (cumul_CoFix _ _ _ _ _ _ _ H)) ->

      (forall Γ p p' (e : onPrims (cumulSpec0 typing Σ Γ Conv) (eq_universe Σ) p p'),
        onPrims_dep (cumulSpec0 typing Σ Γ Conv) (eq_universe Σ) (P cf Σ Γ Conv) (fun _ _ _ => True) p p' e ->
        P cf Σ Γ Conv (tPrim p) (tPrim p') (cumul_Prim _ _ _ _ _ _ e)) ->

      (* cumulativity rules *)

      (forall (Γ : context) (i : inductive) (u u' : Instance.t)
              (args args' : list term)
              (Hu : cumul_Ind_univ Σ Conv i #|args| u u')
              (Hargs : All2 (cumulSpec0 typing Σ Γ Conv) args args')
              (_ : All2_dep (P cf Σ Γ Conv) Hargs),
          P cf Σ Γ Conv (mkApps (tInd i u) args) (mkApps (tInd i u') args')
            (cumul_Ind _ _ _ _ _ _ _ _ _ Hu Hargs)) ->

    (forall (Γ : context) (i : inductive) (k : nat)
            (u u' : Instance.t) (args args' : list term)
            (Hu : cumul_Construct_univ Σ Conv i k #|args| u u')
            (Hargs : All2 (cumulSpec0 typing Σ Γ Conv) args args')
            (_ : All2_dep (P cf Σ Γ Conv) Hargs),
        P cf Σ Γ Conv (mkApps (tConstruct i k u) args) (mkApps (tConstruct i k u') args')
          (cumul_Construct _ _ _ _ _ _ _ _ _ _ Hu Hargs)) ->

      (forall (Γ : context) (s s' : sort)
              (Hs : compare_sort Σ Conv s s'),
          P cf Σ Γ Conv (tSort s) (tSort s')
            (cumul_Sort _ _ _ _ _ _ Hs)) ->

      (forall (Γ : context) (c : kername) (u u' : Instance.t)
              (Hu : cmp_universe_instance (compare_universe Σ Conv) u u'),
          P cf Σ Γ Conv (tConst c u) (tConst c u')
            (cumul_Const _ _ _ _ _ _ _ Hu)) ->

      (forall (Γ : context) (pb : conv_pb) t u A Ht Hu HA,
        P cf Σ Γ pb t u
          (cumul_PI _ _ _ _ t u A Ht  Hu HA)) ->

      (forall (Γ : context) (pb : conv_pb) nA t u A B Ht Hu Hrec,
        P cf Σ (Γ ,, vass nA A) Conv _ _ Hrec ->
        P cf Σ Γ pb t u
          (cumul_η_fun _ _ _ _ nA t u A B Ht Hu Hrec)) ->

    (forall (Γ : context) (pb : conv_pb) t u p mdecl idecl cdecl pdecl univ args
     (Hdecl : declared_projection Σ p mdecl idecl cdecl pdecl), 
    let ind := p.(proj_ind) in
    forall 
    (Ht : typing Σ Γ t (mkApps (tInd ind univ) args))
    (Hu : typing Σ Γ u (mkApps (tInd ind univ) args)),
    let nargs := mdecl.(ind_npars) in
    let build_record := tConstruct ind 0 univ in
    let get_proj x i _ := tProj (mkProjection ind nargs i) x in
    forall 
    (Hrec : Σ ;;; Γ ⊢ mkApps build_record
                (args ++ mapi (get_proj t) (idecl.(ind_projs))) 
         ≤s[Conv] mkApps build_record
                (args ++ mapi (get_proj u) (idecl.(ind_projs)))),
      P cf Σ Γ Conv _ _ Hrec ->
      P cf Σ Γ pb t u
        (cumul_η_record _ _ _ _ t u p mdecl idecl cdecl pdecl univ args Hdecl Ht Hu Hrec)) ->

    forall (Γ : context) (t t0 : term) (Ht : cumulSpec0 typing Σ Γ Conv t t0), P cf Σ Γ Conv t t0 Ht.
Proof.
  intros.
  remember Conv as pb eqn:Hpb in Ht |- *.
  induction Ht; eauto; subst.
  all: exactly_once (idtac; multimatch goal with H : _ |- _ => eapply H end; eauto).
  5:{ destruct X28; constructor; auto. eapply All2_dep_impl; tea; intuition auto. }
  all: cbv [cumul_predicate_dep] in *.
  all: repeat destruct ?; subst.
  all: destruct_head'_prod.
  all: repeat split; eauto.
  all: eapply All2_dep_impl; tea; cbv beta; intuition auto.
Defined.
*)