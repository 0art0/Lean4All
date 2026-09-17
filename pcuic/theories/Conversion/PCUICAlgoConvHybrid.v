(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICCases PCUICCumulativitySpec PCUICTyping PCUICEquality
  PCUICAlgoConv PCUICNormal.
From Equations Require Import Equations.

(** Hybrid conversion uses ordinary weak-head comparison, with deep
   normalization for irrelevant-case type tests. Blocked proof matches
   compare predicates and branches, relating scrutinees by proof irrelevance.
   Neutral embedding compares the inferred and expected types
   algorithmically. Longer notes: [proof-commentary.md#pcuicalgoconvhybrid]. *)
Local Open Scope type_scope.

Inductive blocked_irrelevant_case {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (ci : case_info) (p : predicate term) (c : term)
    : list (branch term) -> Type :=
| blocked_singleton brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    normal_form_eqb Σ nl nr = false -> blocked_irrelevant_case Σ Γ ci p c brs
| blocked_empty mdecl idecl indices :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_ctors) = [] ->
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    blocked_irrelevant_case Σ Γ ci p c [].

Lemma blocked_irrelevant_case_whne {cf : checker_flags} Σ Γ ci p c brs :
  blocked_irrelevant_case Σ Γ ci p c brs -> PCUICNormal.whne Σ Γ (tCase ci p c brs).
Proof.
  destruct 1.
  - eapply dn_whne_case_irrel; eassumption.
  - eapply dn_whne_case_empty; eassumption.
Qed.

(** Typed sequences of the new weak-head reduction. These do not contain
    declarative conversion proofs; their soundness is a separate obligation. *)
Inductive hybrid_red_typed {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (A : term) : term -> term -> Type :=
| hred_refl t : typing Σ Γ t A -> hybrid_red_typed Σ Γ A t t
| hred_step t v u : typing Σ Γ t A -> PCUICNormal.whred1 Σ Γ t v ->
    hybrid_red_typed Σ Γ A v u -> hybrid_red_typed Σ Γ A t u.

Reserved Notation " Σ ;;; Γ ⊢ t ≤H↑[ pb ] u : A " (at level 50, Γ, t, u at next level).
Reserved Notation " Σ ;;; Γ ⊢ t ≤H↓[ pb ] u : A " (at level 50, Γ, t, u at next level).
Reserved Notation " Σ ;;; Γ ⊢ t ~H↑[ pb ] u ▹ A " (at level 50, Γ, t, u at next level).
Reserved Notation " Σ ;;; Γ ⊢ t ~H↓[ pb ] u ▹ A " (at level 50, Γ, t, u at next level).

Local Unset Elimination Schemes.
Inductive hybrid_conv_check {cf : checker_flags}
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=
| hcc_irrel : forall t u A,
    typing Σ Γ t A -> typing Σ Γ u A -> is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≤H↑[pb] u : A
| hcc_red : forall t u A B t' u' s,
    typing Σ Γ A (tSort s) ->
    hybrid_red_typed Σ Γ (tSort s) A B ->  whnf Σ Γ B ->
    hybrid_red_typed Σ Γ B t t' ->         whnf Σ Γ t' ->
    hybrid_red_typed Σ Γ B u u' ->         whnf Σ Γ u' ->
    Σ ;;; Γ ⊢ t' ≤H↓[pb] u' : B ->
    Σ ;;; Γ ⊢ t ≤H↑[pb] u : A
with hybrid_conv_whnf {cf : checker_flags}
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=
| hcd_ne : forall t u A M s,
    typing Σ Γ A (tSort s) ->
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    whne Σ Γ A ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~H↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ M ≤H↑[Conv] A : tSort s ->
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : A
| hcd_ne_type : forall t u s M S,
    typing Σ Γ (tSort s) (tSort S) ->
    typing Σ Γ t (tSort s) ->
    typing Σ Γ u (tSort s) ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~H↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ M ≤H↑[Conv] tSort s : tSort S ->
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : tSort s
| hcd_ne_ind : forall t u i univ args M s,
    typing Σ Γ (mkApps (tInd i univ) args) (tSort s) ->
    typing Σ Γ t (mkApps (tInd i univ) args) ->
    typing Σ Γ u (mkApps (tInd i univ) args) ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~H↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ M ≤H↑[Conv] mkApps (tInd i univ) args : tSort s ->
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : mkApps (tInd i univ) args
| hcd_PI : forall t u A,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : A
| hcd_eta_fun : forall na t u A B,
    lift_typing typing Σ Γ (j_vass na A) ->
    typing Σ Γ t (tProd na A B) ->
    typing Σ Γ u (tProd na A B) ->
    whnf Σ Γ t -> whnf Σ Γ u ->
    Σ ;;; Γ ,, vass na A ⊢ tApp (lift0 1 t) (tRel 0) ≤H↑[Conv] tApp (lift0 1 u) (tRel 0) : B ->
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : tProd na A B
| hcd_eta_record : forall t u p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    let ind := p.(proj_ind) in
    let nargs := mdecl.(ind_npars) in
    #|args| = nargs ->
    typing Σ Γ t (mkApps (tInd ind univ) args) ->
    typing Σ Γ u (mkApps (tInd ind univ) args) ->
    whnf Σ Γ t -> whnf Σ Γ u ->
    Alli (fun i pd =>
            Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
                 ≤H↑[Conv] tProj (mkProjection ind nargs i) u
                 : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
         0 idecl.(ind_projs) ->
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : mkApps (tInd ind univ) args
| hcd_Sort : forall s s' S,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ S ->
    compare_sort Σ Conv s s' ->
    compare_sort Σ Conv (Sort.super s') S ->
    Σ ;;; Γ ⊢ tSort s ≤H↓[pb] tSort s' : tSort S
| hcd_Prod : forall na na' a a' b b' s1 s2 S,
    eq_binder_annot na na' ->
    lift_typing typing Σ Γ (j_vass_s na a s1) ->
    lift_typing typing Σ Γ (j_vass_s na' a' s1) ->
    wf_sort Σ (Sort.sort_of_product s1 s2) -> wf_sort Σ S ->
    compare_sort Σ Conv (Sort.sort_of_product s1 s2) S ->
    Σ ;;; Γ ⊢ a ≤H↑[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤H↑[pb] b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na a b ≤H↓[pb] tProd na' a' b' : tSort S
| hcd_Ind : forall i u u' s S args args' mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤H↑[Conv] v : A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    wf_sort Σ s -> wf_sort Σ S ->
    compare_sort Σ Conv s S ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
    typing Σ Γ (mkApps (tInd i u') args') (tSort S) ->
    Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤H↓[pb] mkApps (tInd i u') args' : tSort S
| hcd_Construct : forall i k u u' A T s args args' mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤H↑[Conv] v : A0) (typing Σ) Γ
      (type_of_constructor mdecl cdecl (i, k) u) args args' T ->
    typing Σ Γ A (tSort s) ->
    Σ ;;; Γ ⊢ T ≤H↑[Conv] A : tSort s ->
    typing Σ Γ (mkApps (tConstruct i k u) args) A ->
    typing Σ Γ (mkApps (tConstruct i k u') args') A ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args ≤H↓[pb] mkApps (tConstruct i k u') args' : A
(* An APPLIED cofixpoint is a weak head normal form too, and at a non-record
   coinductive type no other rule reaches it; the spine mirrors
   [dn_normal_cofix], exactly as [hcd_Construct]'s mirrors
   [dn_normal_construct]. *)
| hcd_CoFix : forall mfix mfix' idx decl A T s args args',
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤H↑[Conv] u : A) Γ mfix mfix' ->
    conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤H↑[Conv] v : A0) (typing Σ) Γ
      decl.(dtype) args args' T ->
    typing Σ Γ A (tSort s) ->
    Σ ;;; Γ ⊢ T ≤H↑[Conv] A : tSort s ->
    typing Σ Γ (mkApps (tCoFix mfix idx) args) A ->
    typing Σ Γ (mkApps (tCoFix mfix' idx) args') A ->
    Σ ;;; Γ ⊢ mkApps (tCoFix mfix idx) args ≤H↓[pb] mkApps (tCoFix mfix' idx) args' : A
with hybrid_conv_ne {cf : checker_flags}
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=
| hcn_Rel : forall n A,
    typing Σ Γ (tRel n) A ->
    Σ ;;; Γ ⊢ tRel n ~H↑[pb] tRel n ▹ A
| hcn_Const : forall c decl u u',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constant Σ c decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tConst c u ~H↑[pb] tConst c u' ▹ decl.(cst_type)@[u]
| hcn_App : forall t t' a a' na A B s,
    typing Σ Γ (tProd na A B) (tSort s) ->
    Σ ;;; Γ ⊢ t ~H↓[Conv] t' ▹ tProd na A B ->
    Σ ;;; Γ ⊢ a ≤H↑[Conv] a' : A ->
    whne Σ Γ (tApp t a) -> whne Σ Γ (tApp t' a') ->
    Σ ;;; Γ ⊢ tApp t a ~H↑[pb] tApp t' a' ▹ B {0 := a}
(* The scrutinees are compared at whatever types the neutral comparison
   INFERS for them.  Those need not be the predicate's inductive type
   syntactically: a scrutinee of type [vec (id nat) n] matched with parameter
   [nat] infers [vec (id nat) n].  The predicate's type is recorded as a
   typing premise instead, and soundness moves the comparison to it. *)
| hcn_Case_rel : forall ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl C C',
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
    let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p ps mdecl idecl ptm brs ->
    typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
    is_relevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    is_relevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices')) ->
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤H↑[Conv] u : A) (compare_universe Σ Conv) Γ p p' pty ps ->
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    typing Σ Γ c' (mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices')) ->
    Σ ;;; Γ ⊢ c ~H↓[Conv] c' ▹ C ->
    Σ ;;; Γ ⊢ c' ~H↓[Conv] c ▹ C' ->
    cumul_branches (fun Γ t u A => Σ ;;; Γ ⊢ t ≤H↑[Conv] u : A) Γ p brs brs' typs ->
    Σ ;;; Γ ⊢ tCase ci p c brs ~H↑[pb] tCase ci p' c' brs' ▹ mkApps ptm (indices ++ [c])
| hcn_Case_irrel : forall ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
    let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p ps mdecl idecl ptm brs ->
    typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
    blocked_irrelevant_case Σ Γ ci p c brs ->
    blocked_irrelevant_case Σ Γ ci p' c' brs' ->
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    typing Σ Γ c' (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤H↑[Conv] u : A) (compare_universe Σ Conv) Γ p p' pty ps ->
    cumul_branches (fun Γ t u A => Σ ;;; Γ ⊢ t ≤H↑[Conv] u : A) Γ p brs brs' typs ->
    Σ ;;; Γ ⊢ tCase ci p c brs ~H↑[pb] tCase ci p' c' brs' ▹ mkApps ptm (indices ++ [c])
| hcn_Proj : forall p c c' u mdecl idecl cdecl pdecl args s,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
    Σ ;;; Γ ⊢ c ~H↓[Conv] c' ▹ mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ ⊢ tProj p c ~H↑[pb] tProj p c' ▹ subst0 (c :: List.rev args) pdecl.(proj_type)@[u]
| hcn_Fix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤H↑[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tFix mfix idx ~H↑[pb] tFix mfix' idx ▹ decl.(dtype)
with hybrid_conv_ne_whnf {cf : checker_flags}
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=
| hcnw_red : forall t u A B s,
    Σ ;;; Γ ⊢ t ~H↑[Conv] u ▹ A ->
    typing Σ Γ A (tSort s) ->
    hybrid_red_typed Σ Γ (tSort s) A B ->
    whnf Σ Γ B ->
    Σ ;;; Γ ⊢ t ~H↓[pb] u ▹ B
where " Σ ;;; Γ ⊢ t ≤H↑[ pb ] u : A" := (@hybrid_conv_check _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ≤H↓[ pb ] u : A" := (@hybrid_conv_whnf _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ~H↑[ pb ] u ▹ A" := (@hybrid_conv_ne _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ~H↓[ pb ] u ▹ A" := (@hybrid_conv_ne_whnf _ Σ Γ pb t u A) : type_scope.

Set Elimination Schemes.
Scheme hybrid_conv_check_rect := Induction for hybrid_conv_check Sort Type
  with hybrid_conv_whnf_rect := Induction for hybrid_conv_whnf Sort Type
  with hybrid_conv_ne_rect := Induction for hybrid_conv_ne Sort Type
  with hybrid_conv_ne_whnf_rect := Induction for hybrid_conv_ne_whnf Sort Type.
Combined Scheme hybrid_conv_mutrect from hybrid_conv_check_rect,
  hybrid_conv_whnf_rect, hybrid_conv_ne_rect, hybrid_conv_ne_whnf_rect.

Lemma hybrid_red_source {cf : checker_flags} Σ Γ A t u :
  hybrid_red_typed Σ Γ A t u -> typing Σ Γ t A.
Proof. destruct 1; assumption. Qed.
Lemma hybrid_red_target {cf : checker_flags} Σ Γ A t u :
  hybrid_red_typed Σ Γ A t u -> typing Σ Γ u A.
Proof. induction 1; assumption. Qed.
Lemma hybrid_red_trans {cf : checker_flags} Σ Γ A t v u :
  hybrid_red_typed Σ Γ A t v -> hybrid_red_typed Σ Γ A v u ->
  hybrid_red_typed Σ Γ A t u.
Proof. induction 1; intro h; [exact h|]. econstructor; eauto. Qed.
