(** Simultaneous induction on typing and typed conversion. Unlike
   [typing_size], [typing_size'] counts the conversion premise of
   [type_Conv], allowing the measure to decrease across both relations. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICOnFreeVars PCUICEquality
     PCUICCases PCUICTyping PCUICCumulativitySpec PCUICNatLiteralShape PCUICEraseAnnotations.

Set Default Goal Selector "!".

(** [All3] has no size function in [All_Forall.v]; add one. *)
Section All3Size.
  Context {A B C} (P : A -> B -> C -> Type) (fn : forall x y z, P x y z -> size).
  Fixpoint all3_size {l1 l2 l3} (f : All3 P l1 l2 l3) : size :=
    match f with
    | All3_nil => 0
    | All3_cons _ _ _ _ _ _ rxyz r => fn _ _ _ rxyz + all3_size r
    end.
End All3Size.

(** The same for the two-sided telescope walk of [conv_predicate]. *)
Section ConversionCtxInstSize.
  Context {conv_relation : context -> term -> term -> term -> Type}
          (fn : forall Γ t u A, conv_relation Γ t u A -> size).
  Fixpoint conv_ctx_inst_size {Γ inst inst' Δ}
      (c : conv_ctx_inst conv_relation Γ inst inst' Δ) : size :=
    match c with
    | conv_ctx_inst_nil => 0
    | conv_ctx_inst_ass _ _ _ _ _ _ _ _ r c => fn _ _ _ _ r + conv_ctx_inst_size c
    | conv_ctx_inst_def _ _ _ _ _ _ _ c => conv_ctx_inst_size c
    end.

  (** The walk over a SPINE compares three terms per annotation, so its size
      adds the three comparisons of each step. *)
  Fixpoint conv_spine_inst_size {Γ sp sp' Δ}
      (c : conv_spine_inst conv_relation Γ sp sp' Δ) : size :=
    match c with
    | conv_spine_inst_nil => 0
    | conv_spine_inst_ass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd rc ra c =>
        fn _ _ _ _ rd + fn _ _ _ _ rc + fn _ _ _ _ ra + conv_spine_inst_size c
    | conv_spine_inst_def _ _ _ _ _ _ _ c => conv_spine_inst_size c
    end.
End ConversionCtxInstSize.

(** The comparison of two primitive values: an array compares its type, its
    default and, pairwise, its values. *)
Section ConversionPrimsSize.
  Context {conv_relation : context -> term -> term -> term -> Type}
          (fn : forall Γ t u A, conv_relation Γ t u A -> size).
  Definition conv_prims_size {Re Γ p p'} (c : conv_prims conv_relation Re Γ p p') : size :=
    match c with
    | conv_prims_int _ | conv_prims_float _ | conv_prims_string _ => 0
    | conv_prims_array _ _ _ hty hdef hvals =>
        fn _ _ _ _ hty + fn _ _ _ _ hdef + all2_size _ (fun _ _ h => fn _ _ _ _ h) hvals
    end.
End ConversionPrimsSize.

(** ** Sizes of the auxiliary judgement forms, parameterised by an abstract
       [typing] and a size function on it. *)
Section AuxSizes.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context {typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type}.
  Context (tsize : forall Σ Γ t T, typing Σ Γ t T -> size).

  Definition is_relevant_size {Σ Γ A} (h : is_relevant typing Σ Γ A) : size :=
    tsize _ _ _ _ (h.π2).1.

  Definition is_irrelevant_size {Σ Γ A} (h : is_irrelevant typing Σ Γ A) : size :=
    tsize _ _ _ _ (h.π2).1.

  Definition csc_size {Σ Γ ci p ps mdecl idecl indices predctx}
    (c : case_side_conditions
           (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
           typing Σ Γ ci p ps mdecl idecl indices predctx) : size :=
    match c with
    | case_side_info _ _ _ wf_pctx _ _ _ ind_inst _ _ _ _ =>
        Nat.max (All_local_env_size (tsize Σ) _ wf_pctx)
                (ctx_inst_size _ tsize ind_inst)
    end.

  Definition cbt_size {Σ Γ ci p ps mdecl idecl ptm brs}
    (c : case_branch_typing
           (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
           typing Σ Γ ci p ps mdecl idecl ptm brs) : size :=
    match c with
    | case_branch_info _ brs_ty =>
        all2i_size _ (fun i x y p =>
          Nat.max (All_local_env_size (tsize Σ) _ p.2.1)
                  (Nat.max (tsize _ _ _ _ p.2.2.1) (tsize _ _ _ _ p.2.2.2))) brs_ty
    end.

  (** The same two measures for the bundles of [type_Case], whose local
      contexts are in the curried form [All_local_env_c]. *)
  Definition csc_c_size {Σ Γ ci p ps mdecl idecl indices predctx}
    (c : case_side_conditions
           (fun Σ Γ => All_local_env_c (typing Σ) Γ)
           typing Σ Γ ci p ps mdecl idecl indices predctx) : size :=
    match c with
    | case_side_info _ _ _ wf_pctx _ _ _ ind_inst _ _ _ _ =>
        Nat.max (All_local_env_c_size (tsize Σ) _ wf_pctx)
                (ctx_inst_size _ tsize ind_inst)
    end.

  Definition cbt_c_size {Σ Γ ci p ps mdecl idecl ptm brs}
    (c : case_branch_typing
           (fun Σ Γ => All_local_env_c (typing Σ) Γ)
           typing Σ Γ ci p ps mdecl idecl ptm brs) : size :=
    match c with
    | case_branch_info _ brs_ty =>
        all2i_size _ (fun i x y p =>
          Nat.max (All_local_env_c_size (tsize Σ) _ p.2.1)
                  (Nat.max (tsize _ _ _ _ p.2.2.1) (tsize _ _ _ _ p.2.2.2))) brs_ty
    end.
End AuxSizes.


(** ** The size of a [convSpec0] derivation.

    [typing] is a *parameter* of [convSpec0], so the measure has to take the
    size function on [typing] as an argument -- there is no way to "look
    inside" an abstract [typing] derivation otherwise.  This is exactly the
    device already used in the repo for [ctx_inst_size] / [branches_size]. *)
Section ConversionSize.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context {typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type}.
  Context (tsize : forall Σ Γ t T, typing Σ Γ t T -> size).
  Context {Σ : global_env_ext}.

  Abbreviation mx := Nat.max.

  (** NB [Γ] is a *non-uniform* parameter of [convSpec0] (see [conv_Lambda]), hence they are arguments of the fixpoint. *)
  Fixpoint convSpec0_size {Γ  t u A} (d : convSpec0 typing Σ Γ  t u A)
    {struct d} : size :=
    match d with
    (*  1 *) | conv_Trans _ _ _ _ _ c1 c2 =>
                 S (mx (convSpec0_size c1) (convSpec0_size c2))
    (*  2 *) | conv_Sym _ _ _ c => S (convSpec0_size c)
    (*  3 *) | conv_Refl _ _ h => S (tsize _ _ _ _ h)
    (*  4 *) | conv_Conv _ _ _ _ _ c1 h c2 =>
                 S (mx (convSpec0_size c1)
                    (mx (tsize _ _ _ _ h) (convSpec0_size c2)))
    (* The two saturated nodes carry a walk over their arguments, so the
       measure has to dominate it. *)
    (*  5 *) | conv_Ind _ _ _ _ _ _ _ w _ _ _ _ ha =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                       (conv_ctx_inst_size
                          (fun _ _ _ _ c => convSpec0_size c) ha))
    (*  6 *) | conv_Construct _ _ _ _ _ _ _ _ _ w _ _ _ _ ha =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                       (conv_ctx_inst_size
                          (fun _ _ _ _ c => convSpec0_size c) ha))
    (*  7 *) | conv_Sort _ _ w _ _ _ => S (All_local_env_size (tsize Σ) _ w)
    (*  8 *) | conv_Const _ _ _ _ w _ _ _ _ => S (All_local_env_size (tsize Σ) _ w)
    (*  9 *) | conv_App _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt cA cB c1 c2 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (convSpec0_size cA)
                    (mx (convSpec0_size cB)
                     (mx (convSpec0_size c1) (convSpec0_size c2)))))
    (* 10 *) | conv_Lambda _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt c1 ccod c2 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (convSpec0_size ccod)
                     (mx (convSpec0_size c1) (convSpec0_size c2))))
    (* 11 *) | conv_Prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt c1 c2 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (convSpec0_size c1) (convSpec0_size c2)))
    (* 12 *) | conv_LetIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt c1 c2 ccod c3 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (convSpec0_size ccod)
                    (mx (convSpec0_size c1)
                    (mx (convSpec0_size c2) (convSpec0_size c3)))))
    (* 13 *) | conv_Case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    Hret Hside Hbrty Hres Hret' Hside' Hbrty' Hp Hc Hbrs Hright =>
                 S (mx (tsize _ _ _ _ Hret)
                    (mx (csc_size tsize Hside)
                    (mx (cbt_size tsize Hbrty)
                    (mx (tsize _ _ _ _ Hres)
                    (mx (tsize _ _ _ _ Hret')
                    (mx (csc_size tsize Hside')
                    (mx (cbt_size tsize Hbrty')
                    (mx (conv_ctx_inst_size (fun _ _ _ _ c => convSpec0_size c)
                           Hp.1
                         + convSpec0_size ((Hp.2).2).2)
                    (mx (convSpec0_size Hc)
                    (mx (all3_size _ (fun _ _ _ b => convSpec0_size b.2) Hbrs)
                        (tsize _ _ _ _ Hright)))))))))))
    (* 14 *) | conv_Proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hpars c _ =>
                 S (mx (tsize _ _ _ _ hs)
                    (mx (conv_ctx_inst_size
                           (fun _ _ _ _ c => convSpec0_size c) hpars)
                        (convSpec0_size c)))
    (* 15 *) | conv_Fix _ _ _ _ _ w _ _ a1 a2 a3 a4 _ _ hm ob ob' =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a1)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a2)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a3)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a4)
                    (mx (all_size _ (fun x p => mx (tsize _ _ _ _ p.1) (tsize _ _ _ _ p.2)) ob)
                    (mx (all_size _ (fun x p => mx (tsize _ _ _ _ p.1) (tsize _ _ _ _ p.2)) ob')
                        (all2_size _ (fun _ _ h =>
                           mx (convSpec0_size h.1)
                              (convSpec0_size (h.2).1)) hm))))))))
    (* 16 *) | conv_CoFix _ _ _ _ _ w _ _ a1 a2 a3 a4 _ _ hm =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a1)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a2)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a3)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a4)
                        (all2_size _ (fun _ _ h =>
                           mx (convSpec0_size h.1)
                              (convSpec0_size (h.2).1)) hm))))))
    (* 16b *) | conv_Prim _ _ _ _ w _ _ _ h h' hp =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                    (mx (primitive_typing_hyps_size typing tsize _ _ _ h)
                    (mx (primitive_typing_hyps_size typing tsize _ _ _ h')
                        (conv_prims_size (fun _ _ _ _ c => convSpec0_size c) hp))))
    (* 17 *) | conv_beta _ _ _ _ _ _ _ _ _ _ _ _ lt hB h1 h2 h3 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ h1)
                     (mx (tsize _ _ _ _ hB) (mx (tsize _ _ _ _ h2) (tsize _ _ _ _ h3)))))
    (* 18 *) | conv_zeta _ _ _ _ _ _ _ lt h hB =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ h) (tsize _ _ _ _ hB)))
    (* 19 *) | conv_rel _ _ _ w _ _ => S (All_local_env_size (tsize Σ) _ w)
    (* 20 *) | conv_iota_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    Ht Hrel _ Hcargs _ Hret Hside Hbrty Hres _ _ =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (is_relevant_size tsize Hrel)
                    (mx (ctx_inst_size _ tsize Hcargs)
                    (mx (tsize _ _ _ _ Hret)
                    (mx (csc_size tsize Hside)
                    (mx (cbt_size tsize Hbrty) (tsize _ _ _ _ Hres)))))))
    (* 21 *) | conv_iota_irrel _ _ _ _ _ _ _ _ _ _ _
                    _ _ _ _ Ht Hirr Hret Hside Hbrty Hres _ _ Hconv =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (is_irrelevant_size tsize Hirr)
                    (mx (tsize _ _ _ _ Hret)
                    (mx (csc_size tsize Hside)
                    (mx (cbt_size tsize Hbrty)
                    (mx (tsize _ _ _ _ Hres) (convSpec0_size Hconv)))))))
    (* 22 *) | conv_fix _ _ _ _ _ _ _ _ Ht _ _ _ Harg Hrel =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (tsize _ _ _ _ Harg) (is_relevant_size tsize Hrel)))
    (* 23 *) | conv_cofix_proj _ _ _ _ _ _ _ _ _ _ Ht Hr _ =>
                 S (mx (tsize _ _ _ _ Ht) (tsize _ _ _ _ Hr))
    (* 24 *) | conv_delta _ _ _ _ _ Ht _ => S (tsize _ _ _ _ Ht)
    (* 25 *) | conv_proj _ _ _ _ _ _ _ _ _ _ _ _ Ht Harg _ _ Hcargs _ =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (tsize _ _ _ _ Harg) (ctx_inst_size _ tsize Hcargs)))
    (* 26 *) | conv_quot_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq Hrel Ht Hu =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (tsize _ _ _ _ Hu)
                    (mx (tsize _ _ _ _ Hq) (is_relevant_size tsize Hrel))))
    (* 27 *) | conv_quot_ind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq Hrel Ht Hu =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (tsize _ _ _ _ Hu)
                    (mx (tsize _ _ _ _ Hq) (is_relevant_size tsize Hrel))))
    (* 28 *) | conv_PI _ _ _ h1 h2 hirr =>
                 S (mx (tsize _ _ _ _ h1)
                    (mx (tsize _ _ _ _ h2) (is_irrelevant_size tsize hirr)))
    (* 29 *) | conv_η_fun _ _ _ _ _ _ _ lt hB h1 h2 c =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ hB)
                    (mx (tsize _ _ _ _ h1)
                    (mx (tsize _ _ _ _ h2) (convSpec0_size c)))))
    (* 30 *) | conv_η_record _ _ _ _ _ _ _ _ _ _ Ht Hu Hrec =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (tsize _ _ _ _ Hu) (convSpec0_size Hrec)))
    (* 31 *) | conv_Raise _ _ _ _ _ c h _ _ =>
                 S (mx (convSpec0_size c) (tsize _ _ _ _ h))
    (* 32 *) | conv_Lower _ _ _ _ _ c h _ _ =>
                 S (mx (convSpec0_size c) (tsize _ _ _ _ h))
    (* 33 *) | conv_Up _ _ _ _ _ _ _ _ _ _ _ _ _ _ c =>
                 S (convSpec0_size c)
    (* 34 *) | conv_up_refl _ _ _ h _ _ => S (tsize _ _ _ _ h)
    (* 35 *) | conv_up_up _ _ _ _ h _ _ _ _ => S (tsize _ _ _ _ h)
    (* 36 *) | conv_up_Prod _ _ _ _ _ _ lt hB _ _ =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt) (tsize _ _ _ _ hB))
    (* 37 *) | conv_up_dom _ _ _ _ _ _ lt hB hB' _ _ _ =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ hB) (tsize _ _ _ _ hB')))
    (* 38 *) | conv_case_up _ _ _ _ _ _ _ _ ht hu =>
                 S (mx (tsize _ _ _ _ ht) (tsize _ _ _ _ hu))
    (* 39 *) | conv_fix_up _ _ _ _ ht hu hm =>
                 S (mx (tsize _ _ _ _ ht) (mx (tsize _ _ _ _ hu)
                    (all2_size _ (fun _ _ h => convSpec0_size h.1) hm)))
    (* 40 *) | conv_cofix_up _ _ _ _ ht hu hm =>
                 S (mx (tsize _ _ _ _ ht) (mx (tsize _ _ _ _ hu)
                    (all2_size _ (fun _ _ h => convSpec0_size h.1) hm)))
    (* 41 *) | conv_UpA _ _ _ _ _ _ _ ht hu cT _ cf =>
                 S (mx (tsize _ _ _ _ ht) (mx (tsize _ _ _ _ hu)
                    (mx (convSpec0_size cT) (convSpec0_size cf))))
    (* 42 *) | conv_upA_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt hB ha _ hh hr =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ hB) (mx (tsize _ _ _ _ ha)
                     (mx (tsize _ _ _ _ hh) (tsize _ _ _ _ hr)))))
    (* 43 *) | conv_up_Ind _ _ _ _ _ _ _ _ _ w _ _ _ _ _ _ ha ha' _ _ _ _ =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                    (mx (ctx_inst_size _ tsize ha) (ctx_inst_size _ tsize ha')))
    (* 44 *) | conv_Construct_irr _ _ _ _ _ _ _ _ _ _ _ _ _ w _ _ _ _ _ _ _ ht ht' ha =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                    (mx (tsize _ _ _ _ ht) (mx (tsize _ _ _ _ ht')
                       (conv_ctx_inst_size
                          (fun _ _ _ _ c => convSpec0_size c) ha))))
    | conv_nat_view _ _ _ hn hv =>
        S (mx (tsize _ _ _ _ hn) (tsize _ _ _ _ hv))
    | conv_str_view _ _ _ _ hs he =>
        S (mx (tsize _ _ _ _ hs) (tsize _ _ _ _ he))
    end.

End ConversionSize.

Abbreviation mx := Nat.max.

(** Measure typing derivations through nested conversion premises. *)
Fixpoint typing_size' {cf : checker_flags} {gc : GuardChecker}
  (Σ : global_env_ext) (Γ : context) (t T : term) (d : Σ ;;; Γ |- t : T)
  {struct d} : size :=
  match d with
  | type_Nat Σ Γ _ _ _ _ w _ => S (S (All_local_env_c_size (@typing_size' cf gc Σ) _ w))
  | type_Str _ _ _ _ _ h _ _ => S (typing_size' _ _ _ _ h)
  | type_Rel Σ Γ _ _ w _ => S (All_local_env_c_size (@typing_size' cf gc Σ) _ w)
  | type_Sort Σ Γ _ w _ => S (All_local_env_c_size (@typing_size' cf gc Σ) _ w)
  | type_Prod Σ Γ _ _ _ _ _ lt h =>
      S (mx (typing_size' _ _ _ _ h) (lift_typing_size (@typing_size' cf gc Σ Γ) _ lt))
  (* An annotated lambda sorts its codomain, so there is one more premise. *)
  | type_Lambda Σ Γ _ _ _ _ _ _ lt hB h =>
      S (mx (typing_size' _ _ _ _ h)
         (mx (typing_size' _ _ _ _ hB)
             (lift_typing_size (@typing_size' cf gc Σ Γ) _ lt)))
  (* An annotated let sorts the body's type, so there is one more premise. *)
  | type_LetIn Σ Γ _ _ _ _ _ _ _ lt hA h =>
      S (mx (typing_size' _ _ _ _ h)
         (mx (typing_size' _ _ _ _ hA)
             (lift_typing_size (@typing_size' cf gc Σ Γ) _ lt)))
  (* [type_App] sorts the domain and the codomain in place of the product, and
     the domain's premise is the binder's judgement. *)
  | type_App Σ Γ _ _ _ _ _ _ _ lt hB h1 h2 =>
      S (mx (lift_typing_size (@typing_size' cf gc Σ Γ) _ lt)
         (mx (typing_size' _ _ _ _ hB)
         (mx (typing_size' _ _ _ _ h1) (typing_size' _ _ _ _ h2))))
  | type_Const Σ Γ _ _ _ w _ _ => S (S (All_local_env_c_size (@typing_size' cf gc Σ) _ w))
  (* The two saturated nodes require their arguments to fill the declaration's
     telescope, so the walk over them is a premise to be dominated. *)
  | type_Ind Σ Γ _ _ _ _ _ w _ _ ci =>
      S (S (mx (All_local_env_c_size (@typing_size' cf gc Σ) _ w)
               (ctx_inst_size _ (@typing_size' cf gc) ci)))
  | type_Construct Σ Γ _ _ _ _ _ _ _ w _ _ ci =>
      S (S (mx (All_local_env_c_size (@typing_size' cf gc Σ) _ w)
               (ctx_inst_size _ (@typing_size' cf gc) ci)))
  | type_Case _ _ _ _ _ _ _ _ _ _ _ hret hc side brty hres =>
      S (mx (csc_c_size (@typing_size' cf gc) side)
         (mx (cbt_c_size (@typing_size' cf gc) brty)
         (mx (typing_size' _ _ _ _ hret)
         (mx (typing_size' _ _ _ _ hc) (typing_size' _ _ _ _ hres)))))
  (* A projection node carries its parameters, so it walks them too. *)
  | type_Proj _ _ _ _ _ _ _ _ _ _ _ _ _ h _ ci hs _ =>
      S (mx (ctx_inst_size _ (@typing_size' cf gc) ci)
         (mx (typing_size' _ _ _ _ h) (typing_size' _ _ _ _ hs)))
  | type_Fix Σ Γ _ _ _ w _ _ a0 a1 _ obs =>
      S (mx (mx (All_local_env_c_size (@typing_size' cf gc Σ) _ w)
                (All_def_type_c_size (@typing_size' cf gc Σ) _ _ a0))
            (mx (All_def_body_c_size (@typing_size' cf gc Σ) _ _ _ a1)
                (all_size _ (fun x p => mx (typing_size' _ _ _ _ p.1) (typing_size' _ _ _ _ p.2)) obs)))
  | type_CoFix Σ Γ _ _ _ w _ _ a0 a1 _ =>
      S (mx (mx (All_local_env_c_size (@typing_size' cf gc Σ) _ w)
                (All_def_type_c_size (@typing_size' cf gc Σ) _ _ a0))
            (All_def_body_c_size (@typing_size' cf gc Σ) _ _ _ a1))
  | type_Prim Σ Γ _ _ _ w _ _ _ h =>
      S (mx (All_local_env_c_size (@typing_size' cf gc Σ) _ w)
            (primitive_typing_hyps_size typing (@typing_size' cf gc) _ _ _ h))
  (** the point of the whole exercise: the conversion derivation is measured *)
  | type_Conv _ _ _ _ _ _ h1 h2 c =>
      S (mx (typing_size' _ _ _ _ h1)
         (mx (typing_size' _ _ _ _ h2) (convSpec0_size (@typing_size' cf gc) c)))
  | type_Up _ _ _ _ _ h _ _ => S (typing_size' _ _ _ _ h)
  | type_Raise _ _ _ _ _ _ h1 h2 _ _
  | type_Lower _ _ _ _ _ _ h1 h2 _ _ =>
      S (mx (typing_size' _ _ _ _ h1) (typing_size' _ _ _ _ h2))
  | type_UpA _ _ _ _ _ _ _ _ _ _ _ _ h1 h3 _ _ _ _ h2 =>
      S (mx (typing_size' _ _ _ _ h1) (mx (typing_size' _ _ _ _ h3) (typing_size' _ _ _ _ h2)))
  end.

Arguments typing_size' {cf gc Σ Γ t T} d.

(** Abbreviation: the size on [convSpec0] derivations built over the real
    [typing] and [typing_size']. *)
Abbreviation conv_size c := (convSpec0_size (@typing_size' _ _) c).

Lemma typing_size'_pos {cf : checker_flags} {gc : GuardChecker} {Σ Γ t T} (d : Σ ⨾ Γ ⊢ t : T) : 0 < typing_size' d.
Proof. destruct d; cbn; lia. Qed.

Lemma convSpec0_size_pos {cf : checker_flags} {gc : GuardChecker} {Σ Γ  t u A} (c : Σ ⨾ Γ ⊢ t ≡ u : A) :
  0 < conv_size c.
Proof. destruct c; cbn; lia. Qed.

(** [PCUICTyping]'s [typing_wf_local_size] at [typing_size'].  Needed to hand
    the well-formedness of the fixpoint context over in the four fixpoint
    cases of [typing_convSpec0_ind], exactly as [typing_ind_env] does. *)
Lemma typing_wf_local_size' {cf : checker_flags} {gc : GuardChecker} {Σ Γ t T} (d : Σ ⨾ Γ ⊢ t : T) :
  All_local_env_size (@typing_size' cf gc Σ) _ (typing_wf_local d) < typing_size' d.
Proof.
  revert Σ Γ t T d. fix f 5.
  induction d; try destruct c0, c1; simpl;
  change (fun Γ t T (Hty : Σ ;;; Γ |- t : T) => typing_size' Hty)
    with (@typing_size' cf gc Σ); rw ?All_local_env_size_of_c; try lia.
  all: try match goal with
    | l : lift_typing0 _ _ |- _ =>
        pose proof (f _ _ _ _ l.2.π2.1); unfold lift_sorting_size_gen; cbn in *; lia
    end.
  all: try solve [match goal with d : _ ;;; _ |- _ : tProd _ _ _ _ _ |- _ =>
    pose proof (f _ _ _ _ d); cbn in *; lia end].
  pose proof (f _ _ _ _ d4) as IHd4; cbn in *.
  assert (last_le_max5 : forall a0 b0 c0 d0 e0,
    e0 <= Nat.max a0 (Nat.max b0 (Nat.max c0 (Nat.max d0 e0)))).
  { intros a0 b0 c0 d0 e0.
    etransitivity; [exact (Nat.le_max_r d0 e0)|].
    etransitivity; [exact (Nat.le_max_r c0 (Nat.max d0 e0))|].
    etransitivity; [exact (Nat.le_max_r b0 (Nat.max c0 (Nat.max d0 e0)))|].
    exact (Nat.le_max_r a0 (Nat.max b0 (Nat.max c0 (Nat.max d0 e0)))). }
  apply Nat.lt_succ_r.
  etransitivity; [exact (Nat.lt_le_incl _ _ IHd4)|].
  apply last_le_max5.
Qed.

(** ** The core simultaneous well-founded recursion principle.

    Everything else (the constructor-shaped principle below) is derived from
    this by [destruct] plus the "premise is smaller" arithmetic. *)
Lemma typing_convSpec0_size_ind {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (Ptyping : context -> term -> term -> Type)
  (Pconversion  : context -> term -> term -> term -> Type) :

  (forall Γ t T (d : Σ ⨾ Γ ⊢ t : T),
      (forall Γ' t' T' (d' : Σ ⨾ Γ' ⊢ t' : T'),
          typing_size' d' < typing_size' d -> Ptyping Γ' t' T') ->
      (forall Γ'  t' u' A' (c' : Σ ⨾ Γ' ⊢ t' ≡ u' : A'),
          conv_size c' < typing_size' d -> Pconversion Γ'  t' u' A') ->
      Ptyping Γ t T) ->

  (forall Γ  t u A (c : Σ ⨾ Γ ⊢ t ≡ u : A),
      (forall Γ' t' T' (d' : Σ ⨾ Γ' ⊢ t' : T'),
          typing_size' d' < conv_size c -> Ptyping Γ' t' T') ->
      (forall Γ'  t' u' A' (c' : Σ ⨾ Γ' ⊢ t' ≡ u' : A'),
          conv_size c' < conv_size c -> Pconversion Γ'  t' u' A') ->
      Pconversion Γ  t u A) ->

  (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T)
  × (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pconversion Γ  t u A).
Proof.
  intros IHty IHcm.
  assert (main : forall n,
    (forall Γ t T (d : Σ ;;; Γ |- t : T), typing_size' d <= n -> Ptyping Γ t T)
    × (forall Γ  t u A (c : convSpec0 typing Σ Γ  t u A), conv_size c <= n -> Pconversion Γ  t u A)).
  { intro n. induction n using Wf_nat.lt_wf_rect. rename X into Hrec.
    split.
    - intros Γ t T d Hd. apply (IHty Γ t T d).
      + intros Γ' t' T' d' Hlt.
        unshelve eapply (fst (Hrec (typing_size' d') _) _ _ _ d'); [lia|reflexivity].
      + intros Γ'  t' u' A' c' Hlt.
        unshelve eapply (snd (Hrec (conv_size c') _) _ _ _ _ c'); [lia|reflexivity].
    - intros Γ  t u A c Hc. apply (IHcm Γ  t u A c).
      + intros Γ' t' T' d' Hlt.
        unshelve eapply (fst (Hrec (typing_size' d') _) _ _ _ d'); [lia|reflexivity].
      + intros Γ'  t' u' A' c' Hlt.
        unshelve eapply (snd (Hrec (conv_size c') _) _ _ _ _ c'); [lia|reflexivity]. }
  split.
  - intros Γ t T d. exact (fst (main (typing_size' d)) _ _ _ d (le_n _)).
  - intros Γ  t u A c. exact (snd (main (conv_size c)) _ _ _ _ c (le_n _)).
Qed.


(* ========================================================================= *)
(** ** Size-bounded "conjoining" helpers.

    Each one turns a nested premise of a derivation into the same premise at
    the *conjoined* relation, given that every sub-derivation of size at most
    [n] already satisfies the motive.                                        *)
(* ========================================================================= *)

Ltac szle H := eapply Nat.le_lt_trans; [|exact H]; cbn; lia.

Section ConjHelpers.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pconversion : context -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation CP  :=
    (fun Δ t u A => ((@convSpec0 cf gc typing Σ Δ  t u A) × (Pconversion Δ  t u A))%type).

  Context (n : nat).
  Context (Xt : forall Γ t T (d : Σ ;;; Γ |- t : T), typing_size' d < n -> Ptyping Γ t T).
  Context (Xc : forall Γ  t u A (c : convSpec0 typing Σ Γ  t u A),
              conv_size c < n -> Pconversion Γ  t u A).

  Lemma lt_conj {Γ j} (l : lift_typing1 (typing Σ) Γ j) :
    lift_typing_size (@typing_size' cf gc Σ Γ) j l < n -> lift_typing1 TP Γ j.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    intro Hle.
    eapply (lift_sorting_size_gen_impl (@typing_size' cf gc Σ Γ)
              (typing_sort_size (@typing_size' cf gc Σ Γ)) l).
    - intros t T Hty Hs. split; [exact Hty|].
      eapply Xt. eapply Nat.le_lt_trans; [exact Hs|exact Hle].
    - intros t s Hty Hs. split; [exact Hty|].
      eapply Xt. eapply Nat.le_lt_trans; [exact Hs|exact Hle].
  Defined.

  Lemma wfl_conj {Γ} (w : wf_local Σ Γ) :
    All_local_env_size (@typing_size' cf gc Σ) _ w < n -> All_local_env (lift_typing1 TP) Γ.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction w; intro Hle.
    - constructor.
    - constructor; [apply IHw; szle Hle|].
      unshelve eapply lt_conj; [exact t0|]. szle Hle.
    - constructor; [apply IHw; szle Hle|].
      unshelve eapply lt_conj; [exact t0|]. szle Hle.
  Defined.

  Lemma all_on_def_type_conj {Γ mfix}
    (a : All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix) :
    all_size _ (fun x p => on_def_type_size (@typing_size' cf gc Σ) _ _ p) a < n ->
    All (on_def_type (lift_typing1 TP) Γ) mfix.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction a; intro Hle; constructor.
    - unshelve eapply lt_conj; [exact p|]. szle Hle.
    - apply IHa. szle Hle.
  Defined.

  Lemma all_on_def_body_conj {types Γ mfix}
    (a : All (on_def_body (lift_typing1 (typing Σ)) types Γ) mfix) :
    all_size _ (fun x p => on_def_body_size (@typing_size' cf gc Σ) _ _ _ p) a < n ->
    All (on_def_body (lift_typing1 TP) types Γ) mfix.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction a; intro Hle; constructor.
    - unshelve eapply lt_conj; [exact p|]. szle Hle.
    - apply IHa. szle Hle.
  Defined.

  Lemma all_obligations_conj {Γ l}
    (a : All (fun ob => (Σ ⨾ Γ ⊢ ob_lambda ob : ob_pi ob) × (Σ ⨾ Γ ⊢ ob_pi ob : tSort (ob_pi_sort ob))) l) :
    all_size _ (fun x p => mx (@typing_size' cf gc Σ _ _ _ p.1) (@typing_size' cf gc Σ _ _ _ p.2)) a < n ->
    All (fun ob => TP Γ (ob_lambda ob) (ob_pi ob) × TP Γ (ob_pi ob) (tSort (ob_pi_sort ob))) l.
  Proof using Σ Ptyping Pconversion n Xt Xc.
    induction a; intro Hle; constructor.
    - split; split; [exact p.1| |exact p.2|].
      + apply (Xt _ _ _ p.1). szle Hle.
      + apply (Xt _ _ _ p.2). szle Hle.
    - apply IHa. szle Hle.
  Defined.

  (** The local context of a typing rule is in the curried form. *)
  Lemma wfl_c_conj {Γ} (w : All_local_env_c (typing Σ) Γ) :
    All_local_env_c_size (@typing_size' cf gc Σ) _ w < n -> All_local_env (lift_typing1 TP) Γ.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    intro Hle. apply (wfl_conj (All_local_env_of_c w)).
    now rw All_local_env_size_of_c.
  Defined.

  (** Use the fixpoint context induction premise at the conjoined relation. *)
  Lemma fix_wfl_conj {Γ types mfix}
    (w : wf_local Σ Γ)
    (a : All (on_def_body (lift_typing1 (typing Σ)) types Γ) mfix) :
    (mfix = [] -> types = []) ->
    All_local_env_size (@typing_size' cf gc Σ) _ w < n ->
    all_size _ (fun x p => on_def_body_size (@typing_size' cf gc Σ) _ _ _ p) a < n ->
    All_local_env (lift_typing1 TP) (Γ ,,, types).
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    intros hnil Hw Ha. destruct a as [|x l p a'].
    - specialize (hnil eq_refl). subst types. exact (wfl_conj w Hw).
    - unshelve eapply wfl_conj; [exact (typing_wf_local p.1)|].
      eapply Nat.le_lt_trans; [|exact Ha].
      pose proof (typing_wf_local_size' p.1) as H. cbn.
      etransitivity; [exact (Nat.lt_le_incl _ _ H)|]. clear H.
      etransitivity; apply Nat.le_add_r.
  Defined.

  (** The local context and the fixpoint premises of [type_Fix] and
      [type_CoFix] are in the curried form. *)
  Lemma fix_wfl_c_conj {Γ types mfix}
    (w : All_local_env_c (typing Σ) Γ)
    (a : All_def_body_c (typing Σ) types Γ mfix) :
    (mfix = [] -> types = []) ->
    All_local_env_c_size (@typing_size' cf gc Σ) _ w < n ->
    All_def_body_c_size (@typing_size' cf gc Σ) _ _ _ a < n ->
    All_local_env (lift_typing1 TP) (Γ ,,, types).
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    intros hnil Hw Ha. apply (fix_wfl_conj (All_local_env_of_c w) (All_def_body_of_c a) hnil).
    - now rw All_local_env_size_of_c.
    - now rw All_def_body_size_of_c.
  Defined.

  Lemma all_def_type_c_conj {Γ mfix} (a : All_def_type_c (typing Σ) Γ mfix) :
    All_def_type_c_size (@typing_size' cf gc Σ) _ _ a < n ->
    All (on_def_type (lift_typing1 TP) Γ) mfix.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    intro Hle. apply (all_on_def_type_conj (All_def_type_of_c a)).
    now rw All_def_type_size_of_c.
  Defined.

  Lemma all_def_body_c_conj {types Γ mfix} (a : All_def_body_c (typing Σ) types Γ mfix) :
    All_def_body_c_size (@typing_size' cf gc Σ) _ _ _ a < n ->
    All (on_def_body (lift_typing1 TP) types Γ) mfix.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    intro Hle. apply (all_on_def_body_conj (All_def_body_of_c a)).
    now rw All_def_body_size_of_c.
  Defined.

  Lemma ctx_inst_conj {Γ args Δ} (c : ctx_inst (typing Σ) Γ args Δ) :
    ctx_inst_size _ (@typing_size' cf gc) c < n -> ctx_inst (TPΣ Σ) Γ args Δ.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction c; intro Hle.
    - constructor.
    - apply ctx_inst_ass; [split; [exact t0|apply (Xt _ _ _ t0); szle Hle]|].
      apply IHc. szle Hle.
    - apply ctx_inst_def. apply IHc. szle Hle.
  Defined.

  Lemma is_relevant_conj {Γ A} (h : is_relevant typing Σ Γ A) :
    is_relevant_size (@typing_size' cf gc) h < n -> is_relevant TPΣ Σ Γ A.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct h as [s [Hs Hr]]. intro Hle.
    exists s. split; [split; [exact Hs|apply (Xt _ _ _ Hs); szle Hle]|exact Hr].
  Defined.

  Lemma is_irrelevant_conj {Γ A} (h : is_irrelevant typing Σ Γ A) :
    is_irrelevant_size (@typing_size' cf gc) h < n -> is_irrelevant TPΣ Σ Γ A.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct h as [s [Hs Hr]]. intro Hle.
    exists s. split; [split; [exact Hs|apply (Xt _ _ _ Hs); szle Hle]|exact Hr].
  Defined.

  Lemma csc_conj {Γ ci p ps mdecl idecl indices predctx}
    (s : case_side_conditions (fun Σ Γ => wf_local Σ Γ)
           typing Σ Γ ci p ps mdecl idecl indices predctx) :
    csc_size (@typing_size' cf gc) s < n ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl indices predctx.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct s; intro Hle.
    econstructor; tea.
    - apply wfl_conj with (w := wf_pctx). szle Hle.
    - apply ctx_inst_conj with (c := ind_inst). szle Hle.
  Defined.

  Lemma cbt_conj {Γ ci p ps mdecl idecl ptm brs}
    (b : case_branch_typing (fun Σ Γ => wf_local Σ Γ)
           typing Σ Γ ci p ps mdecl idecl ptm brs) :
    cbt_size (@typing_size' cf gc) b < n ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl ptm brs.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct b as [wf_brs brs_ty]; intro Hle. cbn in Hle.
    econstructor; [exact wf_brs|]. clear wf_brs. revert Hle.
    induction brs_ty; intro Hle; constructor.
    - match goal with H : (_ × _)%type |- _ => destruct H as [Hctx [Hwf [Hbod Hty]]] end.
      split; [exact Hctx|].
      split; [apply wfl_conj with (w := Hwf); szle Hle|].
      split.
      + split; [exact Hbod|apply (Xt _ _ _ Hbod); szle Hle].
      + split; [exact Hty|apply (Xt _ _ _ Hty); szle Hle].
    - apply IHbrs_ty. szle Hle.
  Defined.

  (** The two bundles of [type_Case] have their local contexts in the curried
      form. *)
  Lemma csc_c_conj {Γ ci p ps mdecl idecl indices predctx}
    (s : case_side_conditions (fun Σ Γ => All_local_env_c (typing Σ) Γ)
           typing Σ Γ ci p ps mdecl idecl indices predctx) :
    csc_c_size (@typing_size' cf gc) s < n ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl indices predctx.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct s; intro Hle.
    econstructor; tea.
    - apply wfl_c_conj with (w := wf_pctx). szle Hle.
    - apply ctx_inst_conj with (c := ind_inst). szle Hle.
  Defined.

  Lemma cbt_c_conj {Γ ci p ps mdecl idecl ptm brs}
    (b : case_branch_typing (fun Σ Γ => All_local_env_c (typing Σ) Γ)
           typing Σ Γ ci p ps mdecl idecl ptm brs) :
    cbt_c_size (@typing_size' cf gc) b < n ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl ptm brs.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct b as [wf_brs brs_ty]; intro Hle. cbn in Hle.
    econstructor; [exact wf_brs|]. clear wf_brs. revert Hle.
    induction brs_ty; intro Hle; constructor.
    - match goal with H : (_ × _)%type |- _ => destruct H as [Hctx [Hwf [Hbod Hty]]] end.
      split; [exact Hctx|].
      split; [apply wfl_c_conj with (w := Hwf); szle Hle|].
      split.
      + split; [exact Hbod|apply (Xt _ _ _ Hbod); szle Hle].
      + split; [exact Hty|apply (Xt _ _ _ Hty); szle Hle].
    - apply IHbrs_ty. szle Hle.
  Defined.

  Lemma prim_hyps_conj {Γ p} (h : primitive_typing_hyps typing Σ Γ p) :
    primitive_typing_hyps_size typing (@typing_size' cf gc) Σ Γ p h < n ->
    primitive_typing_hyps TPΣ Σ Γ p.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct h as [i|f|st|a wfl hty hdef hvalue]; intro Hle.
    1-3: constructor.
    constructor; tea.
    - split; [exact hty|apply (Xt _ _ _ hty); szle Hle].
    - split; [exact hdef|apply (Xt _ _ _ hdef); szle Hle].
    - assert (Hv : all_size _ (fun x q => @typing_size' cf gc Σ Γ x a.(array_type) q) hvalue < n)
        by szle Hle.
      clear Hle. revert Hv.
      induction hvalue as [|x l Hx Hl IH]; intro Hv; constructor.
      + split; [exact Hx|apply (Xt _ _ _ Hx); szle Hv].
      + apply IH. szle Hv.
  Defined.

  Lemma all3_conv_conj {Γ  l1 l2 l3}
    (a : All3 (fun t u A => Σ ⨾ Γ ⊢ t ≡ u : A) l1 l2 l3) :
    all3_size _ (fun _ _ _ c => conv_size c) a < n -> All3 (CP  Γ) l1 l2 l3.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction a as [|x y z l l' l'' r rs IH]; intro Hle; constructor.
    - split; [exact r|apply (Xc _ _ _ _ r); szle Hle].
    - apply IH. szle Hle.
  Defined.

  Lemma conv_ctx_inst_conj {Γ inst inst' Δ}
    (a : conv_ctx_inst (fun Δ0 t u A => Σ ⨾ Δ0 ⊢ t ≡ u : A)
           Γ inst inst' Δ) :
    conv_ctx_inst_size (fun _ _ _ _ c => conv_size c) a < n ->
    conv_ctx_inst (CP ) Γ inst inst' Δ.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction a as [|na s t i i' inst inst' Δ r c ih|na s b t inst inst' Δ c ih];
      intro Hle; econstructor.
    - split; [exact r|apply (Xc _ _ _ _ r); szle Hle].
    - apply ih. szle Hle.
    - apply ih. szle Hle.
  Defined.

  (** The walk over a SPINE.  No rule of [convSpec0] uses it any more, since
      the predicate's blocks and a projection's parameters are plain terms; it
      is kept beside [conv_ctx_inst_conj] for the consumers that compare a
      [mkApps] of real application nodes. *)
  Lemma conv_spine_inst_conj {Γ sp sp' Δ}
    (a : conv_spine_inst (fun Δ0 t u A => Σ ⨾ Δ0 ⊢ t ≡ u : A)
           Γ sp sp' Δ) :
    conv_spine_inst_size (fun _ _ _ _ c => conv_size c) a < n ->
    conv_spine_inst (CP ) Γ sp sp' Δ.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction a as [|na na' sd scod ty dom dom' cod cod' arg arg' sp sp' Δ
                     eqna rd rc ra c ih
                   |na sd b ty sp sp' Δ c ih];
      intro Hle; econstructor.
    - exact eqna.
    - split; [exact rd|apply (Xc _ _ _ _ rd); szle Hle].
    - split; [exact rc|apply (Xc _ _ _ _ rc); szle Hle].
    - split; [exact ra|apply (Xc _ _ _ _ ra); szle Hle].
    - apply ih. szle Hle.
    - apply ih. szle Hle.
  Defined.

  Lemma conv_predicate_conj {Γ p p' ptel ps}
    (h : conv_predicate (fun Δ t u A => Σ ⨾ Δ ⊢ t ≡ u : A)
           (eq_universe Σ ) Γ p p' ptel ps) :
    conv_ctx_inst_size (fun _ _ _ _ c => conv_size c) h.1
      + conv_size ((h.2).2).2 < n ->
    conv_predicate (CP ) (eq_universe Σ ) Γ p p' ptel ps.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    intro Hle. destruct h as [Hpars [Huniv [Hctx Hret]]].
    refine (_ , (Huniv , (Hctx , _))).
    - apply conv_ctx_inst_conj with (a := Hpars). szle Hle.
    - split; [exact Hret|apply (Xc _ _ _ _ Hret); szle Hle].
  Defined.

  Lemma conv_branches_conj {Γ p brs brs' typs}
    (h : conv_branches (fun Δ t u A => Σ ⨾ Δ ⊢ t ≡ u : A) Γ p brs brs' typs) :
    all3_size _ (fun _ _ _ b => conv_size b.2) h < n ->
    conv_branches (CP ) Γ p brs brs' typs.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    unfold conv_branches, conv_branch in *.
    induction h as [|x y z l l' l'' r rs IH]; intro Hle; constructor.
    - destruct r as [Hctx Hbod]. split; [exact Hctx|].
      split; [exact Hbod|apply (Xc _ _ _ _ Hbod); szle Hle].
    - apply IH. szle Hle.
  Defined.

  (** [conv_mfixpoint]'s element predicate mentions [fix_context mfix], i.e.
      the very list the [All2] ranges over, so the induction has to be done on
      a version where that context is a separate parameter [Δ]. *)
  Lemma all2_mfix_conj {Γ Δ} {cmp_sort} {mfix mfix' : mfixpoint}
    (h : All2 (fun d d' =>
           (Σ ⨾ Γ ⊢ d.(dtype) ≡ d'.(dtype) : tSort d.(dsort)) ×
           (Σ ⨾ Γ ,,, Δ ⊢ d.(dbody) ≡ d'.(dbody) :
              (lift0 #|Δ| d.(dtype))) ×
           Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
           × Box (cmp_sort d.(dsort) d'.(dsort))) mfix mfix') :
    all2_size _ (fun _ _ hd => Nat.max (conv_size hd.1) (conv_size (hd.2).1)) h < n ->
    All2 (fun d d' =>
           (CP  Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
           (CP  (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
           Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
           × Box (cmp_sort d.(dsort) d'.(dsort))) mfix mfix'.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    induction h as [|x y l l' r rs IH]; intro Hle; constructor.
    - destruct r as [Hty [Hbod [Hrarg [Hname Hsort]]]].
      refine ((Hty , _) , ((Hbod , _) , (Hrarg , (Hname , Hsort)))).
      + apply (Xc _ _ _ _ Hty); szle Hle.
      + apply (Xc _ _ _ _ Hbod); szle Hle.
    - apply IH. szle Hle.
  Defined.

  Lemma conv_mfixpoint_conj {Γ cmp_sort} {mfix mfix' : mfixpoint}
    (h : conv_mfixpoint (fun Δ t u A => Σ ⨾ Δ ⊢ t ≡ u : A)
           cmp_sort Γ mfix mfix') :
    all2_size _ (fun _ _ hd => Nat.max (conv_size hd.1) (conv_size (hd.2).1)) h < n ->
    conv_mfixpoint (CP ) cmp_sort Γ mfix mfix'.
  Proof.
    exact (@all2_mfix_conj Γ (fix_context mfix) cmp_sort mfix mfix' h).
  Defined.

  Lemma conv_mfixpoint_up_conj {Γ le_sort} {mfix mfix' : mfixpoint}
    (h : conv_mfixpoint_up (fun Δ t u A => Σ ⨾ Δ ⊢ t ≡ u : A)
           le_sort Γ mfix mfix') :
    all2_size _ (fun _ _ hd => conv_size hd.1) h < n ->
    conv_mfixpoint_up (CP ) le_sort Γ mfix mfix'.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    unfold conv_mfixpoint_up in *.
    induction h as [|x y l l' r rs IH]; intro Hle; constructor.
    - destruct r as [Hty rest].
      refine ((Hty , _) , rest). apply (Xc _ _ _ _ Hty); szle Hle.
    - apply IH. szle Hle.
  Defined.

  Lemma conv_prims_conj {Γ Re p p'}
    (h : conv_prims (fun Δ t u A => Σ ⨾ Δ ⊢ t ≡ u : A) Re Γ p p') :
    conv_prims_size (fun _ _ _ _ c => conv_size c) h < n ->
    conv_prims (CP ) Re Γ p p'.
  Proof using Σ Ptyping Pconversion n Xt Xc gc.
    destruct h as [i|f|st|a a' hu hty hdef hvals]; intro Hle.
    1-3: constructor.
    constructor; [exact hu| | |].
    - split; [exact hty|apply (Xc _ _ _ _ hty); szle Hle].
    - split; [exact hdef|apply (Xc _ _ _ _ hdef); szle Hle].
    - assert (Hv : all2_size _ (fun _ _ c => conv_size c) hvals < n) by szle Hle.
      clear Hle. revert Hv.
      induction hvals as [|x y l l' r rs IH]; intro Hv; constructor.
      + split; [exact r|apply (Xc _ _ _ _ r); szle Hv].
      + apply IH. szle Hv.
  Defined.

End ConjHelpers.

(* Eliminate paired derivations and induction hypotheses under nested premise
   combinators. These helpers keep contexts and terms fixed; [ConjMapHelpers]
   also transports them. *)

Section ConjImplHelpers.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pconversion : context -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation CP  :=
    (fun Δ t u A => ((@convSpec0 cf gc typing Σ Δ  t u A) × (Pconversion Δ  t u A))%type).

  (** The typing half.  [Q] is the target relation; the second argument is the
      pointwise implication out of the conjoined one. *)

  Lemma lt_conj_impl {Γ j} {Q : context -> term -> term -> Type} :
    lift_typing1 TP Γ j ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Δ t T) ->
    lift_typing1 Q Γ j.
  Proof using Σ Ptyping gc.
    intros H h. apply lift_typing_impl with (1 := H).
    intros t T [Hty HP]. exact (h _ _ _ Hty HP).
  Qed.

  (** Reading one side of a conjoined judgement. The sort of a sort-pinned
      judgement is stored existentially, with an equation. *)

  Lemma lt_conj_fst {Γ j} : lift_typing1 TP Γ j -> lift_typing1 (typing Σ) Γ j.
  Proof using Σ Ptyping gc.
    intro X. eapply lift_typing_impl; [exact X|]. intros ?? H. exact H.1.
  Qed.

  Lemma wfl_conj_fst {Γ} : All_local_env (lift_typing1 TP) Γ -> wf_local Σ Γ.
  Proof using Σ Ptyping gc.
    intro X. eapply All_local_env_impl; [exact X|]. intros ???. now apply lt_conj_fst.
  Qed.

  Lemma lt_conj_sort_pred {Γ tm ty s r} :
    lift_typing1 TP Γ (Judge tm ty (Some s) r) -> Ptyping Γ ty (tSort s).
  Proof using Σ Ptyping gc.
    intro X. exact (unlift_TypUniv X).2.
  Qed.

  Lemma lt_conj_sort_typing {Γ tm ty s r} :
    lift_typing1 TP Γ (Judge tm ty (Some s) r) -> Σ ⨾ Γ ⊢ ty : tSort s.
  Proof using Σ Ptyping gc.
    intro X. exact (unlift_TypUniv X).1.
  Qed.

  Lemma lt_conj_term_pred {Γ tm ty ju r} :
    lift_typing1 TP Γ (Judge (Some tm) ty ju r) -> Ptyping Γ tm ty.
  Proof using Σ Ptyping gc. intros [h _]. exact h.2. Qed.

  Lemma lt_conj_term_typing {Γ tm ty ju r} :
    lift_typing1 TP Γ (Judge (Some tm) ty ju r) -> Σ ⨾ Γ ⊢ tm : ty.
  Proof using Σ Ptyping gc. intros [h _]. exact h.1. Qed.

  Lemma wfl_conj_impl {Γ} {Q : context -> term -> term -> Type} :
    All_local_env (lift_typing1 TP) Γ ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Δ t T) ->
    All_local_env (lift_typing1 Q) Γ.
  Proof using Σ Ptyping gc.
    intros H h. eapply All_local_env_impl; tea.
    intros Δ j Hj. exact (lt_conj_impl Hj h).
  Qed.

  Lemma all_on_def_type_conj_impl {Γ mfix} {Q : context -> term -> term -> Type} :
    All (on_def_type (lift_typing1 TP) Γ) mfix ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Δ t T) ->
    All (on_def_type (lift_typing1 Q) Γ) mfix.
  Proof using Σ Ptyping gc.
    intros H h. eapply All_impl; tea. intros d Hd. exact (lt_conj_impl Hd h).
  Qed.

  Lemma all_on_def_body_conj_impl {types Γ mfix} {Q : context -> term -> term -> Type} :
    All (on_def_body (lift_typing1 TP) types Γ) mfix ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Δ t T) ->
    All (on_def_body (lift_typing1 Q) types Γ) mfix.
  Proof using Σ Ptyping gc.
    intros H h. eapply All_impl; tea. intros d Hd. exact (lt_conj_impl Hd h).
  Qed.

  Lemma ctx_inst_conj_impl {Γ args Δ} {Q : context -> term -> term -> Type} :
    ctx_inst (TPΣ Σ) Γ args Δ ->
    (forall Δ' t T, Σ ⨾ Δ' ⊢ t : T -> Ptyping Δ' t T -> Q Δ' t T) ->
    ctx_inst Q Γ args Δ.
  Proof using Σ Ptyping gc.
    intros H h. eapply ctx_inst_impl; tea.
    intros t T [Hty HP]. exact (h _ _ _ Hty HP).
  Qed.

  Lemma is_relevant_conj_impl {Γ A} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_relevant TPΣ Σ Γ A ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    is_relevant Q Σ' Γ A.
  Proof using Σ Ptyping gc.
    intros [s [[Hty HP] Hr]] h. exists s. split; [exact (h _ _ _ Hty HP)|exact Hr].
  Qed.

  Lemma is_irrelevant_conj_impl {Γ A} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_irrelevant TPΣ Σ Γ A ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    is_irrelevant Q Σ' Γ A.
  Proof using Σ Ptyping gc.
    intros [s [[Hty HP] Hr]] h. exists s. split; [exact (h _ _ _ Hty HP)|exact Hr].
  Qed.

  Lemma csc_conj_impl {Γ ci p ps mdecl idecl indices predctx} {Σ' : global_env_ext}
    {Qwfl : global_env_ext -> context -> Type}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl indices predctx ->
    (forall u, consistent_instance_ext Σ (ind_universes mdecl) u ->
               consistent_instance_ext Σ' (ind_universes mdecl) u) ->
    (forall Δ, All_local_env (lift_typing1 TP) Δ -> Qwfl Σ' Δ) ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    case_side_conditions Qwfl Q Σ' Γ ci p ps mdecl idecl indices predctx.
  Proof using Σ Ptyping gc.
    intros [] hcons hwfl h. econstructor; tea.
    - now apply hcons.
    - now apply hwfl.
    - eapply ctx_inst_conj_impl; tea.
  Qed.

  Lemma cbt_conj_impl {Γ ci p ps mdecl idecl ptm brs} {Σ' : global_env_ext}
    {Qwfl : global_env_ext -> context -> Type}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl ptm brs ->
    (forall Δ, All_local_env (lift_typing1 TP) Δ -> Qwfl Σ' Δ) ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    case_branch_typing Qwfl Q Σ' Γ ci p ps mdecl idecl ptm brs.
  Proof using Σ Ptyping gc.
    intros [wf_brs brs_ty] hwfl h. econstructor; tea.
    eapply All2i_impl; tea. cbn.
    intros i cdecl br [Hctx [Hwf [[Hbod HPbod] [Hty HPty]]]].
    split; [exact Hctx|].
    split; [now apply hwfl|].
    split; [exact (h _ _ _ Hbod HPbod)|exact (h _ _ _ Hty HPty)].
  Qed.

  Lemma prim_hyps_conj_impl {Γ p} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    primitive_typing_hyps TPΣ Σ Γ p ->
    (forall u, wf_universe Σ u -> wf_universe Σ' u) ->
    (forall Δ t T, Σ ⨾ Δ ⊢ t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    primitive_typing_hyps Q Σ' Γ p.
  Proof using Σ Ptyping gc.
    intros [i|f|st|a wfl [hty HPty] [hdef HPdef] hvalue] huniv h.
    1-3: constructor.
    constructor.
    - now apply huniv.
    - exact (h _ _ _ hty HPty).
    - exact (h _ _ _ hdef HPdef).
    - eapply All_impl; tea. intros x [Hx HPx]. exact (h _ _ _ Hx HPx).
  Qed.

  (** The conversion half. *)

  Lemma all3_conv_conj_impl {Γ  l1 l2 l3}
    {Q : context -> term -> term -> term -> Type} :
    All3 (CP  Γ) l1 l2 l3 ->
    (forall Δ t u A, @convSpec0 cf gc typing Σ Δ  t u A -> Pconversion Δ  t u A -> Q Δ t u A) ->
    All3 (Q Γ) l1 l2 l3.
  Proof using Σ Pconversion gc.
    intros H h. induction H as [|x y z l l' l'' r rs IH]; constructor; [|exact IH].
    destruct r as [Hr HPr]. exact (h _ _ _ _ Hr HPr).
  Qed.

  Lemma conv_ctx_inst_conj_impl {Γ inst inst' Δ}
    {Q : context -> term -> term -> term -> Type} :
    conv_ctx_inst (CP ) Γ inst inst' Δ ->
    (forall Δ0 t u A, @convSpec0 cf gc typing Σ Δ0  t u A ->
       Pconversion Δ0  t u A -> Q Δ0 t u A) ->
    conv_ctx_inst Q Γ inst inst' Δ.
  Proof using Σ Pconversion gc.
    intros H h.
    induction H as [|na s t i i' inst inst' Δ r c ih|na s b t inst inst' Δ c ih];
      econstructor; try exact ih.
    destruct r as [Hr HPr]. exact (h _ _ _ _ Hr HPr).
  Qed.

  Lemma conv_spine_inst_conj_impl {Γ sp sp' Δ}
    {Q : context -> term -> term -> term -> Type} :
    conv_spine_inst (CP ) Γ sp sp' Δ ->
    (forall Δ0 t u A, @convSpec0 cf gc typing Σ Δ0  t u A ->
       Pconversion Δ0  t u A -> Q Δ0 t u A) ->
    conv_spine_inst Q Γ sp sp' Δ.
  Proof using Σ Pconversion gc.
    intros H h.
    induction H as [|na na' sd scod ty dom dom' cod cod' arg arg' sp sp' Δ
                     eqna rd rc ra c ih
                   |na sd b ty sp sp' Δ c ih];
      econstructor; try exact ih.
    - exact eqna.
    - destruct rd as [Hr HPr]. exact (h _ _ _ _ Hr HPr).
    - destruct rc as [Hr HPr]. exact (h _ _ _ _ Hr HPr).
    - destruct ra as [Hr HPr]. exact (h _ _ _ _ Hr HPr).
  Qed.

  Lemma conv_predicate_conj_impl {Γ p p' ptel ps}
    {cu' : Universe.t -> Universe.t -> Prop}
    {Q : context -> term -> term -> term -> Type} :
    conv_predicate (CP ) (eq_universe Σ ) Γ p p' ptel ps ->
    (forall x y, eq_universe Σ  x y -> cu' x y) ->
    (forall Δ t u A, @convSpec0 cf gc typing Σ Δ  t u A -> Pconversion Δ  t u A -> Q Δ t u A) ->
    conv_predicate Q cu' Γ p p' ptel ps.
  Proof using Σ Pconversion gc.
    intros [Hpars [[Huniv] [Hctx [Hret HPret]]]] hu h.
    refine (_ , (_ , (Hctx , h _ _ _ _ Hret HPret))).
    - exact (conv_ctx_inst_conj_impl Hpars h).
    - constructor. eapply cmp_universe_instance_impl'; [exact hu|exact Huniv].
  Qed.

  Lemma conv_branches_conj_impl {Γ p brs brs' typs}
    {Q : context -> term -> term -> term -> Type} :
    conv_branches (CP ) Γ p brs brs' typs ->
    (forall Δ t u A, @convSpec0 cf gc typing Σ Δ  t u A -> Pconversion Δ  t u A -> Q Δ t u A) ->
    conv_branches Q Γ p brs brs' typs.
  Proof using Σ Pconversion gc.
    unfold conv_branches, conv_branch. intros H h.
    induction H as [|x y z l l' l'' r rs IH]; constructor; [|exact IH].
    destruct r as [Hctx [Hbod HPbod]].
    split; [exact Hctx|exact (h _ _ _ _ Hbod HPbod)].
  Qed.

  (** [Δ] is [fix_context mfix] at every call site, but has to be abstracted
      for the induction to typecheck; see [conv_mfixpoint_conj_impl]. *)
  Lemma all2_mfix_conj_impl {Γ Δ cmp_sort} {mfix mfix' : mfixpoint}
    {Q : context -> term -> term -> term -> Type} :
    All2 (fun d d' =>
           (CP  Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
           (CP  (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
           Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
           × Box (cmp_sort d.(dsort) d'.(dsort))) mfix mfix' ->
    (forall Δ' t u A, @convSpec0 cf gc typing Σ Δ'  t u A -> Pconversion Δ'  t u A -> Q Δ' t u A) ->
    All2 (fun d d' =>
           (Q Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
           (Q (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
           Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
           × Box (cmp_sort d.(dsort) d'.(dsort))) mfix mfix'.
  Proof using Σ Pconversion gc.
    intros H h. induction H as [|x y l l' r rs IH]; constructor; [|exact IH].
    destruct r as [[Hty HPty] [[Hbod HPbod] [Hrarg [Hname Hsort]]]].
    exact (h _ _ _ _ Hty HPty ,
            (h _ _ _ _ Hbod HPbod , (Hrarg , (Hname , Hsort)))).
  Qed.

  Lemma conv_mfixpoint_conj_impl {Γ cmp_sort} {mfix mfix' : mfixpoint}
    {Q : context -> term -> term -> term -> Type} :
    conv_mfixpoint (CP ) cmp_sort Γ mfix mfix' ->
    (forall Δ t u A, @convSpec0 cf gc typing Σ Δ  t u A -> Pconversion Δ  t u A -> Q Δ t u A) ->
    conv_mfixpoint Q cmp_sort Γ mfix mfix'.
  Proof using Σ Pconversion gc.
    exact (@all2_mfix_conj_impl Γ (fix_context mfix) cmp_sort mfix mfix' Q).
  Qed.

  Lemma conv_mfixpoint_up_conj_impl {Γ le_sort} {mfix mfix' : mfixpoint}
    {Q : context -> term -> term -> term -> Type} :
    conv_mfixpoint_up (CP ) le_sort Γ mfix mfix' ->
    (forall Δ t u A, @convSpec0 cf gc typing Σ Δ  t u A -> Pconversion Δ  t u A -> Q Δ t u A) ->
    conv_mfixpoint_up Q le_sort Γ mfix mfix'.
  Proof using Σ Pconversion gc.
    intros H h. unfold conv_mfixpoint_up in *.
    induction H as [|x y l l' r rs IH]; constructor; [|exact IH].
    destruct r as [[Hty HPty] rest]. exact (h _ _ _ _ Hty HPty , rest).
  Qed.

End ConjImplHelpers.

Arguments lt_conj_fst {cf gc Σ Ptyping Γ j}.
Arguments wfl_conj_fst {cf gc Σ Ptyping Γ}.
Arguments lt_conj_sort_pred {cf gc Σ Ptyping Γ tm ty s r}.
Arguments lt_conj_sort_typing {cf gc Σ Ptyping Γ tm ty s r}.
Arguments lt_conj_term_pred {cf gc Σ Ptyping Γ tm ty ju r}.
Arguments lt_conj_term_typing {cf gc Σ Ptyping Γ tm ty ju r}.

(* Transport paired derivations and induction hypotheses to a target context
   and mapped terms. The source context is fixed, and the term map must
   preserve sorts. *)

Section ConjMapHelpers.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pconversion : context -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation CP  :=
    (fun Δ t u A => ((@convSpec0 cf gc typing Σ Δ  t u A) × (Pconversion Δ  t u A))%type).

  (** The typing half. *)

  Lemma lt_conj_map {Γ Δ j} {h : term -> term} {Q : context -> term -> term -> Type} :
    lift_typing1 TP Γ j ->
    (forall t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T -> Q Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    lift_typing1 Q Δ (judgment_map h j).
  Proof using Σ Ptyping gc.
    intros X impl hs.
    eapply lift_typing_map with (j := j); [|exact hs].
    eapply lift_typing_impl; [exact X|].
    intros t T [Hty HP]. exact (impl _ _ Hty HP).
  Qed.

  Lemma all_on_def_type_conj_map {Γ Δ mfix} {h g : term -> term}
    {Q : context -> term -> term -> Type} :
    All (on_def_type (lift_typing1 TP) Γ) mfix ->
    (forall t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T -> Q Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    All (on_def_type (lift_typing1 Q) Δ) (map (map_def h g) mfix).
  Proof using Σ Ptyping gc.
    intros X impl hs. apply All_map. eapply All_impl; [exact X|].
    intros d Hd. exact (lt_conj_map Hd impl hs).
  Qed.

  (** [ctx_inst]'s context is fixed at [Γ]; what moves is the telescope, and it
      moves with a shift that reappears at every [ctx_inst_ass] / [ctx_inst_def]
      step and is undone by the [subst_telescope] of the next one.  Hence the
      two telescope maps [H] (at the ambient map) and [H1] (one binder deeper)
      and the three equations relating them, which are exactly
      [rename_telescope_cons] and [rename_subst_telescope] for the renaming
      instance. *)
  Lemma ctx_inst_conj_map {Γ Δ args Ξ} {h : term -> term} {H H1 : context -> context}
    {Q : context -> term -> term -> Type} :
    ctx_inst (TPΣ Σ) Γ args Ξ ->
    (forall t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T -> Q Δ (h t) (h T)) ->
    H [] = [] ->
    (forall d Ξ', H (d :: Ξ') = map_decl h d :: H1 Ξ') ->
    (forall a Ξ', H (subst_telescope [a] 0 Ξ') = subst_telescope [h a] 0 (H1 Ξ')) ->
    ctx_inst Q Δ (map h args) (H Ξ).
  Proof using Σ Ptyping gc.
    intros X impl hnil hcons hsub.
    induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih].
    - rw hnil. constructor.
    - rw hcons. cbn. constructor.
      + exact (impl _ _ Hty.1 Hty.2).
      + rw -hsub. exact ih.
    - rw hcons. cbn. constructor.
      rw -hsub. exact ih.
  Qed.

  Lemma is_relevant_conj_map {Γ Δ A} {h : term -> term} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_relevant TPΣ Σ Γ A ->
    (forall t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T -> Q Σ' Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    is_relevant Q Σ' Δ (h A).
  Proof using Σ Ptyping gc.
    intros [s [[Hty HP] Hr]] impl hs. exists s. split; [|exact Hr].
    rw -(hs s). exact (impl _ _ Hty HP).
  Qed.

  Lemma is_irrelevant_conj_map {Γ Δ A} {h : term -> term} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_irrelevant TPΣ Σ Γ A ->
    (forall t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T -> Q Σ' Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    is_irrelevant Q Σ' Δ (h A).
  Proof using Σ Ptyping gc.
    intros [s [[Hty HP] Hr]] impl hs. exists s. split; [|exact Hr].
    rw -(hs s). exact (impl _ _ Hty HP).
  Qed.

  Lemma prim_hyps_conj_map {Γ Δ p} {h : term -> term} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    primitive_typing_hyps TPΣ Σ Γ p ->
    (forall t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T -> Q Σ' Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    (forall u, wf_universe Σ u -> wf_universe Σ' u) ->
    primitive_typing_hyps Q Σ' Δ (map_prim h p).
  Proof using Σ Ptyping gc.
    intros [i|fl|st|a wfl [hty HPty] [hdef HPdef] hvalue] impl hs huniv.
    1-3: constructor.
    cbn. constructor; cbn.
    - now apply huniv.
    - rw -(hs _). exact (impl _ _ hty HPty).
    - exact (impl _ _ hdef HPdef).
    - apply All_map. eapply All_impl; [exact hvalue|].
      intros x [Hx HPx]. exact (impl _ _ Hx HPx).
  Qed.

  (** The conversion half. *)

  Lemma all3_conv_conj_map {Γ Δ  l1 l2 l3} {h : term -> term}
    {Q : context -> term -> term -> term -> Type} :
    All3 (CP  Γ) l1 l2 l3 ->
    (forall t u A, @convSpec0 cf gc typing Σ Γ  t u A -> Pconversion Γ  t u A ->
                   Q Δ (h t) (h u) (h A)) ->
    All3 (Q Δ) (map h l1) (map h l2) (map h l3).
  Proof using Σ Pconversion gc.
    intros X impl. induction X as [|x y z l l' l'' r rs ih]; [constructor|].
    cbn. constructor; [|exact ih]. exact (impl _ _ _ r.1 r.2).
  Qed.

  (** The same for the two-sided telescope walk: the telescope is transported
      alongside the terms, by the same three equations [ctx_inst_conj_map]
      takes. *)
  Lemma conv_ctx_inst_conj_map {Γ Δ inst inst' Ξ} {h : term -> term}
    {H H1 : context -> context}
    {Q : context -> term -> term -> term -> Type} :
    conv_ctx_inst (CP ) Γ inst inst' Ξ ->
    (forall t u A, @convSpec0 cf gc typing Σ Γ  t u A -> Pconversion Γ  t u A ->
                   Q Δ (h t) (h u) (h A)) ->
    H [] = [] ->
    (forall d Ξ', H (d :: Ξ') = map_decl h d :: H1 Ξ') ->
    (forall a Ξ', H (subst_telescope [a] 0 Ξ') = subst_telescope [h a] 0 (H1 Ξ')) ->
    conv_ctx_inst Q Δ (map h inst) (map h inst') (H Ξ).
  Proof using Σ Pconversion gc.
    intros X impl hnil hcons hsub.
    induction X as [|na s t i i' inst inst' Ξ' r c ih|na s b t inst inst' Ξ' c ih].
    - rw hnil. constructor.
    - rw hcons. cbn. constructor.
      + exact (impl _ _ _ r.1 r.2).
      + rw -hsub. exact ih.
    - rw hcons. cbn. constructor.
      rw -hsub. exact ih.
  Qed.

End ConjMapHelpers.

(* Simultaneous induction supplies hypotheses across [type_Conv] and the
   typing premises of conversion. Nested premises pair derivations with their
   hypotheses; fixpoint cases also receive well-formedness of the extended
   context. *)
Ltac unfold_lets :=
  repeat match goal with x := _ |- _ => progress (unfold x in *) end.
Ltac sz := first [ solve [cbn; lia] | solve [cbn; unfold_lets; cbn; lia] ].

Section CombinedInd.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pconversion : context -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation wflP Δ := (All_local_env (lift_typing1 TP) Δ).
  Abbreviation conv_relationT Δ  t u A := (@convSpec0 cf gc typing Σ Δ  t u A).
  Abbreviation convP  :=
    (fun Δ t u A => ((@convSpec0 cf gc typing Σ Δ  t u A) × (Pconversion Δ  t u A))%type).

  (** Discharging one premise of a constructor hypothesis: either it is a side
      condition already in the context, or it is a (possibly nested) recursive
      premise, which one of the [*_conj] helpers turns into the conjoined form,
      the size obligation being closed by [cbn; lia] on the explicit measures. *)
  Ltac conj_step IHt IHc :=
    first
    [ match goal with H : _ ;;; _ |- _ : _ |- _ =>
        apply (IHt _ _ _ H); sz end
    | match goal with H : convSpec0 _ _ _  _ _ _ |- _ =>
        apply (IHc _ _ _ _ H); sz end
    | match goal with H : All_local_env _ _ |- _ =>
        apply (wfl_conj _ _ _ _ IHt IHc H); sz end
    (* the local context of a typing rule, in the curried form *)
    | match goal with H : All_local_env_c _ _ |- _ =>
        apply (wfl_c_conj _ _ _ _ IHt IHc H); sz end
    | match goal with
      | Hw : All_local_env_c _ _, Hb : All_def_body_c _ _ _ _ |- _ =>
          apply (fix_wfl_c_conj _ _ _ _ IHt IHc Hw Hb);
            [ intros ->; reflexivity | sz | sz ]
      end
    (* the well-formedness of [Gamma ,,, fix_context mfix] handed over in the
       four fixpoint cases; [match goal] backtracks over the two [All
       (on_def_body ...)] hypotheses of [conv_Fix] / [conv_CoFix], so
       [mfix] and [mfix'] are told apart by unification, not by order. *)
    | match goal with
      | Hw : All_local_env _ _, Hb : All (on_def_body _ _ _) _ |- _ =>
          apply (fix_wfl_conj _ _ _ _ IHt IHc Hw Hb);
            [ intros ->; reflexivity | sz | sz ]
      end
    | match goal with H : All _ (guard_obligations _ _) |- _ =>
        apply (all_obligations_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : lift_typing0 _ _ |- _ =>
        apply (lt_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : All (on_def_type _ _) _ |- _ =>
        apply (all_on_def_type_conj _ _ _ _ IHt IHc H); sz end
    (* the fixpoint premises of a typing rule, in the curried form *)
    | match goal with H : All_def_type_c _ _ _ |- _ =>
        apply (all_def_type_c_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : All_def_body_c _ _ _ _ |- _ =>
        apply (all_def_body_c_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : All (on_def_body _ _ _) _ |- _ =>
        apply (all_on_def_body_conj _ _ _ _ IHt IHc H); sz end
    (* the walk over a saturated node's arguments, in [type_Ind] and
       [type_Construct]; it has to come before [case_side_conditions], whose own
       walk is reached through [csc_conj] instead. *)
    | match goal with H : ctx_inst _ _ _ _ |- _ =>
        apply (ctx_inst_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        apply (csc_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : case_branch_typing _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        apply (cbt_conj _ _ _ _ IHt IHc H); sz end
    (* the two bundles of [type_Case], in the curried form *)
    | match goal with H : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        apply (csc_c_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : case_branch_typing _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        apply (cbt_c_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : primitive_typing_hyps _ _ _ _ |- _ =>
        apply (prim_hyps_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : is_relevant _ _ _ _ |- _ =>
        apply (is_relevant_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : is_irrelevant _ _ _ _ |- _ =>
        apply (is_irrelevant_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : conv_predicate _ _ _ _ _ _ _ |- _ =>
        apply (conv_predicate_conj _ _ _ _ IHt IHc H); sz end
    (* the two-sided walk over a saturated node's arguments, in [conv_Ind],
       [conv_Construct] and [conv_Proj] *)
    | match goal with H : conv_ctx_inst _ _ _ _ _ |- _ =>
        apply (conv_ctx_inst_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : conv_spine_inst _ _ _ _ _ |- _ =>
        apply (conv_spine_inst_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : conv_branches _ _ _ _ _ _ |- _ =>
        apply (conv_branches_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : conv_mfixpoint _ _ _ _ _ |- _ =>
        apply (conv_mfixpoint_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : conv_mfixpoint_up _ _ _ _ _ |- _ =>
        apply (conv_mfixpoint_up_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : conv_prims _ _ _ _ _ |- _ =>
        apply (conv_prims_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : All3 _ _ _ _ |- _ =>
        apply (all3_conv_conj _ _ _ _ IHt IHc H); sz end ].

  Ltac fin IHt IHc := first [ eassumption | reflexivity | conj_step IHt IHc ].

  Lemma typing_convSpec0_ind :

  (* ---------------------------------------------------------------- *)
  (* ---  the [typing] constructors  ------------------------------ *)
  (* ---------------------------------------------------------------- *)

    (* T1. type_Rel *)
    (forall Γ n decl,
        wflP Γ ->
        nth_error Γ n = Some decl ->
        Ptyping Γ (tRel n) (lift0 (S n) decl.(decl_type))) ->

    (* T2. type_Sort *)
    (forall Γ s,
        wflP Γ -> wf_sort Σ s ->
        Ptyping Γ (tSort s) (tSort (Sort.super s))) ->

    (* T3. type_Prod *)
    (forall Γ na A B s1 s2,
        lift_typing1 TP Γ (j_vass_s na A s1) ->
        Σ ⨾ Γ ,, vass na s1 A ⊢ B : tSort s2 ->
        Ptyping (Γ ,, vass na s1 A) B (tSort s2) ->
        Ptyping Γ (tProd na s1 s2 A B) (tSort (Sort.sort_of_product s1 s2))) ->

    (* T4. type_Lambda *)
    (forall Γ na A t B s1 s2,
        lift_typing1 TP Γ (j_vass_s na A s1) ->
        Σ ⨾ Γ ,, vass na s1 A ⊢ B : tSort s2 ->
        Ptyping (Γ ,, vass na s1 A) B (tSort s2) ->
        Σ ⨾ Γ ,, vass na s1 A ⊢ t : B ->
        Ptyping (Γ ,, vass na s1 A) t B ->
        Ptyping Γ (tLambda na s1 s2 A B t) (tProd na s1 s2 A B)) ->

    (* T5. type_LetIn: it sorts the body's type, as T4 sorts the codomain *)
    (forall Γ na b B t A s sA,
        lift_typing1 TP Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
        Σ ⨾ Γ ,, vdef na s b B ⊢ A : tSort sA ->
        Ptyping (Γ ,, vdef na s b B) A (tSort sA) ->
        Σ ⨾ Γ ,, vdef na s b B ⊢ t : A ->
        Ptyping (Γ ,, vdef na s b B) t A ->
        Ptyping Γ (tLetIn na s b B t A) (A {0 := b})) ->

    (* T6. type_App: the binder's judgement, as in T3 and T4 *)
    (forall Γ t na A B sA sB u,
        lift_typing1 TP Γ (j_vass_s na A sA) ->
        Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
        Ptyping (Γ ,, vass na sA A) B (tSort sB) ->
        Σ ⨾ Γ ⊢ t : tProd na sA sB A B -> Ptyping Γ t (tProd na sA sB A B) ->
        Σ ⨾ Γ ⊢ u : A -> Ptyping Γ u A ->
        Ptyping Γ (tApp na sA sB A B t u) (B {0 := u})) ->

    (* T7. type_Const *)
    (forall Γ cst u decl,
        wflP Γ ->
        declared_constant Σ cst decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        Ptyping Γ (tConst cst u) decl.(cst_type)@[u]) ->

    (* T8. type_Ind *)
    (forall Γ ind u args mdecl idecl,
        wflP Γ ->
        declared_inductive Σ ind mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        ctx_inst (TPΣ Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
        Ptyping Γ (tInd ind u args) (tSort (idecl.(ind_sort)@[u]))) ->

    (* T9. type_Construct *)
    (forall Γ ind i u args mdecl idecl cdecl,
        wflP Γ ->
        declared_constructor Σ (ind, i) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        ctx_inst (TPΣ Σ) Γ args
          (List.rev (cstr_telescope ind mdecl cdecl u)) ->
        Ptyping Γ (tConstruct ind i u args)
                  (cstr_node_type ind mdecl cdecl u args)) ->

    (* T10. type_Case *)
    (forall Γ ci p c brs indices ps mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
        Ptyping Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
        Ptyping Γ (case_type predctx p indices c) (tSort ps) ->
        Ptyping Γ (tCase ci p c brs) (case_type predctx p indices c)) ->

    (* T11. type_Proj: the node's parameters get a walk of their own, as at T8
       and T9, since [conv_Proj] compares the two sides' copies of them *)
    (forall Γ p c u mdecl idecl cdecl pdecl args s,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        Σ ⨾ Γ ⊢ c : tInd p.(proj_ind) u args ->
        Ptyping Γ c (tInd p.(proj_ind) u args) ->
        #|args| = ind_npars mdecl ->
        ctx_inst (TPΣ Σ) Γ args
          (List.rev (ind_params mdecl : context)@[u]) ->
        Σ ⨾ Γ ⊢ subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
        Ptyping Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
        eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
        Ptyping Γ (tProj p u args s c)
                  (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])) ->

    (* T12. type_Fix *)
    (forall Γ mfix n decl,
        wflP Γ ->
        fix_guard Σ Γ mfix ->
        nth_error mfix n = Some decl ->
        All (on_def_type (lift_typing1 TP) Γ) mfix ->
        All (on_def_body (lift_typing1 TP) (fix_context mfix) Γ) mfix ->
        wflP (Γ ,,, fix_context mfix) ->
        wf_fixpoint Σ mfix ->
        All (fun ob => TP Γ (ob_lambda ob) (ob_pi ob) × TP Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
        Ptyping Γ (tFix mfix n) decl.(dtype)) ->

    (* T13. type_CoFix *)
    (forall Γ mfix n decl,
        wflP Γ ->
        cofix_guard Σ Γ mfix ->
        nth_error mfix n = Some decl ->
        All (on_def_type (lift_typing1 TP) Γ) mfix ->
        All (on_def_body (lift_typing1 TP) (fix_context mfix) Γ) mfix ->
        wflP (Γ ,,, fix_context mfix) ->
        wf_cofixpoint Σ mfix ->
        Ptyping Γ (tCoFix mfix n) decl.(dtype)) ->

    (* T13b. type_Prim *)
    (forall Γ p prim_ty cdecl,
        wflP Γ ->
        primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
        declared_constant Σ prim_ty cdecl ->
        primitive_invariants (prim_val_tag p) cdecl ->
        primitive_typing_hyps TPΣ Σ Γ p ->
        Ptyping Γ (tPrim p) (prim_type p prim_ty)) ->

    (* T14. type_Conv  -- THE POINT: an IH for the conversion derivation *)
    (forall Γ t A B s,
        Σ ⨾ Γ ⊢ t : A -> Ptyping Γ t A ->
        Σ ⨾ Γ ⊢ B : tSort s -> Ptyping Γ B (tSort s) ->
        conv_relationT Γ  A B (tSort s) -> Pconversion Γ  A B (tSort s) ->
        Ptyping Γ t B) ->

    (* T15. type_Up *)
    (forall Γ A s s',
        Σ ⨾ Γ ⊢ A : tSort s -> Ptyping Γ A (tSort s) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Ptyping Γ (tUp s s' A) (tSort s')) ->

    (* T16. type_Raise *)
    (forall Γ t A s s',
        Σ ⨾ Γ ⊢ t : A -> Ptyping Γ t A ->
        Σ ⨾ Γ ⊢ A : tSort s -> Ptyping Γ A (tSort s) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Ptyping Γ t (tUp s s' A)) ->

    (* T17. type_Lower *)
    (forall Γ t A s s',
        Σ ⨾ Γ ⊢ t : tUp s s' A -> Ptyping Γ t (tUp s s' A) ->
        Σ ⨾ Γ ⊢ A : tSort s -> Ptyping Γ A (tSort s) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Ptyping Γ t A) ->

    (* T18. type_UpA *)
    (forall Γ na sA sB A B s s' sT sU f,
        wflP Γ ->
        Σ ⨾ Γ ⊢ f : tProd na sA sB A B -> Ptyping Γ f (tProd na sA sB A B) ->
        Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort sT -> Ptyping Γ (tProd na sA sB A B) (tSort sT) ->
        arity_concl B = Some s ->
        arity_relevant (tProd na sA sB A B) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Σ ⨾ Γ ⊢ arity_up (tProd na sA sB A B) s' : tSort sU ->
        Ptyping Γ (arity_up (tProd na sA sB A B) s') (tSort sU) ->
        Ptyping Γ (tUpA (tProd na sA sB A B) s' f) (arity_up (tProd na sA sB A B) s')) ->
    (* T18. type_Nat: the payload is an atomic binary value. *)
    (forall Γ key value md (view : literal_nat_rule_view key md),
        wflP Γ -> lookup_env Σ.1 key = Some (InductiveDecl md) ->
        Ptyping Γ (tNat (mkInd key 0) value) (tInd (mkInd key 0) [] [])) ->
    (* T19. type_Str: the literal is typed at [String] as its expansion. *)
    (forall Γ n p e, wflP Γ ->
        Σ ⨾ Γ ⊢ e : string_type n -> Ptyping Γ e (string_type n) ->
        string_registered Σ.1 n -> string_shape n p e ->
        Ptyping Γ (tStr n p e) (string_type n)) ->

  (* ---------------------------------------------------------------- *)
  (* ---  the [convSpec0] constructors  -------------------------- *)
  (* ---------------------------------------------------------------- *)

    (* C1. conv_Trans *)
    (forall Γ  t u v A,
        is_closed_context Γ ->
        conv_relationT Γ  t u A -> Pconversion Γ  t u A ->
        conv_relationT Γ  u v A -> Pconversion Γ  u v A ->
        Pconversion Γ  t v A) ->

    (* C2. conv_Sym *)
    (forall Γ  t u A,
        conv_relationT Γ  t u A -> Pconversion Γ  t u A ->
        Pconversion Γ  u t A) ->

    (* C3. conv_Refl *)
    (forall Γ  t A,
        Σ ⨾ Γ ⊢ t : A -> Ptyping Γ t A ->
        Pconversion Γ  t t A) ->

    (* C4. conv_Conv -- two recursive conversion premises plus the typing of the new type. *)
    (forall Γ  t u A B s,
        conv_relationT Γ  t u A -> Pconversion Γ  t u A ->
        Σ ⨾ Γ ⊢ B : tSort s -> Ptyping Γ B (tSort s) ->
        conv_relationT Γ  A B (tSort s) -> Pconversion Γ  A B (tSort s) ->
        Pconversion Γ  t u B) ->

    (* C5. conv_Ind *)
    (forall Γ  i u u' args args' mdecl idecl,
        wflP Γ ->
        declared_inductive Σ i mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (eq_universe Σ ) u u' ->
        conv_ctx_inst (convP ) Γ args args'
          (List.rev (ind_telescope mdecl idecl u)) ->
        Pconversion Γ  (tInd i u args) (tInd i u' args')
                    (tSort (idecl.(ind_sort)@[u]))) ->

    (* C6. conv_Construct *)
    (forall Γ  i k u u' args args' mdecl idecl cdecl,
        wflP Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (eq_universe Σ ) u u' ->
        conv_ctx_inst (convP ) Γ args args'
          (List.rev (cstr_telescope i mdecl cdecl u)) ->
        Pconversion Γ  (tConstruct i k u args) (tConstruct i k u' args')
                    (cstr_node_type i mdecl cdecl u args)) ->

    (* C7. conv_Sort *)
    (forall Γ  s s',
        wflP Γ -> wf_sort Σ s -> wf_sort Σ s' ->
        eq_sort Σ  s s' ->
        Pconversion Γ  (tSort s) (tSort s') (tSort (Sort.super s'))) ->

    (* C8. conv_Const *)
    (forall Γ  c decl u u',
        wflP Γ ->
        declared_constant Σ c decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        consistent_instance_ext Σ decl.(cst_universes) u' ->
        cmp_universe_instance (eq_universe Σ ) u u' ->
        Pconversion Γ  (tConst c u) (tConst c u') decl.(cst_type)@[u]) ->

    (* C9. conv_App *)
    (forall Γ  na na' t t' u u' A A' B B' sA sA' sB sB',
        eq_binder_annot na na' ->
        eq_sort Σ  sA sA' -> wf_sort Σ sA' ->
        eq_sort Σ  sB sB' -> wf_sort Σ sB' ->
        lift_typing1 TP Γ (j_vass_s na A sA) ->
        conv_relationT Γ  A A' (tSort sA) -> Pconversion Γ  A A' (tSort sA) ->
        conv_relationT (Γ ,, vass na sA A)  B B' (tSort sB) ->
        Pconversion (Γ ,, vass na sA A)  B B' (tSort sB) ->
        conv_relationT Γ  t t' (tProd na sA sB A B) ->
        Pconversion Γ  t t' (tProd na sA sB A B) ->
        conv_relationT Γ  u u' A -> Pconversion Γ  u u' A ->
        Pconversion Γ  (tApp na sA sB A B t u) (tApp na' sA' sB' A' B' t' u')
                    (B {0 := u})) ->

    (* C10. conv_Lambda *)
    (forall Γ  na na' ty ty' codom codom' s s' s2 s2' t t',
        eq_binder_annot na na' ->
        eq_sort Σ  s s' -> wf_sort Σ s' ->
        eq_sort Σ  s2 s2' -> wf_sort Σ s2' ->
        lift_typing1 TP Γ (j_vass_s na ty s) ->
        conv_relationT Γ  ty ty' (tSort s) -> Pconversion Γ  ty ty' (tSort s) ->
        conv_relationT (Γ ,, vass na s ty)  codom codom' (tSort s2) ->
        Pconversion (Γ ,, vass na s ty)  codom codom' (tSort s2) ->
        conv_relationT (Γ ,, vass na s ty)  t t' codom ->
        Pconversion (Γ ,, vass na s ty)  t t' codom ->
        Pconversion Γ  (tLambda na s s2 ty codom t) (tLambda na' s' s2' ty' codom' t')
                    (tProd na s s2 ty codom)) ->

    (* C11. conv_Prod *)
    (forall Γ  na na' a a' b b' s1 s1' s2 s2',
        eq_binder_annot na na' ->
        eq_sort Σ  s1 s1' -> wf_sort Σ s1' ->
        eq_sort Σ  s2 s2' -> wf_sort Σ s2' ->
        lift_typing1 TP Γ (j_vass_s na a s1) ->
        conv_relationT Γ  a a' (tSort s1) -> Pconversion Γ  a a' (tSort s1) ->
        conv_relationT (Γ ,, vass na s1 a)  b b' (tSort s2) ->
        Pconversion (Γ ,, vass na s1 a)  b b' (tSort s2) ->
        Pconversion Γ  (tProd na s1 s2 a b) (tProd na' s1' s2' a' b')
                    (tSort (Sort.sort_of_product s1 s2))) ->

    (* C12. conv_LetIn *)
    (forall Γ  na na' t t' ty ty' codom codom' s s' s2 u u',
        eq_binder_annot na na' -> eq_sort Σ  s s' -> wf_sort Σ s' ->
        lift_typing1 TP Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
        conv_relationT Γ  t t' ty -> Pconversion Γ  t t' ty ->
        conv_relationT Γ  ty ty' (tSort s) -> Pconversion Γ  ty ty' (tSort s) ->
        conv_relationT (Γ ,, vdef na s t ty)  codom codom' (tSort s2) ->
        Pconversion (Γ ,, vdef na s t ty)  codom codom' (tSort s2) ->
        conv_relationT (Γ ,, vdef na s t ty)  u u' codom ->
        Pconversion (Γ ,, vdef na s t ty)  u u' codom ->
        Pconversion Γ  (tLetIn na s t ty u codom) (tLetIn na' s' t' ty' u' codom')
                    (codom {0 := t})) ->

    (* C13. conv_Case *)
    (forall Γ  ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := case_motive predctx' p' in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        eq_sort Σ  ps ps' ->
        Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
        Ptyping Γ (case_type predctx p indices c) (tSort ps) ->
        Σ ⨾ Γ ,,, predctx' ⊢ p'.(preturn) : tSort ps' ->
        Ptyping (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
        conv_predicate (convP ) (eq_universe Σ ) Γ p p'
          (List.rev (ind_telescope mdecl idecl p.(puinst))) ps ->
        conv_relationT Γ  c c'
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        Pconversion Γ  c c'
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        conv_branches (convP ) Γ p brs brs' typs ->
        Σ ⨾ Γ ⊢ tCase ci p' c' brs' : case_type predctx p indices c ->
        Ptyping Γ (tCase ci p' c' brs') (case_type predctx p indices c) ->
        Pconversion Γ  (tCase ci p c brs) (tCase ci p' c' brs')
                    (case_type predctx p indices c)) ->

    (* C14. conv_Proj *)
    (forall Γ  p c c' u u' mdecl idecl cdecl pdecl args args' s s',
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        eq_sort Σ  s s' -> wf_sort Σ s' ->
        cmp_universe_instance (eq_universe Σ ) u u' ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        #|args| = ind_npars mdecl ->
        Σ ⨾ Γ ⊢ subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
        Ptyping Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
        conv_ctx_inst (convP ) Γ args args'
          (List.rev (ind_params mdecl : context)@[u]) ->
        conv_relationT Γ  c c' (tInd p.(proj_ind) u args) ->
        Pconversion Γ  c c' (tInd p.(proj_ind) u args) ->
        eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
        Pconversion Γ  (tProj p u args s c) (tProj p u' args' s' c')
                    (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])) ->

    (* C15. conv_Fix *)
    (forall Γ  mfix mfix' idx decl,
        nth_error mfix idx = Some decl ->
        wflP Γ ->
        fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
        All (on_def_type (lift_typing1 TP) Γ) mfix ->
        All (on_def_body (lift_typing1 TP) (fix_context mfix) Γ) mfix ->
        All (on_def_type (lift_typing1 TP) Γ) mfix' ->
        All (on_def_body (lift_typing1 TP) (fix_context mfix') Γ) mfix' ->
        wflP (Γ ,,, fix_context mfix) ->
        wflP (Γ ,,, fix_context mfix') ->
        wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
        conv_mfixpoint (convP ) (eq_sort Σ ) Γ mfix mfix' ->
        All (fun ob => TP Γ (ob_lambda ob) (ob_pi ob) × TP Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
        All (fun ob => TP Γ (ob_lambda ob) (ob_pi ob) × TP Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix') ->
        Pconversion Γ  (tFix mfix idx) (tFix mfix' idx) decl.(dtype)) ->

    (* C16. conv_CoFix *)
    (forall Γ  mfix mfix' idx decl,
        nth_error mfix idx = Some decl ->
        wflP Γ ->
        cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
        All (on_def_type (lift_typing1 TP) Γ) mfix ->
        All (on_def_body (lift_typing1 TP) (fix_context mfix) Γ) mfix ->
        All (on_def_type (lift_typing1 TP) Γ) mfix' ->
        All (on_def_body (lift_typing1 TP) (fix_context mfix') Γ) mfix' ->
        wflP (Γ ,,, fix_context mfix) ->
        wflP (Γ ,,, fix_context mfix') ->
        wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
        conv_mfixpoint (convP ) (eq_sort Σ ) Γ mfix mfix' ->
        Pconversion Γ  (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype)) ->

    (* C16b. conv_Prim *)
    (forall Γ  p p' prim_ty cdecl,
        wflP Γ ->
        primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
        declared_constant Σ prim_ty cdecl ->
        primitive_invariants (prim_val_tag p) cdecl ->
        primitive_typing_hyps TPΣ Σ Γ p ->
        primitive_typing_hyps TPΣ Σ Γ p' ->
        conv_prims (convP ) (eq_universe Σ ) Γ p p' ->
        Pconversion Γ  (tPrim p) (tPrim p') (prim_type p prim_ty)) ->

    (* C17. conv_beta *)
    (forall Γ  na A t a B sA sB na' A' B' sA' sB',
        lift_typing1 TP Γ (j_vass_s na A sA) ->
        Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
        Ptyping (Γ ,, vass na sA A) B (tSort sB) ->
        Σ ⨾ Γ ,, vass na sA A ⊢ t : B -> Ptyping (Γ ,, vass na sA A) t B ->
        Σ ⨾ Γ ⊢ a : A -> Ptyping Γ a A ->
        Σ ⨾ Γ ⊢ (tLambda na' sA' sB' A' B' t) : tProd na sA sB A B ->
        Ptyping Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B) ->
        Pconversion Γ  (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a)
                    (t {0 := a}) (B {0 := a})) ->

    (* C18. conv_zeta *)
    (forall Γ  na A t a B sA sB,
        lift_typing1 TP Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
        Σ ⨾ Γ ,, vdef na sA a A ⊢ t : B -> Ptyping (Γ ,, vdef na sA a A) t B ->
        Σ ⨾ Γ ,, vdef na sA a A ⊢ B : tSort sB ->
        Ptyping (Γ ,, vdef na sA a A) B (tSort sB) ->
        Pconversion Γ  (tLetIn na sA a A t B) (t {0 := a}) (B {0 := a})) ->

    (* C19. conv_rel *)
    (forall Γ  i body decl,
        wflP Γ ->
        nth_error Γ i = Some decl ->
        decl.(decl_body) = Some body ->
        Pconversion Γ  (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type))) ->

    (* C20. conv_iota_rel *)
    (forall Γ  ci mdecl idecl cdecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        cmp_universe_instance (eq_universe Σ ) u p.(puinst) ->
        idecl.(ind_relevance) = Relevant ->
        Σ ⨾ Γ ⊢ tConstruct ci.(ci_ind) c u args
                : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
        Ptyping Γ (tConstruct ci.(ci_ind) c u args)
                  (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        is_relevant TPΣ Σ Γ
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        nth_error idecl.(ind_ctors) c = Some cdecl ->
        ctx_inst (TPΣ Σ) Γ args
          (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
        cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
          = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
        Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        Σ ⨾ Γ ⊢ case_type predctx p indices
          (tConstruct ci.(ci_ind) c u args) : tSort ps ->
        Ptyping Γ (case_type predctx p indices
          (tConstruct ci.(ci_ind) c u args)) (tSort ps) ->
        nth_error brs c = Some br ->
        #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
        Pconversion Γ  (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
                    (iota_red ci.(ci_npar) p args br)
                    (case_type predctx p indices
                       (tConstruct ci.(ci_ind) c u args))) ->

    (* C21. conv_iota_irrel *)
    (forall Γ  ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_relevance) = Irrelevant ->
        (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
        constructor_fields_are_proofs cdecl = true ->
        Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
        Ptyping Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        is_irrelevant TPΣ Σ Γ
          (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
        Ptyping Γ (case_type predctx p indices c) (tSort ps) ->
        nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
        nth_error brs 0 = Some br ->
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        conv_relationT (Γ ,,, cbty.1)
          (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
        Pconversion (Γ ,,, cbty.1)
          (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
        let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
        let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices)
                            p.(puinst) p.(pcontext)
                            (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                            cbty.1 cbty.1) in
        Pconversion Γ  (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
                    (case_type predctx p indices c)) ->

    (* C22. conv_fix *)
    (forall Γ  mfix idx args narg fn arg Targ T,
        Σ ⨾ Γ ⊢ mkApps (tFix mfix idx) args : T ->
        Ptyping Γ (mkApps (tFix mfix idx) args) T ->
        unfold_fix mfix idx = Some (narg, fn) ->
        is_constructor narg (map aa_arg args) = true ->
        nth_error args narg = Some arg ->
        Σ ⨾ Γ ⊢ arg.(aa_arg) : Targ ->
        Ptyping Γ arg.(aa_arg) Targ ->
        is_relevant TPΣ Σ Γ Targ ->
        Pconversion Γ  (mkApps (tFix mfix idx) args) (mkApps fn args) T) ->

    (* C23. conv_cofix_proj *)
    (forall Γ  p u pars sp mfix idx args narg fn T,
        Σ ⨾ Γ ⊢ tProj p u pars sp (mkApps (tCoFix mfix idx) args) : T ->
        Ptyping Γ (tProj p u pars sp (mkApps (tCoFix mfix idx) args)) T ->
        Σ ⨾ Γ ⊢ tProj p u pars sp (mkApps fn args) : T ->
        Ptyping Γ (tProj p u pars sp (mkApps fn args)) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        Pconversion Γ  (tProj p u pars sp (mkApps (tCoFix mfix idx) args))
                    (tProj p u pars sp (mkApps fn args)) T) ->

    (* C24. conv_delta *)
    (forall Γ  c decl body (isdecl : declared_constant Σ c decl) u,
        Σ ⨾ Γ ⊢ tConst c u : decl.(cst_type)@[u] ->
        Ptyping Γ (tConst c u) decl.(cst_type)@[u] ->
        decl.(cst_body) = Some body ->
        Pconversion Γ  (tConst c u) body@[u] decl.(cst_type)@[u]) ->

    (* C25. conv_proj *)
    (forall Γ  p u pars sp mdecl idecl cdecl pdecl args u' arg T,
        Σ ⨾ Γ ⊢ tProj p u pars sp
                     (tConstruct p.(proj_ind) 0 u' args) : T ->
        Ptyping Γ (tProj p u pars sp
                     (tConstruct p.(proj_ind) 0 u' args)) T ->
        Σ ⨾ Γ ⊢ arg : T -> Ptyping Γ arg T ->
        nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        ctx_inst (TPΣ Σ) Γ args
          (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
        cstr_node_type p.(proj_ind) mdecl cdecl u args
          = tInd p.(proj_ind) u pars ->
        Pconversion Γ  (tProj p u pars sp
                       (tConstruct p.(proj_ind) 0 u' args))
                    arg T) ->

    (* C26. conv_quot_lift *)
    (forall Γ  lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T,
        declared_constant Σ lift decl ->
        decl.(cst_quot) = Some QuotLift ->
        declared_constant Σ mk decl' ->
        decl'.(cst_quot) = Some QuotMk ->
        n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
        fa.(aa_arg) = m3.(aa_arg) ->
        Sort.is_propositional m3.(aa_scod) = false ->
        Σ ⨾ Γ ⊢ n6.(aa_arg) : Tq ->
        Ptyping Γ n6.(aa_arg) Tq ->
        is_relevant TPΣ Σ Γ Tq ->
        Σ ⨾ Γ ⊢ mkApps (tConst lift u)
                     (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args) : T ->
        Ptyping Γ (mkApps (tConst lift u)
                     (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
        Σ ⨾ Γ ⊢ mkApps n4.(aa_arg) (fa :: args) : T ->
        Ptyping Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
        Pconversion Γ  (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args))
                    (mkApps n4.(aa_arg) (fa :: args)) T) ->

    (* C27. conv_quot_ind *)
    (forall Γ  ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T,
        declared_constant Σ ind decl ->
        decl.(cst_quot) = Some QuotInd ->
        declared_constant Σ mk decl' ->
        decl'.(cst_quot) = Some QuotMk ->
        n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
        fa.(aa_arg) = m3.(aa_arg) ->
        Σ ⨾ Γ ⊢ n5.(aa_arg) : Tq ->
        Ptyping Γ n5.(aa_arg) Tq ->
        is_relevant TPΣ Σ Γ Tq ->
        Σ ⨾ Γ ⊢ mkApps (tConst ind u)
                     (n1 :: n2 :: n3 :: n4 :: n5 :: args) : T ->
        Ptyping Γ (mkApps (tConst ind u)
                     (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
        Σ ⨾ Γ ⊢ mkApps n4.(aa_arg) (fa :: args) : T ->
        Ptyping Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
        Pconversion Γ  (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args))
                    (mkApps n4.(aa_arg) (fa :: args)) T) ->

    (* C28. conv_PI *)
    (forall Γ  t u A,
        Σ ⨾ Γ ⊢ t : A -> Ptyping Γ t A ->
        Σ ⨾ Γ ⊢ u : A -> Ptyping Γ u A ->
        is_irrelevant TPΣ Σ Γ A ->
        Pconversion Γ  t u A) ->

    (* C29. conv_η_fun *)
    (forall Γ  na t u A B sA sB,
        lift_typing1 TP Γ (j_vass_s na A sA) ->
        Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
        Ptyping (Γ ,, vass na sA A) B (tSort sB) ->
        Σ ⨾ Γ ⊢ t : tProd na sA sB A B ->
        Ptyping Γ t (tProd na sA sB A B) ->
        Σ ⨾ Γ ⊢ u : tProd na sA sB A B ->
        Ptyping Γ u (tProd na sA sB A B) ->
        conv_relationT (Γ ,, vass na sA A)
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
        Pconversion (Γ ,, vass na sA A)
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
          (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
        Pconversion Γ  t u (tProd na sA sB A B)) ->

    (* C30. conv_η_record *)
    (forall Γ  t u ind mdecl idecl cdecl univ args,
        declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
        eta_record idecl = true ->
        Σ ⨾ Γ ⊢ t : tInd ind univ args ->
        Ptyping Γ t (tInd ind univ args) ->
        Σ ⨾ Γ ⊢ u : tInd ind univ args ->
        Ptyping Γ u (tInd ind univ args) ->
        conv_relationT Γ  (record_eta ind mdecl idecl cdecl univ args t)
                      (record_eta ind mdecl idecl cdecl univ args u)
                      (tInd ind univ args) ->
        Pconversion Γ  (record_eta ind mdecl idecl cdecl univ args t)
                      (record_eta ind mdecl idecl cdecl univ args u)
                      (tInd ind univ args) ->
        Pconversion Γ  t u (tInd ind univ args)) ->

    (* C31. conv_Raise *)
    (forall Γ  t u A s s',
        conv_relationT Γ  t u A -> Pconversion Γ  t u A ->
        Σ ⨾ Γ ⊢ A : tSort s -> Ptyping Γ A (tSort s) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Pconversion Γ  t u (tUp s s' A)) ->

    (* C32. conv_Lower *)
    (forall Γ  t u A s s',
        conv_relationT Γ  t u (tUp s s' A) -> Pconversion Γ  t u (tUp s s' A) ->
        Σ ⨾ Γ ⊢ A : tSort s -> Ptyping Γ A (tSort s) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Pconversion Γ  t u A) ->

    (* C33. conv_Up *)
    (forall Γ  A A' s s' t t',
        wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
        eq_sort Σ  s t -> eq_sort Σ  s' t' ->
        leq_sort (global_ext_constraints Σ) s s' ->
        leq_sort (global_ext_constraints Σ) t t' ->
        conv_relationT Γ  A A' (tSort s) -> Pconversion Γ  A A' (tSort s) ->
        Pconversion Γ  (tUp s s' A) (tUp t t' A') (tSort s')) ->

    (* C34. conv_up_refl *)
    (forall Γ  A s s',
        Σ ⨾ Γ ⊢ A : tSort s -> Ptyping Γ A (tSort s) ->
        wf_sort Σ s' -> eq_sort Σ  s s' ->
        Pconversion Γ  (tUp s s' A) A (tSort s')) ->

    (* C35. conv_up_up *)
    (forall Γ  A s s' s'',
        Σ ⨾ Γ ⊢ A : tSort s -> Ptyping Γ A (tSort s) ->
        wf_sort Σ s' -> wf_sort Σ s'' ->
        leq_sort (global_ext_constraints Σ) s s' ->
        leq_sort (global_ext_constraints Σ) s' s'' ->
        Pconversion Γ  (tUp s' s'' (tUp s s' A)) (tUp s s'' A) (tSort s'')) ->

    (* C36. conv_up_Prod *)
    (forall Γ  na A B sA sB s',
        lift_typing1 TP Γ (j_vass_s na A sA) ->
        Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
        Ptyping (Γ ,, vass na sA A) B (tSort sB) ->
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s' ->
        Pconversion Γ  (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B))
          (tProd na sA s' A (tUp sB s' B)) (tSort s')) ->

    (* C37. conv_up_dom *)
    (forall Γ  na A B s1 s1' s2,
        lift_typing1 TP Γ (j_vass_s na A s1) ->
        Σ ⨾ Γ ,, vass na s1 A ⊢ B : tSort s2 ->
        Ptyping (Γ ,, vass na s1 A) B (tSort s2) ->
        Σ ⨾ Γ ,, vass na s1' (tUp s1 s1' A) ⊢ B : tSort s2 ->
        Ptyping (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2) ->
        wf_sort Σ s1' -> wf_sort Σ (Sort.sort_of_product s1' s2) ->
        leq_sort (global_ext_constraints Σ) s1 s1' ->
        Pconversion Γ  (tProd na s1' s2 (tUp s1 s1' A) B)
          (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B))
          (tSort (Sort.sort_of_product s1' s2))) ->

    (* C38. conv_case_up *)
    (forall Γ  ci p c brs s' T,
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) p.(psort) s' ->
        Σ ⨾ Γ ⊢ tCase ci (lift_predicate p s') c brs : T -> Ptyping Γ (tCase ci (lift_predicate p s') c brs) T ->
        Σ ⨾ Γ ⊢ tCase ci p c brs : T -> Ptyping Γ (tCase ci p c brs) T ->
        Pconversion Γ  (tCase ci (lift_predicate p s') c brs) (tCase ci p c brs) T) ->

    (* C39. conv_fix_up *)
    (forall Γ  mfix mfix' idx T,
        Σ ⨾ Γ ⊢ tFix mfix' idx : T -> Ptyping Γ (tFix mfix' idx) T ->
        Σ ⨾ Γ ⊢ tFix mfix idx : T -> Ptyping Γ (tFix mfix idx) T ->
        conv_mfixpoint_up (convP ) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
        Pconversion Γ  (tFix mfix' idx) (tFix mfix idx) T) ->

    (* C40. conv_cofix_up *)
    (forall Γ  mfix mfix' idx T,
        Σ ⨾ Γ ⊢ tCoFix mfix' idx : T -> Ptyping Γ (tCoFix mfix' idx) T ->
        Σ ⨾ Γ ⊢ tCoFix mfix idx : T -> Ptyping Γ (tCoFix mfix idx) T ->
        conv_mfixpoint_up (convP ) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
        Pconversion Γ  (tCoFix mfix' idx) (tCoFix mfix idx) T) ->

    (* C41. conv_UpA *)
    (forall Γ T T' s' t' f f' sU,
        Σ ⨾ Γ ⊢ tUpA T s' f : arity_up T s' -> Ptyping Γ (tUpA T s' f) (arity_up T s') ->
        Σ ⨾ Γ ⊢ tUpA T' t' f' : arity_up T s' -> Ptyping Γ (tUpA T' t' f') (arity_up T s') ->
        conv_relationT Γ T T' (tSort sU) -> Pconversion Γ T T' (tSort sU) ->
        eq_sort Σ s' t' ->
        conv_relationT Γ f f' T -> Pconversion Γ f f' T ->
        Pconversion Γ (tUpA T s' f) (tUpA T' t' f') (arity_up T s')) ->

    (* C42. conv_upA_beta *)
    (forall Γ na sA sB A B na' sA' sB' A' B' s s' f a,
        lift_typing1 TP Γ (j_vass_s na A sA) ->
        Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
        Ptyping (Γ ,, vass na sA A) B (tSort sB) ->
        Σ ⨾ Γ ⊢ a : A -> Ptyping Γ a A ->
        arity_concl B' = Some s ->
        Σ ⨾ Γ ⊢ tUpA (tProd na' sA' sB' A' B') s' f : tProd na sA sB A B ->
        Ptyping Γ (tUpA (tProd na' sA' sB' A' B') s' f) (tProd na sA sB A B) ->
        Σ ⨾ Γ ⊢ up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a) : B {0 := a} ->
        Ptyping Γ (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a)) (B {0 := a}) ->
        Pconversion Γ (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a)
          (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a)) (B {0 := a})) ->

    (* C43. conv_up_Ind *)
    (forall Γ i u u' args args' mdecl idecl v s',
        wflP Γ ->
        declared_inductive Σ i mdecl idecl ->
        mdecl.(ind_variance) = Some v ->
        ind_movable i mdecl idecl = true ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        ctx_inst (TPΣ Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
        ctx_inst (TPΣ Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
        All2 up_shape args args' ->
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) (idecl.(ind_sort)@[u]) s' ->
        eq_sort Σ (idecl.(ind_sort)@[u']) s' ->
        Pconversion Γ (tUp (idecl.(ind_sort)@[u]) s' (tInd i u args)) (tInd i u' args') (tSort s')) ->

    (* C44. conv_Construct_irr *)
    (forall Γ i k u u' pars pars' fields fields' mdecl idecl cdecl v T,
        wflP Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        mdecl.(ind_variance) = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        #|pars| = mdecl.(ind_npars) -> #|pars'| = mdecl.(ind_npars) ->
        Σ ⨾ Γ ⊢ tConstruct i k u (pars ++ fields) : T ->
        Ptyping Γ (tConstruct i k u (pars ++ fields)) T ->
        Σ ⨾ Γ ⊢ tConstruct i k u' (pars' ++ fields') : T ->
        Ptyping Γ (tConstruct i k u' (pars' ++ fields')) T ->
        conv_ctx_inst (convP ) Γ (pars ++ fields) (pars ++ fields')
          (List.rev (cstr_telescope i mdecl cdecl u)) ->
        Pconversion Γ (tConstruct i k u (pars ++ fields))
          (tConstruct i k u' (pars' ++ fields')) T) ->
    (forall Γ ind value T,
        Σ ⨾ Γ ⊢ tNat ind value : T -> Ptyping Γ (tNat ind value) T ->
        Σ ⨾ Γ ⊢ nat_literal_view ind value : T ->
        Ptyping Γ (nat_literal_view ind value) T ->
        Pconversion Γ (tNat ind value) (nat_literal_view ind value) T) ->
    (forall Γ n p e T,
        Σ ⨾ Γ ⊢ tStr n p e : T -> Ptyping Γ (tStr n p e) T ->
        Σ ⨾ Γ ⊢ e : T -> Ptyping Γ e T ->
        Pconversion Γ (tStr n p e) e T) ->

    (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Ptyping Γ t T)
    × (forall Γ  t u A, conv_relationT Γ  t u A -> Pconversion Γ  t u A).
  Proof.
    intros XRel XSort XProd XLam XLet XApp XConst XInd XConstruct XCase XProj
           XFix XCoFix XPrim XConv XUp XRaise XLower XUpA XNat XStr.
    intros C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 C13 C14 C15 C16 C16b C17 C18 C19
           C20 C21 C22 C23 C24 C25 C26 C27 C28 C29 C30 C31 C32 C33 C34 C35 C36 C37
           C38 C39 C40 C41 C42 C43 C44 CNat CStr.
    apply typing_convSpec0_size_ind.
    - intros Γ t T d IHt IHc.
      destruct d;
        [ eapply XRel | eapply XSort | eapply XProd | eapply XLam | eapply XLet
        | eapply XApp | eapply XConst | eapply XInd | eapply XConstruct
        | eapply XCase | eapply XProj | eapply XFix | eapply XCoFix
        | eapply XPrim | eapply XConv | eapply XUp | eapply XRaise
        | eapply XLower | eapply XUpA | eapply XNat | eapply XStr ];
        try solve [ fin IHt IHc ].
      (* [type_UpA] has no context premise: its context is the one of the
         lifted function's typing. *)
      all: match goal with h : _ ;;; _ |- _ : _ |- All_local_env _ _ =>
             apply (wfl_conj _ _ _ _ IHt IHc (typing_wf_local h));
             pose proof (typing_wf_local_size' h); cbn; lia end.
    - intros Γ  t u A c IHt IHc.
      destruct c;
        [ eapply C1 | eapply C2 | eapply C3 | eapply C4 | eapply C5 | eapply C6
        | eapply C7 | eapply C8 | eapply C9 | eapply C10 | eapply C11
        | eapply C12 | eapply C13 | eapply C14 | eapply C15 | eapply C16
        | eapply C16b | eapply C17 | eapply C18 | eapply C19 | eapply C20 | eapply C21
        | eapply C22 | eapply C23 | eapply C24 | eapply C25 | eapply C26
        | eapply C27 | eapply C28 | eapply C29 | eapply C30 | eapply C31
        | eapply C32 | eapply C33 | eapply C34 | eapply C35 | eapply C36
        | eapply C37 | eapply C38 | eapply C39 | eapply C40 | eapply C41
        | eapply C42 | eapply C43 | eapply C44 | eapply CNat | eapply CStr ];
        try solve [ fin IHt IHc ].
  Qed.

End CombinedInd.
