(* Distributed under the terms of the MIT license. *)
(** * Run 45 (topic D2): the conversion oracle of the late check

    [mvp_cv_d2] extends the oracle [mvp_cv_ext] of [NestedMvpConv.v] by
    entries that the late fields of a real block need.  It is read ONLY by
    the conversion-aware late check ([mvp_late_cv] of [NestedMvpTarget.v],
    behind the switch [mvp_dx]); every other check keeps [mvp_cv_ext].

    - [mvp_dbn] unfolds an applied constant [c a1 .. an] whose body starts
      with [n] lambdas carrying the annotations of the applications
      (delta, then [n] beta steps); [n = 0] is a bare constant.
    - [mvp_ycv] is [mvp_xcv] with three more congruences: the same
      inductive at the same instance with arguments related by [mvp_ycv];
      a stacked lift on the LEFT against the single lift ([conv_up_up],
      the direction [mvp_xcv] does not have); an application with the
      same function whose arguments are related by [mvp_ycv].
    - [mvp_cv_upind_r] is [conv_up_Ind] read from right to left: the
      inferred type is the inductive at the higher instance with lifted
      arguments, the expected one the plain inductive ([type_Lower]).
    - [mvp_cv_upv] first converts the arguments of the inferred inductive
      to the arguments of the expected one with one lift removed
      ([mvp_unshape]), by [mvp_ycv], and then applies [mvp_cv_upind].
    - [mvp_cv_d2] tries [mvp_cv_ext], then the three entries above, then
      the same after one [mvp_dbn] unfolding of the inferred type
      ([mvp_cv_d2l]) or of the expected type ([mvp_cv_d2r]).

    Every entry is sound for the fork's typing ([mvp_cv_d2_sound], in the
    form [mvp_cv_sound] that [mvp_infer_cv_sound] consumes).  No fuel: all
    functions are structural. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaCase PCUICAlphaAdmissible.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv.

Section ConvD.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Fixpoint mvp_dbn (Γ : context) (B : term) {struct B} : option (term × term) :=
  match B with
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) =>
      match cb.(cst_body) with
      | Some b => if oki cb.(cst_universes) u then Some (subst_instance u b, subst_instance u cb.(cst_type)) else None
      | None => None
      end
    | _ => None
    end
  | tApp na sA sB A Bc f a =>
    match mvp_dbn Γ f with
    | Some (tLambda na' sA' sB' A' B' t, Tyf) =>
      if (na == na') && (sA == sA') && (sB == sB') && (A == A') && (Bc == B') &&
         (Tyf == tProd na sA sB A Bc) && mvp_check_app lk oki Γ a A
      then Some (t {0 := a}, Bc {0 := a}) else None
    | _ => None
    end
  | _ => None
  end.

(** Run 54: the stacked lift on the left against the single lift, where
    the inside of the left lift is a constant (possibly applied) that one
    [mvp_dbn] unfolding turns into the inside of the right lift, at the
    lift's source sort ([conv_Up] twice, then [conv_up_up]).  Needed on
    the real block where Rocq's kernel term carries [Sort.t] unfolded
    ([t_ Universe.t]) in one constructor argument type and folded in the
    index type ([mfixpoint Sort.t term]).  Explicit [if]s: the unfolding is
    computed only when the sorts match. *)
Definition mvp_ycv_upd (Γ : context) (Ty : term) (s s' s'' s1 s0 s3 : Sort.t) (A A' : term) : bool :=
  if (s1 == s') && (s0 == s) && (s3 == s'') && (tSort s'' == Ty) then
    match mvp_dbn Γ A with
    | Some (A1, TyA) =>
      if (A1 == A') && (TyA == tSort s) then
        mvp_upb s s' && mvp_upb s' s'' && mvp_check_app lk oki Γ A (tSort s)
      else false
    | None => false
    end
  else false.

(** The same, the stacked lift on the right (the expected side). *)
Definition mvp_ycv_updr (Γ : context) (Ty T B : term) : bool :=
  match T, B with
  | tUp s2 s3 A', tUp s1 s' (tUp s0 s0' A) => mvp_ycv_upd Γ Ty s0 s0' s' s1 s2 s3 A A'
  | _, _ => false
  end.

Fixpoint mvp_ycv (T : term) (Γ : context) (Ty B : term) {struct T} : bool :=
  if T == B then true else
  if mvp_xcv lk oki T Γ Ty B then true else
  if mvp_ycv_updr Γ Ty T B then true else
  match T, B with
  | tInd i u args, tInd i' u' args' =>
    (i == i') && (u == u') &&
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind) with
      | Some idecl =>
        oki mdecl.(ind_universes) u && (tSort (subst_instance_sort u idecl.(ind_sort)) == Ty) &&
        mvp_xconv_args (mvp_check_app lk oki Γ) (fun a ty a' => mvp_ycv a Γ ty a')
          args args' (List.rev (ind_telescope mdecl idecl u))
      | None => false
      end
    | _ => false
    end
  | tUp s1 s'' (tUp s s' A), tUp s0 s3 A' =>
    if (s1 == s') && (s0 == s) && (s3 == s'') && (A == A') &&
       mvp_upb s s' && mvp_upb s' s'' && mvp_check_app lk oki Γ A (tSort s) && (tSort s'' == Ty) then true
    else mvp_ycv_upd Γ Ty s s' s'' s1 s0 s3 A A'
  | tApp na sA sB A Bc f a, tApp na' sA' sB' A' Bc' f' a' =>
    (na == na') && (sA == sA') && (sB == sB') && (A == A') && (Bc == Bc') && (f == f') &&
    (relevance_of_sort sA == binder_relevance na) &&
    mvp_check_app lk oki Γ A (tSort sA) && mvp_check_app lk oki (Γ ,, vass na sA A) Bc (tSort sB) &&
    mvp_check_app lk oki Γ f (tProd na sA sB A Bc) && (Bc {0 := a} == Ty) && mvp_ycv a Γ A a'
  | _, _ => false
  end.

Definition mvp_cv_upind_r (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match T, B with
  | tInd i u' args', tInd i' u args =>
    (i == i') &&
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
      | Some idecl, Some v =>
        ind_movable i mdecl idecl && mvp_varb v u u' && forallb2 mvp_up_shapeb args args' &&
        (tSort s == tSort (subst_instance_sort u idecl.(ind_sort))) &&
        mvp_upb (subst_instance_sort u idecl.(ind_sort)) (subst_instance_sort u' idecl.(ind_sort)) &&
        mvp_check_app lk oki Γ T (tSort (subst_instance_sort u' idecl.(ind_sort)))
      | _, _ => false
      end
    | _ => false
    end
  | _, _ => false
  end.

Definition mvp_unshape (a a' : term) : term :=
  match a' with tUp _ _ b => if a == a' then a' else b | _ => a' end.

Definition mvp_cv_upv (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match T, B with
  | tInd i u args, tInd i' u' args' =>
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind) with
      | Some idecl =>
        let mid := tInd i u (map2 mvp_unshape args args') in
        if mvp_ycv T Γ (tSort (subst_instance_sort u idecl.(ind_sort))) mid then mvp_cv_upind lk oki Γ s mid B else false
      | None => false
      end
    | _ => false
    end
  | _, _ => false
  end.

(** Universe-instance change with both arguments lifted (run 45, step
    (d)): [tInd i u args] against [tInd i u' args'] where an argument is
    [tUp s s' A] on the left and [tUp s s3 A] on the right.  The left type
    is first moved to the middle type [tInd i u' (map2 mvp_reshape args
    args')] by [conv_up_Ind] ([mvp_cv_upind]: each differing argument is
    lifted once more, [tUp s' s3 (tUp s s' A)]), the middle type is typed
    by the checker, and the stacked lifts are collapsed by [mvp_ycv]
    ([conv_up_up]). *)
Definition mvp_reshape (a b : term) : term :=
  if a == b then a else match a, b with tUp s s' _, tUp _ s3 _ => tUp s' s3 a | _, _ => b end.

Definition mvp_cv_upw (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match T, B with
  | tInd i u args, tInd i' u' args' =>
    let mid := tInd i' u' (map2 mvp_reshape args args') in
    if mvp_cv_upind lk oki Γ s T mid then
      (if mvp_check_app lk oki Γ mid (tSort s) then mvp_ycv mid Γ (tSort s) B else false)
    else false
  | _, _ => false
  end.

Definition mvp_cv_d2s (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_ycv T Γ (tSort s) B then true else
  if mvp_cv_upind_r Γ s T B then true else
  if mvp_cv_upv Γ s T B then true else mvp_cv_upw Γ s T B.

(** One unfolding of the inferred type. *)
Definition mvp_cv_d2l (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_dbn Γ T with
  | Some (T1, tSort s0) => if mvp_cv_ext lk oki decls Γ s T1 B then true else mvp_cv_d2s Γ s T1 B
  | _ => false
  end.

(** One unfolding of the expected type, whose declared sort must be the
    comparison sort. *)
Definition mvp_cv_d2r (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_dbn Γ B with
  | Some (B1, tSort s0) =>
      if s0 == s then (if mvp_cv_ext lk oki decls Γ s T B1 then true else mvp_cv_d2s Γ s T B1) else false
  | _ => false
  end.

Definition mvp_cv_d2 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_ext lk oki decls Γ s T B then true else
  if mvp_cv_d2s Γ s T B then true else
  if mvp_cv_d2l decls Γ s T B then true else mvp_cv_d2r decls Γ s T B.

(** Run 46: an inferred type under outer lifts against a type that
    [mvp_cv_d2] relates to its inside (e.g. [tUp s s' c] for a constant [c]
    with body against the unfolded body).  The lifted type is typed by the
    checker, the term is lowered to the inside ([type_Lower],
    [mvp_up_lower]) and [mvp_cv_d2] concludes.  Read only through
    [mvp_late_cve] of NestedMvpTarget.v, behind the switch [mvp_ex]. *)
Definition mvp_cv_d2u (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_isup T then
    (if isSome (mvp_infer_app lk oki Γ T) then mvp_cv_d2 decls Γ s (mvp_up_strip T) B else false)
  else false.

(** Run 157: the same after one [mvp_dbn] unfolding of the inferred type,
    for a constant whose body is a lifted type.  In the real block the
    argument [Σ.1] of the 20th constructor ([type_Nat]) has inferred type
    [global_env_ext], whose body is [tUp _ _ (prod@{w} global_env
    universes_decl)], against the expected [prod@{u} (tUp _ _ global_env)
    (tUp _ _ universes_decl)] at the template instance of [fst]: delta,
    then [mvp_cv_d2u] (lowering, then [conv_up_Ind]).  [mvp_cv_d2u] is the
    case without unfolding. *)
Definition mvp_cv_d2ul (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_dbn Γ T with
  | Some (T1, tSort _) => mvp_cv_d2u decls Γ s T1 B
  | _ => false
  end.

(** ** Soundness *)
Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_dbn_app_step Γ na sA sB A Bc f a t : wf_local Σ Γ ->
  convSpec0 typing Σ Γ f (tLambda na sA sB A Bc t) (tProd na sA sB A Bc) ->
  Σ ;;; Γ |- tLambda na sA sB A Bc t : tProd na sA sB A Bc ->
  Σ ;;; Γ |- a : A ->
  convSpec0 typing Σ Γ (tApp na sA sB A Bc f a) (t {0 := a}) (Bc {0 := a}) × Σ ;;; Γ |- t {0 := a} : Bc {0 := a}.
Proof.
  intros hw c1 tl ta.
  destruct (PCUICAlphaAdmissible.inversion_tLambda tl) as (lA & tBc & tt).
  have tA : Σ ;;; Γ |- A : tSort sA.
  { destruct lA as [_ [sx [hty hs]]]. cbn in hs. destruct hs as [e _]. cbn in e. destruct e as [e _]. subst sx. exact hty. }
  have cf0 : convSpec0 typing Σ Γ (tApp na sA sB A Bc f a) (tApp na sA sB A Bc (tLambda na sA sB A Bc t) a) (Bc {0 := a}).
  { refine (conv_App typing Σ Γ na na _ _ a a A A Bc Bc sA sA sB sB _ _ _ _ _ lA
      (conv_Refl typing Σ Γ _ _ tA) (conv_Refl typing Σ _ _ _ tBc) c1 (conv_Refl typing Σ Γ _ _ ta)).
    - reflexivity.
    - reflexivity.
    - exact (typing_wf_sort wfΣ tA).
    - reflexivity.
    - exact (typing_wf_sort wfΣ tBc). }
  pose proof (conv_beta typing Σ Γ na A t a Bc sA sB na A Bc sA sB lA tBc tt ta tl) as cb0.
  split.
  - exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) cf0 cb0).
  - exact (substitution0 tt ta).
Qed.

Lemma mvp_dbn_sound B : forall Γ B' Ty, mvp_dbn Γ B = Some (B', Ty) -> wf_local Σ Γ -> wf_universes Σ B ->
  convSpec0 typing Σ Γ B B' Ty × Σ ;;; Γ |- B' : Ty.
Proof.
  induction B using term_forall_list_ind; intros Γ B' Ty; cbn [mvp_dbn]; try discriminate.
  - (* application *)
    destruct (mvp_dbn Γ B3) as [[L Tyf]|] eqn:hd; [|discriminate].
    destruct L as [| | | | | |na' sA' sB' A' B'0 t| | | | | | | | | | | | | ]; try discriminate.
    lazymatch goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
    intros [= <- <-] hw hu.
    move/andP: hc => [/andP [/andP [/andP [/andP [/andP [en esA] esB] eA] eB] eT] ha].
    apply eqb_eq in en. apply eqb_eq in esA. apply eqb_eq in esB. apply eqb_eq in eA. apply eqb_eq in eB.
    apply eqb_eq in eT. subst na' sA' sB' A' B'0 Tyf.
    cbn in hu. move/and5P: hu => [husA husB huA huB /andP [huf hua]].
    have ta := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ ha hw hua.
    destruct (IHB3 _ _ _ hd hw huf) as [c1 tl].
    exact (mvp_dbn_app_step Γ _ _ _ _ _ _ _ _ hw c1 tl ta).
  - (* constant *)
    destruct (lk s) as [[cb|]|] eqn:hl; try discriminate.
    destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
    destruct (oki _ _) eqn:ho; [|discriminate].
    intros [= <- <-] hw hu.
    have hd : declared_constant Σ s cb.
    { apply lookup_global_Some_if_In. have e := hlk s. rw /lookup_env in e. rw -e. exact hl. }
    have hc := hoki _ _ ho hu.
    have ht : Σ ;;; Γ |- tConst s u : (cst_type cb)@[u] by exact (type_Const _ _ _ _ _ hw hd hc).
    split; [exact (conv_delta typing Σ Γ s cb b hd u ht hb)|].
    exact (snd (conv_boundary_delta (wfΣ := wfΣ) hd ht hb)).
Qed.

Lemma mvp_gconv_args_sound (cvt : term -> context -> term -> term -> bool) Γ (hw : wf_local Σ Γ) args :
  All (fun a => forall Γ Ty B, cvt a Γ Ty B -> wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ B ->
        (a = B) + convSpec0 typing Σ Γ a B Ty) args ->
  forall args' Δ, mvp_xconv_args (mvp_check_app lk oki Γ) (fun a ty a' => cvt a Γ ty a') args args' Δ ->
  forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ args args' Δ.
Proof.
  intros X. induction X as [|a args ha _ IH]; intros args' Δ.
  - destruct args', Δ; cbn; try discriminate. intros. constructor.
  - destruct args' as [|a' args'], Δ as [|[na [b|] ty s] Δ]; cbn; try discriminate.
    move=> /andP [hc hr] /andP [hu hus] /andP [hu' hus'].
    constructor.
    + destruct (a == a') eqn:e.
      * apply eqb_eq in e. subst a'. apply conv_Refl.
        exact (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ a ty hc hw hu).
      * destruct (ha Γ ty a' hc hw hu hu') as [e'|c]; [|exact c].
        subst a'. rw eqb_refl in e. discriminate.
    + exact (IH _ _ hr hus hus').
Qed.

(** Run 54: soundness of the unfolding under a stacked lift. *)
Lemma mvp_ycv_upd_sound Γ Ty s0 s0' s' s1 s2 s3 A A' : mvp_ycv_upd Γ Ty s0 s0' s' s1 s2 s3 A A' ->
  wf_local Σ Γ -> wf_universes Σ (tUp s1 s' (tUp s0 s0' A)) ->
  convSpec0 typing Σ Γ (tUp s1 s' (tUp s0 s0' A)) (tUp s2 s3 A') Ty.
Proof.
  intros h hw hu. move: h.
  rw /mvp_ycv_upd.
  case: ifP => hs; [|discriminate].
  move/andP: hs => [/andP [/andP [e_0 e_1] e_2] eT].
  apply eqb_eq in e_0. apply eqb_eq in e_1. apply eqb_eq in e_2. apply eqb_eq in eT. subst s1 s2 s3.
  destruct (mvp_dbn Γ A) as [[A1 TyA]|] eqn:hd; [|discriminate].
  case: ifP => he; [|discriminate].
  move/andP: he => [eA eTy]. apply eqb_eq in eA. apply eqb_eq in eTy. subst A1 TyA.
  move=> /andP [/andP [hu1 hu2] hcA].
  cbn in hu. move/andP: hu => [/andP [hs hs'] /andP [/andP [hs0 hs0'] huA]].
  destruct (mvp_dbn_sound A Γ A' (tSort s0) hd hw huA) as [cA tA'].
  have ws0 : wf_sort Σ s0 by now apply/wf_sort_reflect.
  have ws0' : wf_sort Σ s0' by now apply/wf_sort_reflect.
  have ws' : wf_sort Σ s' by now apply/wf_sort_reflect.
  have l1 := mvp_up_sound_ext Σ hup _ _ hu1. have l2 := mvp_up_sound_ext Σ hup _ _ hu2.
  have c1 : convSpec0 typing Σ Γ (tUp s0 s0' A) (tUp s0 s0' A') (tSort s0').
  { refine (conv_Up typing Σ Γ A A' s0 s0' s0 s0' ws0 ws0' ws0 ws0' _ _ l1 l1 cA); reflexivity. }
  have c2 : convSpec0 typing Σ Γ (tUp s0' s' (tUp s0 s0' A)) (tUp s0' s' (tUp s0 s0' A')) (tSort s').
  { refine (conv_Up typing Σ Γ _ _ s0' s' s0' s' ws0' ws' ws0' ws' _ _ l2 l2 c1); reflexivity. }
  rw -eT.
  exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c2
    (conv_up_up typing Σ Γ A' s0 s0' s' tA' ws0' ws' l1 l2)).
Qed.

Lemma mvp_ycv_updr_sound Γ Ty T B : mvp_ycv_updr Γ Ty T B -> wf_local Σ Γ -> wf_universes Σ B ->
  convSpec0 typing Σ Γ T B Ty.
Proof.
  rw /mvp_ycv_updr.
  destruct T as [| | | |s2 s3 A'| | | | | | | | | | | | | | | ]; try discriminate.
  destruct B as [| | | |s1 s' B0| | | | | | | | | | | | | | | ]; try discriminate.
  destruct B0 as [| | | |s0 s0' A| | | | | | | | | | | | | | | ]; try discriminate.
  intros h hw hb. apply conv_Sym. exact (mvp_ycv_upd_sound Γ Ty _ _ _ _ _ _ A A' h hw hb).
Qed.

Theorem mvp_ycv_sound T : forall Γ Ty B, mvp_ycv T Γ Ty B -> wf_local Σ Γ ->
  wf_universes Σ T -> wf_universes Σ B -> (T = B) + convSpec0 typing Σ Γ T B Ty.
Proof.
  induction T using term_forall_list_ind; intros Γ Ty B; cbn [mvp_ycv];
    (destruct (_ == B) eqn:e0; [intros _ _ _ _; left; now apply eqb_eq in e0|]);
    (destruct (mvp_xcv lk oki _ Γ Ty B) eqn:ex;
      [intros _ hw hu hb; exact (mvp_xcv_sound lk oki Σ wfΣ hlk hoki _ Γ Ty B ex hw hu hb)|]);
    (destruct (mvp_ycv_updr Γ Ty _ B) eqn:er;
      [intros _ hw hu hb; right; exact (mvp_ycv_updr_sound Γ Ty _ B er hw hb)|]);
    intros h hw hu hb; move: h; try discriminate.
  - (* application with the same function, by [conv_App] *)
    destruct B as [| | | | | | | |na' sA' sB' A' Bc' f' a'| | | | | | | | | | | ]; try discriminate.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [en esA] esB] eA] eB] ef] erel] hcA] hcB] hcf] eT] hx].
    apply eqb_eq in en. apply eqb_eq in esA. apply eqb_eq in esB. apply eqb_eq in eA. apply eqb_eq in eB.
    apply eqb_eq in ef. apply eqb_eq in erel. apply eqb_eq in eT. subst na' sA' sB' A' Bc' f'.
    cbn in hu, hb. move/and5P: hu => [husA husB huA huB /andP [huf hua]]. move/and5P: hb => [_ _ _ _ /andP [_ hua']].
    have tA : Σ ;;; Γ |- T1 : tSort sA := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ T1 _ hcA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s n T1 sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact erel]. }
    have hw' : wf_local Σ (Γ ,, vass n sA T1) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have tB : Σ ;;; Γ ,, vass n sA T1 |- T2 : tSort sB
      := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ T2 _ hcB hw' huB.
    have tf : Σ ;;; Γ |- T3 : tProd n sA sB T1 T2.
    { refine (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ T3 _ hcf hw _).
      cbn. repeat (apply/andP; split); assumption. }
    destruct (IHT4 _ _ _ hx hw hua hua') as [e|ca]; [subst a'; rw eqb_refl in e0; discriminate|].
    right. rw -eT.
    refine (conv_App typing Σ Γ n n _ _ T4 a' T1 T1 T2 T2 sA sA sB sB _ _ _ _ _ lA
      (conv_Refl typing Σ Γ _ _ tA) (conv_Refl typing Σ _ _ _ tB) (conv_Refl typing Σ Γ _ _ tf) ca).
    + reflexivity.
    + reflexivity.
    + now apply/wf_sort_reflect.
    + reflexivity.
    + now apply/wf_sort_reflect.
  - (* inductive at one universe instance, by [conv_Ind] *)
    destruct B as [| | | | | | | | | |ind' u' args'| | | | | | | | | ]; try discriminate.
    move=> /andP [/andP [ei eu]]. apply eqb_eq in ei. apply eqb_eq in eu. subst ind' u'.
    destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
    move=> /andP [/andP [ho eT] hargs]. apply eqb_eq in eT.
    cbn in hu, hb. move/andP: hu => [hui hua]. move/andP: hb => [_ hua'].
    have decl : declared_inductive Σ i mdecl idecl.
    { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rw /lookup_env in e; rw -e; exact hl|exact hbd]. }
    have hc := hoki _ _ ho hui.
    right. rw -eT.
    refine (conv_Ind typing Σ Γ i u u args args' mdecl idecl hw decl hc hc _ _).
    + reflexivity.
    + exact (mvp_gconv_args_sound mvp_ycv Γ hw args X _ _ hargs hua hua').
  - (* stacked lift on the left, by [conv_up_up] *)
    destruct T as [| | | |s0 s0' A| | | | | | | | | | | | | | | ]; try discriminate.
    destruct B as [| | | |sb sb' A'| | | | | | | | | | | | | | | ]; try discriminate.
    lazymatch goal with |- context [if ?c then true else _] => destruct c eqn:hold end.
    2:{ (* run 54: one unfolding under the lift *)
      intros h. right. exact (mvp_ycv_upd_sound Γ Ty _ _ _ _ _ _ A A' h hw hu). }
    move: hold => /andP [/andP [/andP [/andP [/andP [/andP [/andP [e_0 e_1] e_2] e_3] hu1] hu2] hcA] eT] _.
    apply eqb_eq in e_0. apply eqb_eq in e_1. apply eqb_eq in e_2. apply eqb_eq in e_3. apply eqb_eq in eT.
    subst s sb sb' A'.
    cbn in hu. move/andP: hu => [/andP [hs hs'] /andP [/andP [hs0 _] huA]].
    have tA : Σ ;;; Γ |- A : tSort s0 := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ A _ hcA hw huA.
    right. rw -eT.
    refine (conv_up_up typing Σ Γ A s0 s0' s' tA _ _ (mvp_up_sound_ext Σ hup _ _ hu1) (mvp_up_sound_ext Σ hup _ _ hu2)).
    + now apply/wf_sort_reflect.
    + now apply/wf_sort_reflect.
Qed.

Lemma mvp_cv_upind_r_sound : mvp_cv_sound Σ mvp_cv_upind_r.
Proof.
  intros Γ s T B. rw /mvp_cv_upind_r.
  move=> h hw t t0 tB.
  destruct T as [| | | | | | | | | |i u' args'| | | | | | | | | ]; try discriminate.
  destruct B as [| | | | | | | | | |i' u args| | | | | | | | | ]; try discriminate.
  move/andP: h => [ei h]. apply eqb_eq in ei. subst i'.
  destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  move/andP: h => [/andP [/andP [/andP [/andP [hmov hv] hsh] es] hup1] hc].
  apply eqb_eq in es. injection es as es. subst s.
  have decl : declared_inductive Σ i mdecl idecl.
  { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rw /lookup_env in e; rw -e; exact hl|exact hbd]. }
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc hw hu0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tT) as [m1 [i1 [_ [hd1 [hc1 hinst1]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  destruct (PCUICAlphaAdmissible.inversion_tInd tB) as [m2 [i2 [_ [hd2 [hc2 hinst2]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  pose proof (typing_wf_sort wfΣ tT) as hws.
  pose proof (mvp_up_sound_ext Σ hup _ _ hup1) as hle.
  have cu : convSpec0 typing Σ Γ (tUp (subst_instance_sort u (ind_sort idecl)) (subst_instance_sort u' (ind_sort idecl)) (tInd i u args))
      (tInd i u' args') (tSort (subst_instance_sort u' (ind_sort idecl))).
  { refine (conv_up_Ind typing Σ Γ i u u' args args' mdecl idecl v _ hw decl ev hmov hc2 hc1
      (mvp_varb_sound Σ v u u' hv) hinst2 hinst1 (mvp_up_shapeb_sound args args' hsh) hws hle _).
    reflexivity. }
  refine (type_Lower _ _ _ _ _ _ _ tB hws hle).
  exact (type_Conv _ _ _ _ _ _ t0 (type_Up _ _ _ _ _ tB hws hle) (conv_Sym typing Σ Γ _ _ _ cu)).
Qed.

Lemma mvp_unshape_wf args : forall args', forallb (wf_universes Σ) args' ->
  forallb (wf_universes Σ) (map2 mvp_unshape args args').
Proof.
  induction args as [|a args IH]; intros [|a' args']; cbn; try reflexivity.
  move/andP => [h hs]. apply/andP; split; [|exact (IH _ hs)].
  rw /mvp_unshape. destruct a'; try exact h.
  destruct (a == _); [exact h|]. cbn in h. move/andP: h => [_ h]. exact h.
Qed.

Lemma mvp_cv_upv_sound : mvp_cv_sound Σ mvp_cv_upv.
Proof.
  intros Γ s T B. rw /mvp_cv_upv.
  move=> h hw t t0 tB.
  destruct T as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
  destruct B as [| | | | | | | | | |i' u' args'| | | | | | | | | ]; try discriminate.
  destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
  cbv zeta in h.
  destruct (mvp_ycv _ Γ _ _) eqn:hy; [|discriminate].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [hub _].
  have hum : wf_universes Σ (tInd i u (map2 mvp_unshape args args')).
  { cbn in hu0, hub |- *. move/andP: hu0 => [hui _]. move/andP: hub => [_ hua']. rw hui. exact (mvp_unshape_wf args args' hua'). }
  refine (mvp_cv_upind_sound lk oki Σ wfΣ hlk hoki Γ s _ _ h hw t _ tB).
  destruct (mvp_ycv_sound _ Γ _ _ hy hw hu0 hum) as [e|c]; [rw -e; exact t0|].
  (* the middle type is typed by the check inside [mvp_cv_upind] *)
  move: h. rw /mvp_cv_upind. move=> /andP [_ h].
  move/andP: h => [ei h].
  rw hl hbd in h.
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  move/andP: h => [_ hc].
  have tm := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc hw hum.
  exact (type_Conv _ _ _ _ _ _ t0 tm c).
Qed.

Lemma mvp_reshape_wf args : forall args', forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  forallb (wf_universes Σ) (map2 mvp_reshape args args').
Proof.
  induction args as [|a args IH]; intros [|a' args']; cbn; try (intros; reflexivity).
  move=> /andP [h hs] /andP [h' hs']. apply/andP; split; [|exact (IH _ hs hs')].
  rw /mvp_reshape. destruct (a == a'); [exact h|].
  destruct a; try exact h'. destruct a'; try exact h'.
  cbn in h, h' |- *.
  move/andP: h => [/andP [h1 h2] h3]. move/andP: h' => [/andP [h4 h5] h6].
  rw h1 h2 h3 h5. reflexivity.
Qed.

Lemma mvp_cv_upw_sound : mvp_cv_sound Σ mvp_cv_upw.
Proof.
  intros Γ s T B. rw /mvp_cv_upw.
  move=> h hw t t0 tB.
  destruct T as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
  destruct B as [| | | | | | | | | |i' u' args'| | | | | | | | | ]; try discriminate.
  cbv zeta in h.
  destruct (mvp_cv_upind lk oki Γ s _ _) eqn:hi; [|discriminate].
  destruct (mvp_check_app lk oki Γ _ (tSort s)) eqn:hc; [|discriminate].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [hub _].
  have hum : wf_universes Σ (tInd i' u' (map2 mvp_reshape args args')).
  { cbn in hu0, hub |- *. move/andP: hu0 => [_ hua]. move/andP: hub => [hui hua']. rw hui.
    exact (mvp_reshape_wf args args' hua hua'). }
  have tm := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc hw hum.
  have t1 : Σ ;;; Γ |- t : tInd i' u' (map2 mvp_reshape args args').
  { refine (mvp_cv_upind_sound lk oki Σ wfΣ hlk hoki Γ s _ _ hi hw t t0 tm). }
  destruct (mvp_ycv_sound _ Γ _ _ h hw hum hub) as [e|c]; [rw -e; exact t1|].
  exact (type_Conv _ _ _ _ _ _ t1 tB c).
Qed.

Lemma mvp_cv_d2s_sound : mvp_cv_sound Σ mvp_cv_d2s.
Proof.
  intros Γ s T B. rw /mvp_cv_d2s.
  destruct (mvp_ycv T Γ (tSort s) B) eqn:hy.
  { intros _ hw t t0 tB.
    pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
    pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [hub _].
    destruct (mvp_ycv_sound _ Γ _ _ hy hw hu0 hub) as [e|c]; [rw -e; exact t0|].
    exact (type_Conv _ _ _ _ _ _ t0 tB c). }
  destruct (mvp_cv_upind_r Γ s T B) eqn:hr.
  { intros _. exact (mvp_cv_upind_r_sound Γ s T B hr). }
  destruct (mvp_cv_upv Γ s T B) eqn:hv.
  { intros _. exact (mvp_cv_upv_sound Γ s T B hv). }
  exact (mvp_cv_upw_sound Γ s T B).
Qed.

Lemma mvp_cv_d2l_sound decls : mvp_cv_sound Σ (mvp_cv_d2l decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d2l.
  destruct (mvp_dbn Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
  destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
  intros h hw t t0 tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  destruct (mvp_dbn_sound T Γ _ _ hd hw hu0) as [c1 t1].
  have t0' : Σ ;;; Γ |- t : T1 := type_Conv _ _ _ _ _ _ t0 t1 c1.
  destruct (mvp_cv_ext lk oki decls Γ s T1 B) eqn:he1.
  - exact (mvp_cv_ext_sound lk oki Σ wfΣ hlk hoki decls Γ s T1 B he1 hw t t0' tB).
  - exact (mvp_cv_d2s_sound Γ s T1 B h hw t t0' tB).
Qed.

Lemma mvp_cv_d2r_sound decls : mvp_cv_sound Σ (mvp_cv_d2r decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d2r.
  destruct (mvp_dbn Γ B) as [[B1 Ty1]|] eqn:hd; [|discriminate].
  destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
  destruct (s0 == s) eqn:es; [|discriminate]. apply eqb_eq in es. subst s0.
  intros h hw t t0 tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ tB)) as [hub _].
  destruct (mvp_dbn_sound B Γ _ _ hd hw hub) as [c1 t1].
  have t0' : Σ ;;; Γ |- t : B1.
  { destruct (mvp_cv_ext lk oki decls Γ s T B1) eqn:he1.
    - exact (mvp_cv_ext_sound lk oki Σ wfΣ hlk hoki decls Γ s T B1 he1 hw t t0 t1).
    - exact (mvp_cv_d2s_sound Γ s T B1 h hw t t0 t1). }
  exact (type_Conv _ _ _ _ _ _ t0' tB (conv_Sym typing Σ Γ _ _ _ c1)).
Qed.

Theorem mvp_cv_d2_sound decls : mvp_cv_sound Σ (mvp_cv_d2 decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d2.
  destruct (mvp_cv_ext lk oki decls Γ s T B) eqn:he.
  { intros _. exact (mvp_cv_ext_sound lk oki Σ wfΣ hlk hoki decls Γ s T B he). }
  destruct (mvp_cv_d2s Γ s T B) eqn:hs.
  { intros _. exact (mvp_cv_d2s_sound Γ s T B hs). }
  destruct (mvp_cv_d2l decls Γ s T B) eqn:hl.
  { intros _. exact (mvp_cv_d2l_sound decls Γ s T B hl). }
  exact (mvp_cv_d2r_sound decls Γ s T B).
Qed.

Lemma mvp_cv_d2u_sound decls : mvp_cv_sound Σ (mvp_cv_d2u decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d2u.
  destruct (mvp_isup T); [|discriminate].
  destruct (mvp_infer_app lk oki Γ T) as [S|] eqn:hT; [|discriminate]. cbn [isSome].
  intros h hw t t0 tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT : Σ ;;; Γ |- T : S := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hT hw hu0.
  exact (mvp_cv_d2_sound decls Γ s _ B h hw t (mvp_up_lower Σ Γ t T _ tT t0) tB).
Qed.

Lemma mvp_cv_d2ul_sound decls : mvp_cv_sound Σ (mvp_cv_d2ul decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d2ul.
  destruct (mvp_dbn Γ T) as [[T1 Ty1]|] eqn:hd; [|discriminate].
  destruct Ty1 as [| | |s0| | | | | | | | | | | | | | | | ]; try discriminate.
  intros h hw t t0 tB.
  pose proof (andb_prop _ _ (typing_wf_universes wfΣ t0)) as [_ hu0].
  destruct (mvp_dbn_sound T Γ _ _ hd hw hu0) as [c1 t1].
  exact (mvp_cv_d2u_sound decls Γ s T1 B h hw t (type_Conv _ _ _ _ _ _ t0 t1 c1) tB).
Qed.

End Sound.
End ConvD.
