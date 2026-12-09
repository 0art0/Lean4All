(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Typing.PCUICClosedTyp.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWeakeningEnv.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.PCUICWfUniverses.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.NestedMvpConvD.
(** * Run 105: congruence through products and lifts, δ under a lift

    The trace checker of [NestedMvpConv] ([mvp_conv_trb]) has δ steps at the
    root and congruences for inductives and applications.  This file has a
    second trace language [mvp_zstep] with four more steps:

    - [zs_delta_ul]: the root is a lift [tUp s s' X] whose inside [X] is a
      constant with body of declared type [tSort s]; it is unfolded under
      the lift ([conv_delta] under [conv_Up], then [conv_Trans]);
    - [zs_prod]: congruence of two products with the same annotations
      ([conv_Prod]);
    - [zs_up]: congruence of two lifts with the same sorts ([conv_Up]);
    - [zs_upind]: a lift of an inductive of a block with a variance against
      the inductive at another instance with arguments of [up_shape]
      ([conv_up_Ind]), both nodes typed by [mvp_check_app].

    As in [NestedMvpConv], the checker [mvp_zcv] is structural on the trace
    and its soundness ([mvp_zcv_sound]) gives the typed conversion; the
    traces are computed by an untrusted generator ([mvp_zgen], structural on
    the declaration list then on the term, as [mvp_cong_gen]).

    [mvp_cv_d3] is the oracle [mvp_cv_d2] of [NestedMvpConvD] extended by
    this checker, by [mvp_cv_d2u] (lowering of the inferred type under its
    outer lifts) and by the checker after the same lowering.  It is sound in
    the form [mvp_cv_sound] ([mvp_cv_d3_sound]).  No fuel. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaCase PCUICAlphaAdmissible.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD.
Set Default Goal Selector "!".

Inductive mvp_zstep : Set :=
| zs_delta_l | zs_delta_r | zs_delta_ul
| zs_ind (trs : list (list mvp_zstep))
| zs_app (trA trB trf tra : list mvp_zstep)
| zs_prod (trA trB : list mvp_zstep)
| zs_up (tr : list mvp_zstep)
| zs_upind
| zs_sort.

Definition mvp_ztrace := list mvp_zstep.

Lemma mvp_ztrace_rect (P : mvp_ztrace -> Type)
  (hnil : P [])
  (hl : forall tr, P tr -> P (zs_delta_l :: tr))
  (hr : forall tr, P tr -> P (zs_delta_r :: tr))
  (hul : forall tr, P tr -> P (zs_delta_ul :: tr))
  (hind : forall trs tr, All P trs -> P tr -> P (zs_ind trs :: tr))
  (happ : forall trA trB trf tra tr, P trA -> P trB -> P trf -> P tra -> P tr -> P (zs_app trA trB trf tra :: tr))
  (hprod : forall trA trB tr, P trA -> P trB -> P tr -> P (zs_prod trA trB :: tr))
  (hup : forall tr0 tr, P tr0 -> P tr -> P (zs_up tr0 :: tr))
  (hupi : forall tr, P tr -> P (zs_upind :: tr))
  (hsort : forall tr, P tr -> P (zs_sort :: tr)) :
  forall tr, P tr.
Proof.
  assert (hs : forall s tr, P tr -> P (s :: tr)).
  { fix recs 1. intros s. destruct s as [| | |trs|trA trB trf tra|trA trB|tr0| |]; intros tr ptr.
    - now apply hl.
    - now apply hr.
    - now apply hul.
    - refine (hind trs tr _ ptr). revert trs. fix go 1. intros [|t trs]; constructor; [|apply go].
      revert t. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
    - refine (happ trA trB trf tra tr _ _ _ _ ptr).
      + revert trA. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
      + revert trB. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
      + revert trf. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
      + revert tra. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
    - refine (hprod trA trB tr _ _ ptr).
      + revert trA. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
      + revert trB. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
    - refine (hup tr0 tr _ ptr).
      revert tr0. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
    - now apply hupi.
    - now apply hsort. }
  intros tr. induction tr as [|s tr IH]; [exact hnil|]. now apply hs.
Defined.

(** ** The untrusted generator *)
Fixpoint mvp_zgen_right (k : term -> mvp_ztrace) (dB : global_declarations) (B : term) {struct dB} : mvp_ztrace :=
  match B with
  | tConst c u =>
    match dB with
    | [] => k B
    | (kn, d) :: rest =>
      match d with
      | ConstantDecl cb =>
        if c == kn then
          match cb.(cst_body) with
          | Some b => zs_delta_r :: mvp_zgen_right k rest (subst_instance u b)
          | None => k B
          end
        else mvp_zgen_right k rest B
      | InductiveDecl _ => mvp_zgen_right k rest B
      end
    end
  | _ => k B
  end.

Fixpoint mvp_zgen (all dT : global_declarations) {struct dT} : term -> term -> mvp_ztrace :=
  fix genT (T : term) {struct T} : term -> mvp_ztrace := fun B =>
    if T == B then [] else
    let cong :=
      mvp_zgen_right (fun B' =>
        if T == B' then [] else
        match T, B' with
        | tInd _ _ args, tInd _ _ args' =>
          [zs_ind ((fix go (l l' : list term) {struct l} : list mvp_ztrace :=
                      match l, l' with
                      | a :: l, a' :: l' => genT a a' :: go l l'
                      | _, _ => []
                      end) args args')]
        | tApp _ _ _ A Bc f a, tApp _ _ _ A' Bc' f' a' =>
          [zs_app (genT A A') (genT Bc Bc') (genT f f') (genT a a')]
        | tProd _ _ _ A C, tProd _ _ _ A' C' => [zs_prod (genT A A') (genT C C')]
        | tUp _ _ (tInd _ _ _), tInd _ _ _ => [zs_upind]
        | tUp _ _ A, tUp _ _ A' => [zs_up (genT A A')]
        | tSort _, tSort _ => [zs_sort]
        | _, _ => []
        end) all B in
    match T with
    | tConst c u =>
      match dT with
      | [] => cong
      | (kn, d) :: rest =>
        match d with
        | ConstantDecl cb =>
          if c == kn then
            match cb.(cst_body) with
            | Some b => zs_delta_l :: mvp_zgen all rest (subst_instance u b) B
            | None => cong
            end
          else mvp_zgen all rest T B
        | InductiveDecl _ => mvp_zgen all rest T B
        end
      end
    | tUp s s' (tConst c u) =>
      match B with
      | tUp _ _ _ => cong
      | _ =>
        match dT with
        | [] => cong
        | (kn, d) :: rest =>
          match d with
          | ConstantDecl cb =>
            if c == kn then
              match cb.(cst_body) with
              | Some b => zs_delta_ul :: mvp_zgen all rest (tUp s s' (subst_instance u b)) B
              | None => cong
              end
            else mvp_zgen all rest T B
          | InductiveDecl _ => mvp_zgen all rest T B
          end
        end
      end
    | _ => cong
    end.

(** ** The checker *)
Section ZConvArgs.
Context (chk : term -> term -> bool) (cvt : mvp_ztrace -> term -> term -> term -> bool).
Fixpoint mvp_zconv_args (trs : list mvp_ztrace) (args args' : list term) (Δ : context) {struct trs} : bool :=
  match trs, args, args', Δ with
  | [], [], [], [] => true
  | tr :: trs, a :: args, a' :: args', d :: Δ =>
    match d.(decl_body) with
    | None =>
      (if a == a' then chk a d.(decl_type) else cvt tr d.(decl_type) a a') &&
      mvp_zconv_args trs args args' (subst_telescope [a] 0 Δ)
    | Some _ => false
    end
  | _, _, _, _ => false
  end.
End ZConvArgs.

Section ZConv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Section ZWalk.
Context (stepb : mvp_zstep -> context -> term -> term -> term -> bool).
Fixpoint mvp_zcv_gen (tr : mvp_ztrace) (Γ : context) (Ty T B : term) {struct tr} : bool :=
  match tr with
  | [] => T == B
  | zs_delta_l :: tr => match mvp_delta_head lk oki Ty T with Some T' => mvp_zcv_gen tr Γ Ty T' B | None => false end
  | zs_delta_r :: tr => match mvp_delta_head lk oki Ty B with Some B' => mvp_zcv_gen tr Γ Ty T B' | None => false end
  | zs_delta_ul :: tr =>
    match T with
    | tUp s s' X =>
      mvp_upb s s' && (tSort s' == Ty) &&
      match mvp_delta_head lk oki (tSort s) X with Some X' => mvp_zcv_gen tr Γ Ty (tUp s s' X') B | None => false end
    | _ => false
    end
  | s :: tr => is_nil tr && stepb s Γ Ty T B
  end.
End ZWalk.

(** Two sorts the oracle bounds both ways (equal under the constraints by
    antisymmetry), or syntactically equal. *)
Definition mvp_eqsb (s s' : sort) : bool := (s == s') || (mvp_upb s s' && mvp_upb s' s).

Fixpoint mvp_zstepb (st : mvp_zstep) (Γ : context) (Ty T B : term) {struct st} : bool :=
  match st with
  | zs_delta_l | zs_delta_r | zs_delta_ul => false
  | zs_ind trs =>
    match T, B with
    | tInd i u args, tInd i' u' args' =>
      (i == i') && (u == u') &&
      match lk i.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) i.(inductive_ind) with
        | Some idecl =>
          oki mdecl.(ind_universes) u && (tSort (subst_instance_sort u idecl.(ind_sort)) == Ty) &&
          mvp_zconv_args (mvp_check_app lk oki Γ) (fun tr => mvp_zcv_gen mvp_zstepb tr Γ)
            trs args args' (List.rev (ind_telescope mdecl idecl u))
        | None => false
        end
      | _ => false
      end
    | _, _ => false
    end
  | zs_app trA trB trf tra =>
    match T, B with
    | tApp na sA sB A Bc f a, tApp na' sA' sB' A' Bc' f' a' =>
      let Γ' := Γ ,, vass na sA A in
      (na == na') && (sA == sA') && (sB == sB') &&
      (relevance_of_sort sA == binder_relevance na) &&
      mvp_check_app lk oki Γ A (tSort sA) &&
      (if A == A' then true else mvp_zcv_gen mvp_zstepb trA Γ (tSort sA) A A') &&
      (if Bc == Bc' then mvp_check_app lk oki Γ' Bc (tSort sB)
       else mvp_zcv_gen mvp_zstepb trB Γ' (tSort sB) Bc Bc') &&
      (if f == f' then mvp_check_app lk oki Γ f (tProd na sA sB A Bc)
       else mvp_zcv_gen mvp_zstepb trf Γ (tProd na sA sB A Bc) f f') &&
      (if a == a' then mvp_check_app lk oki Γ a A else mvp_zcv_gen mvp_zstepb tra Γ A a a') &&
      (Bc {0 := a} == Ty)
    | _, _ => false
    end
  | zs_prod trA trB =>
    match T, B with
    | tProd na s1 s2 A C, tProd na' s1' s2' A' C' =>
      let Γ' := Γ ,, vass na s1 A in
      (binder_relevance na == binder_relevance na') && mvp_eqsb s1 s1' && mvp_eqsb s2 s2' &&
      (relevance_of_sort s1 == binder_relevance na) &&
      mvp_check_app lk oki Γ A (tSort s1) &&
      (if A == A' then true else mvp_zcv_gen mvp_zstepb trA Γ (tSort s1) A A') &&
      (if C == C' then mvp_check_app lk oki Γ' C (tSort s2)
       else mvp_zcv_gen mvp_zstepb trB Γ' (tSort s2) C C') &&
      (tSort (Sort.sort_of_product s1 s2) == Ty)
    | _, _ => false
    end
  | zs_up tr =>
    match T, B with
    | tUp s s' A, tUp t t' A' =>
      (s == t) && (s' == t') && mvp_upb s s' && (tSort s' == Ty) &&
      (if A == A' then mvp_check_app lk oki Γ A (tSort s) else mvp_zcv_gen mvp_zstepb tr Γ (tSort s) A A')
    | _, _ => false
    end
  | zs_sort =>
    match T, B with
    | tSort s, tSort s' => mvp_upb s s' && mvp_upb s' s && (tSort (Sort.super s) == Ty)
    | _, _ => false
    end
  | zs_upind =>
    match T, B with
    | tUp s s' (tInd i u args as X), tInd i' u' args' =>
      (i == i') &&
      match lk i.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
        | Some idecl, Some v =>
          ind_movable i mdecl idecl && mvp_varb v u u' && forallb2 mvp_up_shapeb args args' &&
          (s == subst_instance_sort u idecl.(ind_sort)) && (s' == subst_instance_sort u' idecl.(ind_sort)) &&
          (tSort s' == Ty) && mvp_upb s s' &&
          mvp_check_app lk oki Γ X (tSort s) && mvp_check_app lk oki Γ B (tSort s')
        | _, _ => false
        end
      | _ => false
      end
    | _, _ => false
    end
  end.

Definition mvp_zcv (tr : mvp_ztrace) (Γ : context) (Ty T B : term) : bool :=
  mvp_zcv_gen mvp_zstepb tr Γ Ty T B.

Definition mvp_cv_z (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_zcv (mvp_zgen decls decls T B) Γ (tSort s) T B.

(** The lowered variant: the inferred type under outer lifts, typed by the
    checker, is lowered to its inside before the trace is checked. *)
Definition mvp_cv_zu (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_isup T then
    (if isSome (mvp_infer_app lk oki Γ T) then mvp_cv_z decls Γ s (mvp_up_strip T) B else false)
  else false.

Definition mvp_cv_d3 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d2 lk oki decls Γ s T B then true else
  if mvp_cv_z decls Γ s T B then true else
  if mvp_cv_d2u lk oki decls Γ s T B then true else mvp_cv_zu decls Γ s T B.

End ZConv.

(** ** Soundness *)
Section ZSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Definition mvp_zcv_ok (tr : mvp_ztrace) : Type :=
  forall Γ Ty T B, mvp_zcv lk oki tr Γ Ty T B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
  (T = B) + convSpec0 typing Σ Γ T B Ty.

Lemma mvp_zsub_sound Γ tr ty a a' (IH : mvp_zcv_ok tr) :
  (if a == a' then mvp_check_app lk oki Γ a ty else mvp_zcv lk oki tr Γ ty a a') ->
  wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ a' -> convSpec0 typing Σ Γ a a' ty.
Proof.
  destruct (a == a') eqn:e.
  - apply eqb_eq in e. subst a'. intros hc hw hu _. apply conv_Refl.
    exact (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ a ty hc hw hu).
  - intros hc hw hu hu'. destruct (IH Γ ty a a' hc hw hu hu') as [e'|c]; [|exact c].
    subst a'. rw eqb_refl in e. discriminate.
Qed.

Lemma mvp_zsub_sound' Γ tr ty a a' (IH : mvp_zcv_ok tr) :
  Σ ;;; Γ |- a : ty ->
  (if a == a' then true else mvp_zcv lk oki tr Γ ty a a') ->
  wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ a' -> convSpec0 typing Σ Γ a a' ty.
Proof.
  intros ta. destruct (a == a') eqn:e.
  - apply eqb_eq in e. subst a'. intros _ _ _ _. exact (conv_Refl typing Σ Γ _ _ ta).
  - intros hc hw hu hu'. destruct (IH Γ ty a a' hc hw hu hu') as [e'|c]; [|exact c].
    subst a'. rw eqb_refl in e. discriminate.
Qed.

Lemma mvp_zargs_sound Γ (hw : wf_local Σ Γ) trs :
  All mvp_zcv_ok trs ->
  forall args args' Δ, mvp_zconv_args (mvp_check_app lk oki Γ) (fun tr => mvp_zcv lk oki tr Γ) trs args args' Δ ->
  forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ args args' Δ.
Proof.
  intros X. induction X as [|tr trs htr _ IH]; intros args args' Δ.
  - destruct args, args', Δ; cbn; try discriminate. intros. constructor.
  - destruct args as [|a args], args' as [|a' args'], Δ as [|[na [b|] ty s] Δ]; cbn; try discriminate.
    move=> /andP [hc hr] /andP [hu hus] /andP [hu' hus'].
    constructor.
    + exact (mvp_zsub_sound Γ tr ty a a' htr hc hw hu hu').
    + exact (IH _ _ _ hr hus hus').
Qed.

Lemma mvp_declared_ind_of i mdecl idecl :
  lk (inductive_mind i) = Some (InductiveDecl mdecl) -> nth_error (ind_bodies mdecl) (inductive_ind i) = Some idecl ->
  declared_inductive Σ i mdecl idecl.
Proof.
  intros hl hb.
  split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rw /lookup_env in e; rw -e; exact hl|exact hb].
Qed.

Lemma mvp_eqsb_sound s s' : mvp_eqsb s s' -> eq_sort Σ s s'.
Proof.
  rw /mvp_eqsb. move=> /orP [e|/andP [h1 h2]].
  - apply eqb_eq in e. subst s'. reflexivity.
  - apply leq_sort_antisym; [exact (mvp_up_sound_ext Σ hup _ _ h1)|exact (mvp_up_sound_ext Σ hup _ _ h2)].
Qed.

Theorem mvp_zcv_sound tr : mvp_zcv_ok tr.
Proof.
  induction tr as [|tr IH|tr IH|tr IH|trs tr IHs _|trA trB trf tra tr IHA IHB IHf IHa _|trA trB tr IHA IHB _|tr0 tr IH0 _|tr _|tr _]
    using mvp_ztrace_rect; intros Γ Ty T B.
  - cbn. intros e _ _ _. left. now apply eqb_eq in e.
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct (mvp_delta_head lk oki Ty T) as [T'|] eqn:hT; [|discriminate]. intros h hw hu hb.
    destruct (mvp_delta_head_sound lk oki Σ wfΣ hlk hoki Γ Ty T T' hT hw hu) as [c1 hu'].
    destruct (IH Γ Ty T' B h hw hu' hb) as [<-|c2]; right; [exact c1|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c1 c2).
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct (mvp_delta_head lk oki Ty B) as [B'|] eqn:hB; [|discriminate]. intros h hw hu hb.
    destruct (mvp_delta_head_sound lk oki Σ wfΣ hlk hoki Γ Ty B B' hB hw hb) as [c1 hb'].
    have c1' := conv_Sym typing Σ Γ _ _ _ c1.
    destruct (IH Γ Ty T B' h hw hu hb') as [->|c2]; right; [exact c1'|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c2 c1').
  - rw /mvp_zcv. cbn [mvp_zcv_gen].
    destruct T as [| | | |s s' X| | | | | | | | | | | | | | | ]; try discriminate.
    move=> /andP [/andP [hupb eT] h]. apply eqb_eq in eT.
    destruct (mvp_delta_head lk oki (tSort s) X) as [X'|] eqn:hX; [|discriminate]. intros hw hu hb.
    cbn in hu. move/andP: hu => [/andP [hus hus'] huX].
    destruct (mvp_delta_head_sound lk oki Σ wfΣ hlk hoki Γ _ X X' hX hw huX) as [c1 huX'].
    have hws : wf_sort Σ s by apply/wf_sort_reflect.
    have hws' : wf_sort Σ s' by apply/wf_sort_reflect.
    have hle := mvp_up_sound_ext Σ hup _ _ hupb.
    have c1u : convSpec0 typing Σ Γ (tUp s s' X) (tUp s s' X') Ty.
    { rw -eT. refine (conv_Up typing Σ Γ X X' s s' s s' hws hws' hws hws' _ _ hle hle c1); reflexivity. }
    have hu' : wf_universes Σ (tUp s s' X') by (rw /wf_universes; cbn; rw hus hus'; exact huX').
    destruct (IH Γ Ty _ B h hw hu' hb) as [<-|c2]; right; [exact c1u|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c1u c2).
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_zstepb].
    destruct T as [| | | | | | | | | |ind u args| | | | | | | | | ]; try discriminate.
    destruct B as [| | | | | | | | | |ind' u' args'| | | | | | | | | ]; try discriminate.
    move=> /andP [/andP [ei eu]]. apply eqb_eq in ei. apply eqb_eq in eu. subst ind' u'.
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    move=> /andP [/andP [ho eT] hargs] hw hu hu'. apply eqb_eq in eT.
    cbn in hu, hu'. move/andP: hu => [hui hua]. move/andP: hu' => [_ hua'].
    have decl := mvp_declared_ind_of _ _ _ hl hb.
    have hc := hoki _ _ ho hui.
    right. rw -eT.
    refine (conv_Ind typing Σ Γ ind u u args args' mdecl idecl hw decl hc hc _ _).
    + reflexivity.
    + exact (mvp_zargs_sound Γ hw trs IHs _ _ _ hargs hua hua').
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_zstepb].
    destruct T as [| | | | | | | |na sA sB A Bc f a| | | | | | | | | | | ]; try discriminate.
    destruct B as [| | | | | | | |na' sA' sB' A' Bc' f' a'| | | | | | | | | | | ]; try discriminate.
    cbv zeta.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [en esA] esB] er] hcA] hA] hB] hf] ha] eT] hw hu hu'.
    apply eqb_eq in en. apply eqb_eq in esA. apply eqb_eq in esB. apply eqb_eq in er. apply eqb_eq in eT.
    subst na' sA' sB'.
    cbn in hu, hu'. move/and5P: hu => [husA husB huA huB /andP [huf hua]].
    move/and5P: hu' => [_ _ huA' huB' /andP [huf' hua']].
    have tA : Σ ;;; Γ |- A : tSort sA := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ A _ hcA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have hw' : wf_local Σ (Γ ,, vass na sA A) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have cA := mvp_zsub_sound' _ trA _ A A' IHA tA hA hw huA huA'.
    have cB := mvp_zsub_sound _ trB _ Bc Bc' IHB hB hw' huB huB'.
    have cf0 := mvp_zsub_sound _ trf _ f f' IHf hf hw huf huf'.
    have ca := mvp_zsub_sound _ tra _ a a' IHa ha hw hua hua'.
    right. rw -eT.
    refine (conv_App typing Σ Γ na na f f' a a' A A' Bc Bc' sA sA sB sB _ _ _ _ _ lA cA cB cf0 ca).
    + reflexivity.
    + reflexivity.
    + now apply/wf_sort_reflect.
    + reflexivity.
    + now apply/wf_sort_reflect.
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_zstepb].
    destruct T as [| | | | |na s1 s2 A C| | | | | | | | | | | | | | ]; try discriminate.
    destruct B as [| | | | |na' s1' s2' A' C'| | | | | | | | | | | | | | ]; try discriminate.
    cbv zeta.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [en es1] es2] er] hcA] hA] hC] eT] hw hu hu'.
    apply eqb_eq in en. apply mvp_eqsb_sound in es1. apply mvp_eqsb_sound in es2. apply eqb_eq in er. apply eqb_eq in eT.
    cbn in hu, hu'. move/and4P: hu => [hus1 hus2 huA huC].
    move/and4P: hu' => [hus1' hus2' huA' huC'].
    have tA : Σ ;;; Γ |- A : tSort s1 := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ A _ hcA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A s1).
    { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have hw' : wf_local Σ (Γ ,, vass na s1 A) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have cA := mvp_zsub_sound' _ trA _ A A' IHA tA hA hw huA huA'.
    have cC := mvp_zsub_sound _ trB _ C C' IHB hC hw' huC huC'.
    right. rw -eT.
    refine (conv_Prod typing Σ Γ na na' A A' C C' s1 s1' s2 s2' en es1 _ es2 _ lA cA cC).
    + now apply/wf_sort_reflect.
    + now apply/wf_sort_reflect.
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_zstepb].
    destruct T as [| | | |s s' A| | | | | | | | | | | | | | | ]; try discriminate.
    destruct B as [| | | |t t' A'| | | | | | | | | | | | | | | ]; try discriminate.
    move=> /andP [/andP [/andP [/andP [es es'] hupb] eT] hA] hw hu hu'.
    apply eqb_eq in es. apply eqb_eq in es'. apply eqb_eq in eT. subst t t'.
    cbn in hu, hu'. move/andP: hu => [/andP [hus hus'] huA]. move/andP: hu' => [_ huA'].
    have hws : wf_sort Σ s by apply/wf_sort_reflect.
    have hws' : wf_sort Σ s' by apply/wf_sort_reflect.
    have hle := mvp_up_sound_ext Σ hup _ _ hupb.
    have cA := mvp_zsub_sound _ tr0 _ A A' IH0 hA hw huA huA'.
    right. rw -eT.
    refine (conv_Up typing Σ Γ A A' s s' s s' hws hws' hws hws' _ _ hle hle cA); reflexivity.
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_zstepb].
    destruct T as [| | | |s s' X| | | | | | | | | | | | | | | ]; try discriminate.
    destruct X as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
    destruct B as [| | | | | | | | | |i' u' args'| | | | | | | | | ]; try discriminate.
    move=> /andP [ei h]. apply eqb_eq in ei. subst i'.
    destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
    destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
    move: h => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hmov hv] hsh] es] es'] eT] hupb] hcX] hcB].
    apply eqb_eq in es. apply eqb_eq in es'. apply eqb_eq in eT. subst s s'.
    intros hw hu hu'.
    cbn in hu. move/andP: hu => [_ huX].
    have decl := mvp_declared_ind_of _ _ _ hl hbd.
    have tX := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hcX hw huX.
    have tB := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hcB hw hu'.
    destruct (PCUICAlphaAdmissible.inversion_tInd tX) as [m1 [i1 [_ [hd1 [hc1 hinst1]]]]].
    destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
    destruct (PCUICAlphaAdmissible.inversion_tInd tB) as [m2 [i2 [_ [hd2 [hc2 hinst2]]]]].
    destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
    pose proof (typing_wf_sort wfΣ tB) as hws.
    pose proof (mvp_up_sound_ext Σ hup _ _ hupb) as hle.
    right. rw -eT.
    refine (conv_up_Ind typing Σ Γ i u u' args args' mdecl idecl v _ hw decl ev hmov hc1 hc2
      (mvp_varb_sound Σ v u u' hv) hinst1 hinst2 (mvp_up_shapeb_sound args args' hsh) hws hle _).
    reflexivity.
  - rw /mvp_zcv. cbn [mvp_zcv_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_zstepb].
    destruct T as [| | |s| | | | | | | | | | | | | | | | ]; try discriminate.
    destruct B as [| | |s'| | | | | | | | | | | | | | | | ]; try discriminate.
    move=> /andP [/andP [h1 h2] eT] hw hu hu'. apply eqb_eq in eT.
    have hws : wf_sort Σ s by (cbn in hu; apply/wf_sort_reflect).
    have hws' : wf_sort Σ s' by (cbn in hu'; apply/wf_sort_reflect).
    have e : eq_sort Σ s' s by apply leq_sort_antisym; [exact (mvp_up_sound_ext Σ hup _ _ h2)|exact (mvp_up_sound_ext Σ hup _ _ h1)].
    right. rw -eT.
    exact (conv_Sym typing Σ Γ _ _ _ (conv_Sort typing Σ Γ s' s hw hws' hws e)).
Qed.

Lemma mvp_cv_z_conv_sound decls : mvp_cv_conv_sound Σ (mvp_cv_z lk oki decls).
Proof. intros Γ s T B h. exact (mvp_zcv_sound _ Γ _ T B h). Qed.

Lemma mvp_cv_z_sound decls : mvp_cv_sound Σ (mvp_cv_z lk oki decls).
Proof. exact (mvp_cv_sound_of_conv Σ wfΣ _ (mvp_cv_z_conv_sound decls)). Qed.

Lemma mvp_cv_zu_sound decls : mvp_cv_sound Σ (mvp_cv_zu lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_zu.
  destruct (mvp_isup T); [|discriminate].
  destruct (mvp_infer_app lk oki Γ T) as [S|] eqn:hT; [|discriminate]. cbn [isSome].
  intros h hw t t0 tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT : Σ ;;; Γ |- T : S := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hT hw hu0.
  exact (mvp_cv_z_sound decls Γ s _ B h hw t (mvp_up_lower Σ Γ t T _ tT t0) tB).
Qed.

Theorem mvp_cv_d3_sound decls : mvp_cv_sound Σ (mvp_cv_d3 lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d3.
  destruct (mvp_cv_d2 lk oki decls Γ s T B) eqn:h1; [intros _; exact (mvp_cv_d2_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls Γ s T B h1)|].
  destruct (mvp_cv_z lk oki decls Γ s T B) eqn:h2; [intros _; exact (mvp_cv_z_sound decls Γ s T B h2)|].
  destruct (mvp_cv_d2u lk oki decls Γ s T B) eqn:h3; [intros _; exact (mvp_cv_d2u_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls Γ s T B h3)|].
  exact (mvp_cv_zu_sound decls Γ s T B).
Qed.

End ZSound.

(* ---- run 212: merged from NestedMvpConvZT.v ---- *)
Module NestedMvpConvZT.
(** * Run 106: the trace oracle with the ambient sort compared two-sided

    [mvp_cv_z] ([NestedMvpConvZ]) checks a trace at [Ty := tSort s], where [s]
    is the sort supplied by the caller (in the inference, the annotation of the
    expected type).  Its product, sort and lift steps then require [Ty] to be
    SYNTACTICALLY the intrinsic sort of the inferred side ([tSort (sort_of_product
    s1 s2)], [tSort (super x)], [tSort s']).  When the inferred side carries
    different but oracle-equal universe levels (the C4 class of the real block:
    [lift_typing0] at 1440 vs 526), the trace fails at that first comparison
    although every inner step is fine.

    [mvp_cv_zt] reads the intrinsic sort [s0] of the inferred side, compares it
    with the caller's sort through [mvp_eqsb] (both directions through the
    oracle, so [eq_sort] by antisymmetry), retypes the expected side at [s0] by
    [type_Conv]/[conv_Sort], and runs the unchanged [mvp_cv_z] at [s0].
    [mvp_cv_d4] adds it (and its lowered variant) after [mvp_cv_d3].  Soundness
    uses only [mvp_up_sound]; nothing is wired into the gate. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.PCUICWfUniverses.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.NestedMvpConvD.

Definition mvp_isrt (T : term) : option sort :=
  match T with
  | tProd _ s1 s2 _ _ => Some (Sort.sort_of_product s1 s2)
  | tSort x => Some (Sort.super x)
  | tUp _ s' _ => Some s'
  | _ => None
  end.

Section ZTConv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Definition mvp_cv_zt (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_isrt T with
  | Some s0 => mvp_eqsb s0 s && mvp_cv_z lk oki decls Γ s0 T B
  | None => false
  end.

Definition mvp_cv_ztu (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_isup T then
    (if isSome (mvp_infer_app lk oki Γ T) then mvp_cv_zt decls Γ s (mvp_up_strip T) B else false)
  else false.

Definition mvp_cv_d4 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d3 lk oki decls Γ s T B then true else
  if mvp_cv_zt decls Γ s T B then true else mvp_cv_ztu decls Γ s T B.

Lemma mvp_cv_d4_of_d3 decls Γ s T B : mvp_cv_d3 lk oki decls Γ s T B -> mvp_cv_d4 decls Γ s T B.
Proof. rw /mvp_cv_d4 => ->. reflexivity. Qed.

End ZTConv.

Section ZTSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_isrt_wf T s0 : mvp_isrt T = Some s0 -> wf_universes Σ T -> wf_sort Σ s0.
Proof.
  destruct T; cbn [mvp_isrt]; try discriminate; intros [= <-] hu; cbn in hu.
  - exact (wf_sort_super (wf_sort_reflect _ hu)).
  - destruct (andb_prop _ _ hu) as [hu1 _]. destruct (andb_prop _ _ hu1) as [_ h].
    exact (wf_sort_reflect _ h).
  - destruct (andb_prop _ _ hu) as [h1 hu1]. destruct (andb_prop _ _ hu1) as [h2 _].
    exact (wf_sort_product (wf_sort_reflect _ h1) (wf_sort_reflect _ h2)).
Qed.

Lemma mvp_eqsb_sym_sound s s' : mvp_eqsb s s' -> eq_sort Σ s' s.
Proof.
  rw /mvp_eqsb. move=> /orP [e|/andP [h1 h2]].
  - apply eqb_eq in e. subst. reflexivity.
  - apply leq_sort_antisym; [exact (mvp_up_sound_ext Σ hup _ _ h2)|exact (mvp_up_sound_ext Σ hup _ _ h1)].
Qed.

Lemma mvp_cv_zt_sound decls : mvp_cv_sound Σ (mvp_cv_zt lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_zt.
  destruct (mvp_isrt T) as [s0|] eqn:hi; [|discriminate].
  move=> /andP [he hz] hw t tT tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ tT))) as huT.
  have hws0 : wf_sort Σ s0 := mvp_isrt_wf T s0 hi huT.
  pose proof (typing_wf_sort wfΣ tB) as hws.
  have e : eq_sort Σ s s0 := mvp_eqsb_sym_sound s0 s he.
  have tB0 : Σ ;;; Γ |- B : tSort s0.
  { refine (type_Conv _ _ _ _ _ _ tB (type_Sort _ _ _ hw hws0) _).
    exact (conv_Sort typing Σ Γ s s0 hw hws hws0 e). }
  exact (mvp_cv_z_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls Γ s0 T B hz hw t tT tB0).
Qed.

Lemma mvp_cv_ztu_sound decls : mvp_cv_sound Σ (mvp_cv_ztu lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_ztu.
  destruct (mvp_isup T); [|discriminate].
  destruct (mvp_infer_app lk oki Γ T) as [S|] eqn:hT; [|discriminate]. cbn [isSome].
  intros h hw t t0 tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT : Σ ;;; Γ |- T : S := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hT hw hu0.
  exact (mvp_cv_zt_sound decls Γ s _ B h hw t (mvp_up_lower Σ Γ t T _ tT t0) tB).
Qed.

Theorem mvp_cv_d4_sound decls : mvp_cv_sound Σ (mvp_cv_d4 lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d4.
  destruct (mvp_cv_d3 lk oki decls Γ s T B) eqn:h1; [intros _; exact (mvp_cv_d3_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls Γ s T B h1)|].
  destruct (mvp_cv_zt lk oki decls Γ s T B) eqn:h2; [intros _; exact (mvp_cv_zt_sound decls Γ s T B h2)|].
  exact (mvp_cv_ztu_sound decls Γ s T B).
Qed.

End ZTSound.
End NestedMvpConvZT.
