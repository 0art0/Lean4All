(** * A size measure that descends into [cumulSpec0], and the combined
      simultaneous induction principle for [typing] / [cumulSpec0].

    This sits alongside [PCUICTyping]'s own [typing_size], which it does not
    replace: [typing_size] ignores the [cumulSpec0] argument of [type_Cumul],
    and every result in the repo that depends on its exact values keeps using
    it.  [typing_size'] below is the variant that does descend, and is only
    used by the principles proved here.

    ** Maintenance note: adding a [cumulSpec0] constructor.

    The design costs exactly one branch in [cumulSpec0_size] and one
    hypothesis in [typing_cumulSpec0_ind] per constructor, and no
    restructuring:
      - one [match] branch, [S] of the [Nat.max] of the measures of all its
        recursive premises -- [cumul_Cumul] has three (two [cumulSpec0], one
        [typing]) and needs nothing beyond nesting one more [mx];
      - one hypothesis, listing every recursive premise twice (derivation +
        motive) and every nested premise once at the conjoined relation;
      - one more [eapply C_n] in the [destruct] branch list.
    The [conj_step] tactic is driven by the *shape* of the premise, not by its
    position, so a constructor built only from premise forms that already occur
    elsewhere ([typing], [cumulSpec0], [lift_typing], [All_local_env], ...)
    needs no new helper: the [lift_typing] premises of [cumul_Lambda],
    [cumul_LetIn] and [cumul_η_fun] are absorbed by [lt_conj], which
    [cumul_Prod] also uses.  Note that
    [match goal] backtracks over hypotheses, so several premises of the same
    shape in one constructor (e.g. [cumul_Cumul]'s two [cumulSpec0] premises,
    at [pb] and at [Cumul]) are disambiguated by unification of [apply], not
    by the order of the [first] alternatives.  A new premise form is the only
    thing that costs a new [*_conj] helper plus a new [conj_step] alternative.

    ** Writing a motive for [typing_cumulSpec0_ind].

    A motive that swaps the global environment, as environment weakening's
    [fun Δ t T => forall Σ', wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ;;; Δ |- t : T]
    does, must ascribe the pair the type [global_env_ext] explicitly, either by
    writing [((Σ', Σ.2) : global_env_ext)] or by declaring the abbreviation that
    names it at that type.  Without the ascription the pair elaborates as a bare
    [prod], the [global_ext_constraints] coercion
    ([global_env_ext >-> UnivConstraintSet.t], [EnvironmentTyping.v:243]) never
    fires, and the failure surfaces far from its cause: three unrelated-looking
    type errors, on the universe side conditions rather than on the pair. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICOnFreeVars PCUICEquality
     PCUICCases PCUICTyping PCUICCumulativitySpec.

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

(** ** Sizes of the auxiliary judgement forms, parameterised by an abstract
       [typing] and a size function on it. *)
Section AuxSizes.
  Context {cf : checker_flags}.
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
    | case_side_info _ _ _ wf_pctx _ _ _ ind_inst _ =>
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
End AuxSizes.


(** ** The size of a [cumulSpec0] derivation.

    [typing] is a *parameter* of [cumulSpec0], so the measure has to take the
    size function on [typing] as an argument -- there is no way to "look
    inside" an abstract [typing] derivation otherwise.  This is exactly the
    device already used in the repo for [ctx_inst_size] / [branches_size]. *)
Section CumulSize.
  Context {cf : checker_flags}.
  Context {typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type}.
  Context (tsize : forall Σ Γ t T, typing Σ Γ t T -> size).
  Context {Σ : global_env_ext}.

  Abbreviation mx := Nat.max.

  (** NB [Γ] and [pb] are *non-uniform* parameters of [cumulSpec0] (see
      [cumul_Sym], [cumul_Lambda]), hence they are arguments of the fixpoint. *)
  Fixpoint cumulSpec0_size {Γ pb t u A} (d : cumulSpec0 typing Σ Γ pb t u A)
    {struct d} : size :=
    match d with
    (*  1 *) | cumul_Trans _ _ _ _ _ c1 c2 =>
                 S (mx (cumulSpec0_size c1) (cumulSpec0_size c2))
    (*  2 *) | cumul_Sym _ _ _ c => S (cumulSpec0_size c)
    (*  3 *) | cumul_Refl _ _ h => S (tsize _ _ _ _ h)
    (*  4 *) | cumul_Cumul _ _ _ _ _ c1 h c2 =>
                 S (mx (cumulSpec0_size c1)
                    (mx (tsize _ _ _ _ h) (cumulSpec0_size c2)))
    (*  5 *) | cumul_Ind _ _ _ _ _ w _ _ _ _ =>
                 S (All_local_env_size (tsize Σ) _ w)
    (*  6 *) | cumul_Construct _ _ _ _ _ _ _ w _ _ _ _ =>
                 S (All_local_env_size (tsize Σ) _ w)
    (*  7 *) | cumul_Sort _ _ w _ _ _ => S (All_local_env_size (tsize Σ) _ w)
    (*  8 *) | cumul_Const _ _ _ _ w _ _ _ _ => S (All_local_env_size (tsize Σ) _ w)
    (*  9 *) | cumul_App _ _ _ _ _ _ _ _ h c1 c2 =>
                 S (mx (tsize _ _ _ _ h)
                    (mx (cumulSpec0_size c1) (cumulSpec0_size c2)))
    (* 10 *) | cumul_Lambda _ _ _ _ _ _ _ _ _ _ lt c1 hcod c2 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ hcod)
                     (mx (cumulSpec0_size c1) (cumulSpec0_size c2))))
    (* 11 *) | cumul_Prod _ _ _ _ _ _ _ _ _ lt c1 c2 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (cumulSpec0_size c1) (cumulSpec0_size c2)))
    (* 12 *) | cumul_LetIn _ _ _ _ _ _ _ _ _ _ _ _ lt c1 c2 hcod c3 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ hcod)
                    (mx (cumulSpec0_size c1)
                    (mx (cumulSpec0_size c2) (cumulSpec0_size c3)))))
    (* 13 *) | cumul_Case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    Hret Hside Hbrty Hret' Hside' Hbrty' Hp Hc Hbrs =>
                 S (mx (tsize _ _ _ _ Hret)
                    (mx (csc_size tsize Hside)
                    (mx (cbt_size tsize Hbrty)
                    (mx (tsize _ _ _ _ Hret')
                    (mx (csc_size tsize Hside')
                    (mx (cbt_size tsize Hbrty')
                    (mx (all3_size _ (fun _ _ _ c => cumulSpec0_size c) Hp.1
                         + cumulSpec0_size ((Hp.2).2).2)
                    (mx (cumulSpec0_size Hc)
                        (all3_size _ (fun _ _ _ b => cumulSpec0_size b.2) Hbrs)))))))))
    (* 14 *) | cumul_Proj _ _ _ _ _ _ _ _ _ _ _ _ hs c =>
                 S (mx (tsize _ _ _ _ hs) (cumulSpec0_size c))
    (* 15 *) | cumul_Fix _ _ _ _ _ w _ _ a1 a2 a3 a4 _ _ hm =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a1)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a2)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a3)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a4)
                        (all2_size _ (fun _ _ h =>
                           mx (cumulSpec0_size (h.π2).1)
                              (cumulSpec0_size ((h.π2).2).1)) hm))))))
    (* 16 *) | cumul_CoFix _ _ _ _ _ w _ _ a1 a2 a3 a4 _ _ hm =>
                 S (mx (All_local_env_size (tsize Σ) _ w)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a1)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a2)
                    (mx (all_size _ (fun x p => on_def_type_size (tsize Σ) _ _ p) a3)
                    (mx (all_size _ (fun x p => on_def_body_size (tsize Σ) _ _ _ p) a4)
                        (all2_size _ (fun _ _ h =>
                           mx (cumulSpec0_size (h.π2).1)
                              (cumulSpec0_size ((h.π2).2).1)) hm))))))
    (* 17 *) | cumul_beta _ _ _ _ _ _ lt h1 hB h2 =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ h1)
                     (mx (tsize _ _ _ _ hB) (tsize _ _ _ _ h2))))
    (* 18 *) | cumul_zeta _ _ _ _ _ _ lt h hB =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ h) (tsize _ _ _ _ hB)))
    (* 19 *) | cumul_rel _ _ _ w _ _ => S (All_local_env_size (tsize Σ) _ w)
    (* 20 *) | cumul_iota_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hrel Hret Hside Hbrty _ _ =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (is_relevant_size tsize Hrel)
                    (mx (tsize _ _ _ _ Hret)
                    (mx (csc_size tsize Hside) (cbt_size tsize Hbrty)))))
    (* 21 *) | cumul_iota_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hirr Hret Hside Hbrty _ _ _ Hconv _ _ =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (is_irrelevant_size tsize Hirr)
                    (mx (tsize _ _ _ _ Hret)
                    (mx (csc_size tsize Hside)
                    (mx (cbt_size tsize Hbrty) (cumulSpec0_size Hconv))))))
    (* 22 *) | cumul_fix _ _ _ _ _ _ _ _ Ht _ _ _ Harg Hrel =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (tsize _ _ _ _ Harg) (is_relevant_size tsize Hrel)))
    (* 23 *) | cumul_cofix_case _ _ _ _ _ _ _ _ _ Ht _ => S (tsize _ _ _ _ Ht)
    (* 24 *) | cumul_cofix_proj _ _ _ _ _ _ _ Ht _ => S (tsize _ _ _ _ Ht)
    (* 25 *) | cumul_delta _ _ _ _ _ Ht _ => S (tsize _ _ _ _ Ht)
    (* 26 *) | cumul_proj _ _ _ _ _ Ht _ => S (tsize _ _ _ _ Ht)
    (* 27 *) | cumul_PI _ _ _ h1 h2 hirr =>
                 S (mx (tsize _ _ _ _ h1)
                    (mx (tsize _ _ _ _ h2) (is_irrelevant_size tsize hirr)))
    (* 28 *) | cumul_η_fun _ _ _ _ _ lt h1 h2 c =>
                 S (mx (lift_typing_size (tsize Σ Γ) _ lt)
                    (mx (tsize _ _ _ _ h1)
                    (mx (tsize _ _ _ _ h2) (cumulSpec0_size c))))
    (* 29 *) | cumul_η_record _ _ _ _ _ _ _ _ _ _ _ Ht Hu _ _ _ Hrec =>
                 S (mx (tsize _ _ _ _ Ht)
                    (mx (tsize _ _ _ _ Hu) (cumulSpec0_size Hrec)))
    end.

End CumulSize.

Abbreviation mx := Nat.max.

(** ** A size on [typing] that *does* descend into the [cumulSpec0] argument of
       [type_Cumul].

    [typing_size'] and [cumulSpec0_size] are morally mutually recursive, but
    they cannot be declared with [Fixpoint ... with ...]: [typing] and
    [cumulSpec0] are not a mutual inductive block -- [cumulSpec0] is a
    *separate* inductive that takes [typing] as a parameter, and [typing]
    mentions [cumulSpec0 typing] in [type_Cumul], i.e. [typing] is a NESTED
    inductive.  The knot is therefore broken by parameterisation:
    [cumulSpec0_size] takes the size on [typing] as an argument, and
    [typing_size'] instantiates it with itself.  Rocq's guard checker accepts
    this because it unfolds [cumulSpec0_size] and tracks nested subterms --
    the same mechanism that already makes [ctx_inst_size] / [branches_size]
    work inside the repo's [typing_size]. *)
Fixpoint typing_size' {cf : checker_flags}
  (Σ : global_env_ext) (Γ : context) (t T : term) (d : Σ ;;; Γ |- t : T)
  {struct d} : size :=
  match d with
  | type_Rel Σ Γ _ _ w _ => S (All_local_env_size (@typing_size' cf Σ) _ w)
  | type_Sort Σ Γ _ w _ => S (All_local_env_size (@typing_size' cf Σ) _ w)
  | type_Prod Σ Γ _ _ _ _ _ lt h =>
      S (mx (typing_size' _ _ _ _ h) (lift_typing_size (@typing_size' cf Σ Γ) _ lt))
  | type_Lambda Σ Γ _ _ _ _ lt h =>
      S (mx (typing_size' _ _ _ _ h) (lift_typing_size (@typing_size' cf Σ Γ) _ lt))
  | type_LetIn Σ Γ _ _ _ _ _ lt h =>
      S (mx (typing_size' _ _ _ _ h) (lift_typing_size (@typing_size' cf Σ Γ) _ lt))
  | type_App _ _ _ _ _ _ _ _ h1 h2 h3 =>
      S (mx (typing_size' _ _ _ _ h1)
         (mx (typing_size' _ _ _ _ h2) (typing_size' _ _ _ _ h3)))
  | type_Const Σ Γ _ _ _ w _ _ => S (S (All_local_env_size (@typing_size' cf Σ) _ w))
  | type_Ind Σ Γ _ _ _ _ w _ _ => S (S (All_local_env_size (@typing_size' cf Σ) _ w))
  | type_Construct Σ Γ _ _ _ _ _ _ w _ _ => S (S (All_local_env_size (@typing_size' cf Σ) _ w))
  | type_Case _ _ _ _ _ _ _ _ _ _ _ _ _ hret hc side brty =>
      S (mx (csc_size (@typing_size' cf) side)
         (mx (cbt_size (@typing_size' cf) brty)
         (mx (typing_size' _ _ _ _ hret) (typing_size' _ _ _ _ hc))))
  | type_Proj _ _ _ _ _ _ _ _ _ _ _ _ h _ hs =>
      S (mx (typing_size' _ _ _ _ h) (typing_size' _ _ _ _ hs))
  | type_Fix Σ Γ _ _ _ w _ _ a0 a1 _ =>
      S (mx (mx (All_local_env_size (@typing_size' cf Σ) _ w)
                (all_size _ (fun x p => on_def_type_size (@typing_size' cf Σ) _ _ p) a0))
            (all_size _ (fun x p => on_def_body_size (@typing_size' cf Σ) _ _ _ p) a1))
  | type_CoFix Σ Γ _ _ _ w _ _ a0 a1 _ =>
      S (mx (mx (All_local_env_size (@typing_size' cf Σ) _ w)
                (all_size _ (fun x p => on_def_type_size (@typing_size' cf Σ) _ _ p) a0))
            (all_size _ (fun x p => on_def_body_size (@typing_size' cf Σ) _ _ _ p) a1))
  (** the point of the whole exercise: the conversion derivation is measured *)
  | type_Cumul _ _ _ _ _ _ h1 h2 c =>
      S (mx (typing_size' _ _ _ _ h1)
         (mx (typing_size' _ _ _ _ h2) (cumulSpec0_size (@typing_size' cf) c)))
  end.

Arguments typing_size' {cf Σ Γ t T} d.

(** Abbreviation: the size on [cumulSpec0] derivations built over the real
    [typing] and [typing_size']. *)
Abbreviation cumul_size c := (cumulSpec0_size (@typing_size' _) c).

Lemma typing_size'_pos {cf : checker_flags} {Σ Γ t T} (d : Σ ;;; Γ |- t : T) : 0 < typing_size' d.
Proof. destruct d; cbn; lia. Qed.

Lemma cumulSpec0_size_pos {cf : checker_flags} {Σ Γ pb t u A} (c : cumulSpec0 typing Σ Γ pb t u A) :
  0 < cumul_size c.
Proof. destruct c; cbn; lia. Qed.

(** [PCUICTyping]'s [typing_wf_local_size] at [typing_size'].  Needed to hand
    the well-formedness of the fixpoint context over in the four fixpoint
    cases of [typing_cumulSpec0_ind], exactly as [typing_ind_env] does. *)
Lemma typing_wf_local_size' {cf : checker_flags} {Σ Γ t T} (d : Σ ;;; Γ |- t : T) :
  All_local_env_size (@typing_size' cf Σ) _ (typing_wf_local d) < typing_size' d.
Proof.
  revert Σ Γ t T d. fix f 5.
  induction d; try destruct c0, c1; simpl;
  change (fun Γ t T (Hty : Σ ;;; Γ |- t : T) => typing_size' Hty)
    with (@typing_size' cf Σ); try lia.
  all: pose proof (f _ _ _ _ l.2.π2.1); unfold lift_sorting_size_gen; cbn in *; try lia.
Qed.

(** ** The core simultaneous well-founded recursion principle.

    Everything else (the constructor-shaped principle below) is derived from
    this by [destruct] plus the "premise is smaller" arithmetic. *)
Lemma typing_cumulSpec0_size_ind {cf : checker_flags} (Σ : global_env_ext)
  (Ptyping : context -> term -> term -> Type)
  (Pcumul  : context -> conv_pb -> term -> term -> term -> Type) :

  (forall Γ t T (d : Σ ;;; Γ |- t : T),
      (forall Γ' t' T' (d' : Σ ;;; Γ' |- t' : T'),
          typing_size' d' < typing_size' d -> Ptyping Γ' t' T') ->
      (forall Γ' pb' t' u' A' (c' : cumulSpec0 typing Σ Γ' pb' t' u' A'),
          cumul_size c' < typing_size' d -> Pcumul Γ' pb' t' u' A') ->
      Ptyping Γ t T) ->

  (forall Γ pb t u A (c : cumulSpec0 typing Σ Γ pb t u A),
      (forall Γ' t' T' (d' : Σ ;;; Γ' |- t' : T'),
          typing_size' d' < cumul_size c -> Ptyping Γ' t' T') ->
      (forall Γ' pb' t' u' A' (c' : cumulSpec0 typing Σ Γ' pb' t' u' A'),
          cumul_size c' < cumul_size c -> Pcumul Γ' pb' t' u' A') ->
      Pcumul Γ pb t u A) ->

  (forall Γ t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T)
  × (forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcumul Γ pb t u A).
Proof.
  intros IHty IHcm.
  assert (main : forall n,
    (forall Γ t T (d : Σ ;;; Γ |- t : T), typing_size' d <= n -> Ptyping Γ t T)
    × (forall Γ pb t u A (c : cumulSpec0 typing Σ Γ pb t u A), cumul_size c <= n -> Pcumul Γ pb t u A)).
  { intro n. induction n using Wf_nat.lt_wf_rect. rename X into Hrec.
    split.
    - intros Γ t T d Hd. apply (IHty Γ t T d).
      + intros Γ' t' T' d' Hlt.
        unshelve eapply (fst (Hrec (typing_size' d') _) _ _ _ d'); [lia|reflexivity].
      + intros Γ' pb' t' u' A' c' Hlt.
        unshelve eapply (snd (Hrec (cumul_size c') _) _ _ _ _ _ c'); [lia|reflexivity].
    - intros Γ pb t u A c Hc. apply (IHcm Γ pb t u A c).
      + intros Γ' t' T' d' Hlt.
        unshelve eapply (fst (Hrec (typing_size' d') _) _ _ _ d'); [lia|reflexivity].
      + intros Γ' pb' t' u' A' c' Hlt.
        unshelve eapply (snd (Hrec (cumul_size c') _) _ _ _ _ _ c'); [lia|reflexivity]. }
  split.
  - intros Γ t T d. exact (fst (main (typing_size' d)) _ _ _ d (le_n _)).
  - intros Γ pb t u A c. exact (snd (main (cumul_size c)) _ _ _ _ _ c (le_n _)).
Qed.


(* ========================================================================= *)
(** ** Size-bounded "conjoining" helpers.

    Each one turns a nested premise of a derivation into the same premise at
    the *conjoined* relation, given that every sub-derivation of size at most
    [n] already satisfies the motive.                                        *)
(* ========================================================================= *)

Ltac szle H := eapply Nat.le_lt_trans; [|exact H]; cbn; lia.

Section ConjHelpers.
  Context {cf : checker_flags}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pcumul : context -> conv_pb -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation CP pb :=
    (fun Δ t u A => ((@cumulSpec0 cf typing Σ Δ pb t u A) × (Pcumul Δ pb t u A))%type).

  Context (n : nat).
  Context (Xt : forall Γ t T (d : Σ ;;; Γ |- t : T), typing_size' d < n -> Ptyping Γ t T).
  Context (Xc : forall Γ pb t u A (c : cumulSpec0 typing Σ Γ pb t u A),
              cumul_size c < n -> Pcumul Γ pb t u A).

  Lemma lt_conj {Γ j} (l : lift_typing1 (typing Σ) Γ j) :
    lift_typing_size (@typing_size' cf Σ Γ) j l < n -> lift_typing1 TP Γ j.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    intro Hle.
    eapply (lift_sorting_size_gen_impl (@typing_size' cf Σ Γ)
              (typing_sort_size (@typing_size' cf Σ Γ)) l).
    - intros t T Hty Hs. split; [exact Hty|].
      eapply Xt. eapply Nat.le_lt_trans; [exact Hs|exact Hle].
    - intros t s Hty Hs. split; [exact Hty|].
      eapply Xt. eapply Nat.le_lt_trans; [exact Hs|exact Hle].
  Defined.

  Lemma wfl_conj {Γ} (w : All_local_env (lift_typing1 (typing Σ)) Γ) :
    All_local_env_size (@typing_size' cf Σ) _ w < n -> All_local_env (lift_typing1 TP) Γ.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    induction w; intro Hle.
    - constructor.
    - constructor; [apply IHw; szle Hle|].
      unshelve eapply lt_conj; [exact t0|]. szle Hle.
    - constructor; [apply IHw; szle Hle|].
      unshelve eapply lt_conj; [exact t0|]. szle Hle.
  Defined.

  Lemma all_on_def_type_conj {Γ mfix}
    (a : All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix) :
    all_size _ (fun x p => on_def_type_size (@typing_size' cf Σ) _ _ p) a < n ->
    All (on_def_type (lift_typing1 TP) Γ) mfix.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    induction a; intro Hle; constructor.
    - unshelve eapply lt_conj; [exact p|]. szle Hle.
    - apply IHa. szle Hle.
  Defined.

  Lemma all_on_def_body_conj {types Γ mfix}
    (a : All (on_def_body (lift_typing1 (typing Σ)) types Γ) mfix) :
    all_size _ (fun x p => on_def_body_size (@typing_size' cf Σ) _ _ _ p) a < n ->
    All (on_def_body (lift_typing1 TP) types Γ) mfix.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    induction a; intro Hle; constructor.
    - unshelve eapply lt_conj; [exact p|]. szle Hle.
    - apply IHa. szle Hle.
  Defined.

  (** [typing_ind_env] hands [PΓ Σ (Γ ,,, fix_context mfix)] over in its two
      fixpoint cases; this is that premise at the conjoined relation.  It comes
      from exactly the same place: [typing_wf_local] of the first [on_def_body]
      derivation, whose size is below the [all_size] of the whole [All].  The
      empty [mfix] has no such derivation, and is covered instead by the
      [wf_local] of [Γ] itself, since [fix_context [] = []]; that case is what
      the [mfix = [] -> types = []] premise is for (the caller discharges it by
      computation, [types] being [fix_context mfix] at all four call sites). *)
  Lemma fix_wfl_conj {Γ types mfix}
    (w : All_local_env (lift_typing1 (typing Σ)) Γ)
    (a : All (on_def_body (lift_typing1 (typing Σ)) types Γ) mfix) :
    (mfix = [] -> types = []) ->
    All_local_env_size (@typing_size' cf Σ) _ w < n ->
    all_size _ (fun x p => on_def_body_size (@typing_size' cf Σ) _ _ _ p) a < n ->
    All_local_env (lift_typing1 TP) (Γ ,,, types).
  Proof using Σ Ptyping Pcumul n Xt Xc.
    intros hnil Hw Ha. destruct a as [|x l p a'].
    - specialize (hnil eq_refl). subst types. exact (wfl_conj w Hw).
    - unshelve eapply wfl_conj; [exact (typing_wf_local p.1)|].
      eapply Nat.le_lt_trans; [|exact Ha].
      pose proof (typing_wf_local_size' p.1) as H. cbn.
      etransitivity; [exact (Nat.lt_le_incl _ _ H)|]. clear H.
      etransitivity; apply Nat.le_add_r.
  Defined.

  Lemma ctx_inst_conj {Γ args Δ} (c : ctx_inst (typing Σ) Γ args Δ) :
    ctx_inst_size _ (@typing_size' cf) c < n -> ctx_inst (TPΣ Σ) Γ args Δ.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    induction c; intro Hle.
    - constructor.
    - apply ctx_inst_ass; [split; [exact t0|apply (Xt _ _ _ t0); szle Hle]|].
      apply IHc. szle Hle.
    - apply ctx_inst_def. apply IHc. szle Hle.
  Defined.

  Lemma is_relevant_conj {Γ A} (h : is_relevant typing Σ Γ A) :
    is_relevant_size (@typing_size' cf) h < n -> is_relevant TPΣ Σ Γ A.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    destruct h as [s [Hs Hr]]. intro Hle.
    exists s. split; [split; [exact Hs|apply (Xt _ _ _ Hs); szle Hle]|exact Hr].
  Defined.

  Lemma is_irrelevant_conj {Γ A} (h : is_irrelevant typing Σ Γ A) :
    is_irrelevant_size (@typing_size' cf) h < n -> is_irrelevant TPΣ Σ Γ A.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    destruct h as [s [Hs Hr]]. intro Hle.
    exists s. split; [split; [exact Hs|apply (Xt _ _ _ Hs); szle Hle]|exact Hr].
  Defined.

  Lemma csc_conj {Γ ci p ps mdecl idecl indices predctx}
    (s : case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
           typing Σ Γ ci p ps mdecl idecl indices predctx) :
    csc_size (@typing_size' cf) s < n ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl indices predctx.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    destruct s; intro Hle.
    econstructor; tea.
    - apply wfl_conj with (w := wf_pctx). szle Hle.
    - apply ctx_inst_conj with (c := ind_inst). szle Hle.
  Defined.

  Lemma cbt_conj {Γ ci p ps mdecl idecl ptm brs}
    (b : case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
           typing Σ Γ ci p ps mdecl idecl ptm brs) :
    cbt_size (@typing_size' cf) b < n ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TP) Δ) TPΣ
      Σ Γ ci p ps mdecl idecl ptm brs.
  Proof using Σ Ptyping Pcumul n Xt Xc.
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

  Lemma prim_hyps_conj {Γ p} (h : primitive_typing_hyps typing Σ Γ p) :
    primitive_typing_hyps_size typing (@typing_size' cf) Σ Γ p h < n ->
    primitive_typing_hyps TPΣ Σ Γ p.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    destruct h as [i|f|st|a wfl hty hdef hvalue]; intro Hle.
    1-3: constructor.
    constructor; tea.
    - split; [exact hty|apply (Xt _ _ _ hty); szle Hle].
    - split; [exact hdef|apply (Xt _ _ _ hdef); szle Hle].
    - assert (Hv : all_size _ (fun x q => @typing_size' cf Σ Γ x a.(array_type) q) hvalue < n)
        by szle Hle.
      clear Hle. revert Hv.
      induction hvalue as [|x l Hx Hl IH]; intro Hv; constructor.
      + split; [exact Hx|apply (Xt _ _ _ Hx); szle Hv].
      + apply IH. szle Hv.
  Defined.

  Lemma all3_cumul_conj {Γ pb l1 l2 l3}
    (a : All3 (fun t u A => cumulSpec0 typing Σ Γ pb t u A) l1 l2 l3) :
    all3_size _ (fun _ _ _ c => cumul_size c) a < n -> All3 (CP pb Γ) l1 l2 l3.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    induction a as [|x y z l l' l'' r rs IH]; intro Hle; constructor.
    - split; [exact r|apply (Xc _ _ _ _ _ r); szle Hle].
    - apply IH. szle Hle.
  Defined.

  Lemma cumul_predicate_conj {Γ p p' pty ps}
    (h : cumul_predicate (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
           (compare_universe Σ Conv) Γ p p' pty ps) :
    all3_size _ (fun _ _ _ c => cumul_size c) h.1 + cumul_size ((h.2).2).2 < n ->
    cumul_predicate (CP Conv) (compare_universe Σ Conv) Γ p p' pty ps.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    intro Hle. destruct h as [Hpars [Huniv [Hctx Hret]]].
    refine (_ , (Huniv , (Hctx , _))).
    - apply all3_cumul_conj with (a := Hpars). szle Hle.
    - split; [exact Hret|apply (Xc _ _ _ _ _ Hret); szle Hle].
  Defined.

  Lemma cumul_branches_conj {Γ p brs brs' typs}
    (h : cumul_branches (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) Γ p brs brs' typs) :
    all3_size _ (fun _ _ _ b => cumul_size b.2) h < n ->
    cumul_branches (CP Conv) Γ p brs brs' typs.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    unfold cumul_branches, cumul_branch in *.
    induction h as [|x y z l l' l'' r rs IH]; intro Hle; constructor.
    - destruct r as [Hctx Hbod]. split; [exact Hctx|].
      split; [exact Hbod|apply (Xc _ _ _ _ _ Hbod); szle Hle].
    - apply IH. szle Hle.
  Defined.

  (** [cumul_mfixpoint]'s element predicate mentions [fix_context mfix], i.e.
      the very list the [All2] ranges over, so the induction has to be done on
      a version where that context is a separate parameter [Δ]. *)
  Lemma all2_mfix_conj {Γ Δ mfix mfix'}
    (h : All2 (fun d d' => ∑ s,
           (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort s)) ×
           (cumulSpec0 typing Σ (Γ ,,, Δ) Conv d.(dbody) d'.(dbody)
              (lift0 #|Δ| d.(dtype))) ×
           d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)) mfix mfix') :
    all2_size _ (fun _ _ hd => Nat.max (cumul_size (hd.π2).1) (cumul_size ((hd.π2).2).1)) h < n ->
    All2 (fun d d' => ∑ s,
           (CP Conv Γ d.(dtype) d'.(dtype) (tSort s)) ×
           (CP Conv (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
           d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)) mfix mfix'.
  Proof using Σ Ptyping Pcumul n Xt Xc.
    induction h as [|x y l l' r rs IH]; intro Hle; constructor.
    - destruct r as [s [Hty [Hbod [Hrarg Hname]]]].
      exists s. refine ((Hty , _) , ((Hbod , _) , (Hrarg , Hname))).
      + apply (Xc _ _ _ _ _ Hty); szle Hle.
      + apply (Xc _ _ _ _ _ Hbod); szle Hle.
    - apply IH. szle Hle.
  Defined.

  Lemma cumul_mfixpoint_conj {Γ mfix mfix'}
    (h : cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) Γ mfix mfix') :
    all2_size _ (fun _ _ hd => Nat.max (cumul_size (hd.π2).1) (cumul_size ((hd.π2).2).1)) h < n ->
    cumul_mfixpoint (CP Conv) Γ mfix mfix'.
  Proof. exact (@all2_mfix_conj Γ (fix_context mfix) mfix mfix' h). Defined.

End ConjHelpers.

(* ========================================================================= *)
(** ** Motive-generic "un-conjoining" helpers.

    Mirror image of the [*_conj] family above, one lemma per [*_conj].
    [typing_cumulSpec0_ind] hands every nested premise over at the *conjoined*
    relation, e.g.
    [All_local_env (lift_typing1 (fun Delta t T => typing Sigma Delta t T x Ptyping Delta t T))],
    and every client then has to push that premise back down to whatever
    relation its own goal is stated at.  Written by hand that costs some 200
    lines per client (see [PCUICWeakeningEnvTyp]'s [*_wk] family, which is
    exactly the environment-weakening instance of what follows), so the
    recursion is done once here with the target relation left as a parameter.

    Where the premise is itself indexed by a global environment
    ([case_side_conditions], [case_branch_typing], [primitive_typing_hyps],
    [is_relevant], [is_irrelevant]) the *target* environment is a parameter
    too, since a client such as environment weakening lands in a different
    one.  The parts of those premises that are not about the two relations
    ([consistent_instance_ext] in [case_side_conditions], [wf_universe] in
    [primitive_typing_hyps], the universe instance comparison in
    [cumul_predicate]) cannot be transported generically, so each is taken as
    an extra hypothesis rather than being assumed to hold on the nose.

    Argument convention: every helper takes [Σ] and exactly one of the two
    motives, [Ptyping] for the ten typing-side helpers and [Pcumul] for the
    five conversion-side ones (this is what the per-lemma [Proof using] buys).
    Both are then determined by the premise, so [eapply lt_conj_impl] and
    friends leave no uninferable placeholder behind; the [*_conj] family above
    takes all of [Σ Ptyping Pcumul n Xt Xc] uniformly instead, because there
    [conj_step] supplies [Xt] and [Xc] and they pin the motives down.

    [cumul_mfixpoint_conj_impl] goes through [all2_mfix_conj_impl] for the same
    reason [cumul_mfixpoint_conj] goes through [all2_mfix_conj]: the element
    predicate mentions [fix_context mfix], the very list the [All2] ranges
    over, so the induction only goes through once that context has been
    abstracted into a separate parameter.  Clients should reuse
    [all2_mfix_conj_impl] rather than rediscover this.

    This family serves clients whose target relation is UNIFORM IN THE CONTEXT
    (environment weakening).  A client that also moves the context and the
    terms (renaming, instantiation, substitution) wants [ConjMapHelpers]
    below instead; the two are independent and a client may use both.        *)
(* ========================================================================= *)

Section ConjImplHelpers.
  Context {cf : checker_flags}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pcumul : context -> conv_pb -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation CP pb :=
    (fun Δ t u A => ((@cumulSpec0 cf typing Σ Δ pb t u A) × (Pcumul Δ pb t u A))%type).

  (** The typing half.  [Q] is the target relation; the second argument is the
      pointwise implication out of the conjoined one. *)

  Lemma lt_conj_impl {Γ j} {Q : context -> term -> term -> Type} :
    lift_typing1 TP Γ j ->
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Δ t T) ->
    lift_typing1 Q Γ j.
  Proof using Σ Ptyping.
    intros H h. apply lift_typing_impl with (1 := H).
    intros t T [Hty HP]. exact (h _ _ _ Hty HP).
  Qed.

  Lemma wfl_conj_impl {Γ} {Q : context -> term -> term -> Type} :
    All_local_env (lift_typing1 TP) Γ ->
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Δ t T) ->
    All_local_env (lift_typing1 Q) Γ.
  Proof using Σ Ptyping.
    intros H h. eapply All_local_env_impl; tea.
    intros Δ j Hj. exact (lt_conj_impl Hj h).
  Qed.

  Lemma all_on_def_type_conj_impl {Γ mfix} {Q : context -> term -> term -> Type} :
    All (on_def_type (lift_typing1 TP) Γ) mfix ->
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Δ t T) ->
    All (on_def_type (lift_typing1 Q) Γ) mfix.
  Proof using Σ Ptyping.
    intros H h. eapply All_impl; tea. intros d Hd. exact (lt_conj_impl Hd h).
  Qed.

  Lemma all_on_def_body_conj_impl {types Γ mfix} {Q : context -> term -> term -> Type} :
    All (on_def_body (lift_typing1 TP) types Γ) mfix ->
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Δ t T) ->
    All (on_def_body (lift_typing1 Q) types Γ) mfix.
  Proof using Σ Ptyping.
    intros H h. eapply All_impl; tea. intros d Hd. exact (lt_conj_impl Hd h).
  Qed.

  Lemma ctx_inst_conj_impl {Γ args Δ} {Q : context -> term -> term -> Type} :
    ctx_inst (TPΣ Σ) Γ args Δ ->
    (forall Δ' t T, Σ ;;; Δ' |- t : T -> Ptyping Δ' t T -> Q Δ' t T) ->
    ctx_inst Q Γ args Δ.
  Proof using Σ Ptyping.
    intros H h. eapply ctx_inst_impl; tea.
    intros t T [Hty HP]. exact (h _ _ _ Hty HP).
  Qed.

  Lemma is_relevant_conj_impl {Γ A} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_relevant TPΣ Σ Γ A ->
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    is_relevant Q Σ' Γ A.
  Proof using Σ Ptyping.
    intros [s [[Hty HP] Hr]] h. exists s. split; [exact (h _ _ _ Hty HP)|exact Hr].
  Qed.

  Lemma is_irrelevant_conj_impl {Γ A} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_irrelevant TPΣ Σ Γ A ->
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    is_irrelevant Q Σ' Γ A.
  Proof using Σ Ptyping.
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
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    case_side_conditions Qwfl Q Σ' Γ ci p ps mdecl idecl indices predctx.
  Proof using Σ Ptyping.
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
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    case_branch_typing Qwfl Q Σ' Γ ci p ps mdecl idecl ptm brs.
  Proof using Σ Ptyping.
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
    (forall Δ t T, Σ ;;; Δ |- t : T -> Ptyping Δ t T -> Q Σ' Δ t T) ->
    primitive_typing_hyps Q Σ' Γ p.
  Proof using Σ Ptyping.
    intros [i|f|st|a wfl [hty HPty] [hdef HPdef] hvalue] huniv h.
    1-3: constructor.
    constructor.
    - now apply huniv.
    - exact (h _ _ _ hty HPty).
    - exact (h _ _ _ hdef HPdef).
    - eapply All_impl; tea. intros x [Hx HPx]. exact (h _ _ _ Hx HPx).
  Qed.

  (** The conversion half. *)

  Lemma all3_cumul_conj_impl {Γ pb l1 l2 l3}
    {Q : context -> term -> term -> term -> Type} :
    All3 (CP pb Γ) l1 l2 l3 ->
    (forall Δ t u A, @cumulSpec0 cf typing Σ Δ pb t u A -> Pcumul Δ pb t u A -> Q Δ t u A) ->
    All3 (Q Γ) l1 l2 l3.
  Proof using Σ Pcumul.
    intros H h. induction H as [|x y z l l' l'' r rs IH]; constructor; [|exact IH].
    destruct r as [Hr HPr]. exact (h _ _ _ _ Hr HPr).
  Qed.

  Lemma cumul_predicate_conj_impl {Γ p p' pty ps}
    {cu' : Universe.t -> Universe.t -> Prop}
    {Q : context -> term -> term -> term -> Type} :
    cumul_predicate (CP Conv) (compare_universe Σ Conv) Γ p p' pty ps ->
    (forall x y, compare_universe Σ Conv x y -> cu' x y) ->
    (forall Δ t u A, @cumulSpec0 cf typing Σ Δ Conv t u A -> Pcumul Δ Conv t u A -> Q Δ t u A) ->
    cumul_predicate Q cu' Γ p p' pty ps.
  Proof using Σ Pcumul.
    intros [Hpars [Huniv [Hctx [Hret HPret]]]] hu h.
    refine (_ , (_ , (Hctx , h _ _ _ _ Hret HPret))).
    - exact (all3_cumul_conj_impl Hpars h).
    - eapply cmp_universe_instance_impl'; [exact hu|exact Huniv].
  Qed.

  Lemma cumul_branches_conj_impl {Γ p brs brs' typs}
    {Q : context -> term -> term -> term -> Type} :
    cumul_branches (CP Conv) Γ p brs brs' typs ->
    (forall Δ t u A, @cumulSpec0 cf typing Σ Δ Conv t u A -> Pcumul Δ Conv t u A -> Q Δ t u A) ->
    cumul_branches Q Γ p brs brs' typs.
  Proof using Σ Pcumul.
    unfold cumul_branches, cumul_branch. intros H h.
    induction H as [|x y z l l' l'' r rs IH]; constructor; [|exact IH].
    destruct r as [Hctx [Hbod HPbod]].
    split; [exact Hctx|exact (h _ _ _ _ Hbod HPbod)].
  Qed.

  (** [Δ] is [fix_context mfix] at every call site, but has to be abstracted
      for the induction to typecheck; see [cumul_mfixpoint_conj_impl]. *)
  Lemma all2_mfix_conj_impl {Γ Δ mfix mfix'}
    {Q : context -> term -> term -> term -> Type} :
    All2 (fun d d' => ∑ s,
           (CP Conv Γ d.(dtype) d'.(dtype) (tSort s)) ×
           (CP Conv (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
           d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)) mfix mfix' ->
    (forall Δ' t u A, @cumulSpec0 cf typing Σ Δ' Conv t u A -> Pcumul Δ' Conv t u A -> Q Δ' t u A) ->
    All2 (fun d d' => ∑ s,
           (Q Γ d.(dtype) d'.(dtype) (tSort s)) ×
           (Q (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
           d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)) mfix mfix'.
  Proof using Σ Pcumul.
    intros H h. induction H as [|x y l l' r rs IH]; constructor; [|exact IH].
    destruct r as [s [[Hty HPty] [[Hbod HPbod] [Hrarg Hname]]]].
    exists s.
    exact (h _ _ _ _ Hty HPty , (h _ _ _ _ Hbod HPbod , (Hrarg , Hname))).
  Qed.

  Lemma cumul_mfixpoint_conj_impl {Γ mfix mfix'}
    {Q : context -> term -> term -> term -> Type} :
    cumul_mfixpoint (CP Conv) Γ mfix mfix' ->
    (forall Δ t u A, @cumulSpec0 cf typing Σ Δ Conv t u A -> Pcumul Δ Conv t u A -> Q Δ t u A) ->
    cumul_mfixpoint Q Γ mfix mfix'.
  Proof using Σ Pcumul. exact (@all2_mfix_conj_impl Γ (fix_context mfix) mfix mfix' Q). Qed.

End ConjImplHelpers.

(* ========================================================================= *)
(** ** Motive-generic "un-conjoining" helpers, second family: the target moves.

    The [*_conj_impl] family above takes an implication

      [forall Delta t T, Sigma ;;; Delta |- t : T -> Ptyping Delta t T -> Q Delta t T]

    quantified over an ARBITRARY [Delta], whose conclusion keeps the premise's
    own context and terms.  That is right for a client whose target relation is
    uniform in the context, environment weakening being the example, and it is
    useless for one whose target relation is not.  Renaming is the counterexample
    that motivated this second family: its [Q] can be discharged only at the one
    [Gamma] it holds a [renaming] out of, and its conclusion has to land in a
    RENAMED context on RENAMED terms.  Instantiating [*_conj_impl] there forces
    [Q := Ptyping], which makes the helper the identity.

    The implication here is therefore

      [forall t T, Sigma ;;; Gamma |- t : T -> Ptyping Gamma t T -> Q Delta (h t) (h T)]

    with [Gamma] FIXED at the premise's own context, [Delta] the corresponding
    target context and [h] the term map at that context.  The task's suggested
    [Q (g Gamma) (h t) (h T)] is this with [g Gamma] named [Delta] outright: no
    client ever needs [g] as a function, since it always already holds the one
    target context it is mapping into, and taking it as a function would only
    force every instance to name a context map that has to be defined anyway.
    [rename f], [inst sigma] and [subst s k] are all instances of [h], and
    [Delta] is the client's own target context in each.

    ** What this family covers, and what it deliberately does not

    Covered, i.e. every premise form whose sub-derivations live at the
    premise's own [Gamma]: [lift_typing1], [All (on_def_type ...)], [ctx_inst]
    (the context is fixed; it is the TELESCOPE that moves, which is why the
    three telescope equations below are parameters), [is_relevant],
    [is_irrelevant], [primitive_typing_hyps], and [All3] of [cumulSpec0].
    Seven of the fifteen.

    NOT covered, by decision rather than by omission: the eight forms whose
    sub-derivations live under a context EXTENSION ([All_local_env] on
    [Gamma ,,, Xi], [All (on_def_body ...)], [case_side_conditions] and
    [case_branch_typing] as wholes, [cumul_predicate], [cumul_branches],
    [all2_mfix], [cumul_mfixpoint]).  For those the helper would have to be
    handed, per extension, the client's transport into the extended target
    context, plus the client's own commutation lemma identifying the mapped
    extension ([rename_fix_context], [inst_case_branch_context_rename], ...).
    Both are client data that no combinator can manufacture, and writing them
    as hypotheses makes the helper's statement longer than the client code it
    would replace: [PCUICRenameTyp]'s [cumul_branches_rename] is 41 lines, of
    which 8 are the [All3] recursion this family could do and 33 are the
    per-branch [renaming] and the [inst_case_branch_context_rename] rewrite
    that it could not.  What those eight forms actually want is not a different
    implication shape but an abstract substitution algebra (a representation
    type [R], [tm : R -> term -> term], [up : nat -> R -> R], a transport
    relation and its commutation lemmas), which is a much larger piece of
    infrastructure than this file.

    Argument convention matches [*_conj_impl]: [Sigma] plus exactly one motive.
    The [forall s, h (tSort s) = tSort s] side condition is what
    [lift_typing_map] needs and what keeps a sort index fixed under [h]; every
    intended instance discharges it with [fun _ => eq_refl].                  *)
(* ========================================================================= *)

Section ConjMapHelpers.
  Context {cf : checker_flags}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pcumul : context -> conv_pb -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation CP pb :=
    (fun Δ t u A => ((@cumulSpec0 cf typing Σ Δ pb t u A) × (Pcumul Δ pb t u A))%type).

  (** The typing half. *)

  Lemma lt_conj_map {Γ Δ j} {h : term -> term} {Q : context -> term -> term -> Type} :
    lift_typing1 TP Γ j ->
    (forall t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T -> Q Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    lift_typing1 Q Δ (judgment_map h j).
  Proof using Σ Ptyping.
    intros X impl hs.
    eapply lift_typing_map with (j := j); [|exact hs].
    eapply lift_typing_impl; [exact X|].
    intros t T [Hty HP]. exact (impl _ _ Hty HP).
  Qed.

  Lemma all_on_def_type_conj_map {Γ Δ mfix} {h g : term -> term}
    {Q : context -> term -> term -> Type} :
    All (on_def_type (lift_typing1 TP) Γ) mfix ->
    (forall t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T -> Q Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    All (on_def_type (lift_typing1 Q) Δ) (map (map_def h g) mfix).
  Proof using Σ Ptyping.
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
    (forall t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T -> Q Δ (h t) (h T)) ->
    H [] = [] ->
    (forall d Ξ', H (d :: Ξ') = map_decl h d :: H1 Ξ') ->
    (forall a Ξ', H (subst_telescope [a] 0 Ξ') = subst_telescope [h a] 0 (H1 Ξ')) ->
    ctx_inst Q Δ (map h args) (H Ξ).
  Proof using Σ Ptyping.
    intros X impl hnil hcons hsub.
    induction X as [|na t i inst Ξ' Hty X ih|na b t inst Ξ' X ih].
    - rewrite hnil. constructor.
    - rewrite hcons. cbn. constructor.
      + exact (impl _ _ Hty.1 Hty.2).
      + rewrite -hsub. exact ih.
    - rewrite hcons. cbn. constructor.
      rewrite -hsub. exact ih.
  Qed.

  Lemma is_relevant_conj_map {Γ Δ A} {h : term -> term} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_relevant TPΣ Σ Γ A ->
    (forall t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T -> Q Σ' Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    is_relevant Q Σ' Δ (h A).
  Proof using Σ Ptyping.
    intros [s [[Hty HP] Hr]] impl hs. exists s. split; [|exact Hr].
    rewrite -(hs s). exact (impl _ _ Hty HP).
  Qed.

  Lemma is_irrelevant_conj_map {Γ Δ A} {h : term -> term} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    is_irrelevant TPΣ Σ Γ A ->
    (forall t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T -> Q Σ' Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    is_irrelevant Q Σ' Δ (h A).
  Proof using Σ Ptyping.
    intros [s [[Hty HP] Hr]] impl hs. exists s. split; [|exact Hr].
    rewrite -(hs s). exact (impl _ _ Hty HP).
  Qed.

  Lemma prim_hyps_conj_map {Γ Δ p} {h : term -> term} {Σ' : global_env_ext}
    {Q : global_env_ext -> context -> term -> term -> Type} :
    primitive_typing_hyps TPΣ Σ Γ p ->
    (forall t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T -> Q Σ' Δ (h t) (h T)) ->
    (forall s, h (tSort s) = tSort s) ->
    (forall u, wf_universe Σ u -> wf_universe Σ' u) ->
    primitive_typing_hyps Q Σ' Δ (map_prim h p).
  Proof using Σ Ptyping.
    intros [i|fl|st|a wfl [hty HPty] [hdef HPdef] hvalue] impl hs huniv.
    1-3: constructor.
    cbn. constructor; cbn.
    - now apply huniv.
    - rewrite -(hs _). exact (impl _ _ hty HPty).
    - exact (impl _ _ hdef HPdef).
    - apply All_map. eapply All_impl; [exact hvalue|].
      intros x [Hx HPx]. exact (impl _ _ Hx HPx).
  Qed.

  (** The conversion half. *)

  Lemma all3_cumul_conj_map {Γ Δ pb l1 l2 l3} {h : term -> term}
    {Q : context -> term -> term -> term -> Type} :
    All3 (CP pb Γ) l1 l2 l3 ->
    (forall t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> Pcumul Γ pb t u A ->
                   Q Δ (h t) (h u) (h A)) ->
    All3 (Q Δ) (map h l1) (map h l2) (map h l3).
  Proof using Σ Pcumul.
    intros X impl. induction X as [|x y z l l' l'' r rs ih]; [constructor|].
    cbn. constructor; [|exact ih]. exact (impl _ _ _ r.1 r.2).
  Qed.

End ConjMapHelpers.

(* ========================================================================= *)
(** ** The combined, constructor-shaped induction principle.

    One hypothesis per [typing] constructor (15) and one per [cumulSpec0]
    constructor (29).  Conventions, matching [typing_ind_env] and
    [cumulSpec0_ind_all]:
      - every *direct* recursive premise is handed over twice (derivation +
        induction hypothesis);
      - every *nested* premise is handed over once at the conjoined relation
        ([TP] for typing, [cumulP pb] for conversion), reusing the very same
        combinators ([All_local_env], [lift_typing1], [on_def_*], [ctx_inst],
        [All3], [cumul_predicate], [cumul_branches], [cumul_mfixpoint]);
      - non-recursive side conditions are passed through verbatim.
    The new content w.r.t. the existing principles is:
      - [X_Cumul] receives [Pcumul Γ Cumul A B (tSort s)];
      - every [cumulSpec0] hypothesis that stores a [typing] derivation also
        receives the corresponding [Ptyping] fact.
    One premise is handed over that no constructor carries: the four fixpoint
    cases ([type_Fix], [type_CoFix], [cumul_Fix], [cumul_CoFix]) receive
    [wflP (Γ ,,, fix_context mfix)], the conjoined-relation analogue of the
    [PΓ Σ (Γ ,,, types)] that [typing_ind_env] hands over in its two fixpoint
    cases, and [cumul_Fix] / [cumul_CoFix] receive it for [mfix'] as well.
    It comes from the same place there and here, [typing_wf_local] of an
    [on_def_body] derivation; see [fix_wfl_conj].  Without it a client whose
    target relation is not uniform in the context has to rebuild it by hand,
    and cannot use upstream's [All_mfix_wf] to do so if weakening is
    downstream of what it is proving (renaming's case: that reconstruction
    was 82 lines).                                                            *)
(* ========================================================================= *)

(** The [let]-bound arguments of [type_Case] / [cumul_Case] / [cumul_iota_*] /
    [cumul_η_record] make the index arguments of a size differ *syntactically*
    between the goal (where the [let] has been expanded) and the derivation
    (where it has not).  [lia] compares atoms syntactically, so the local
    definitions have to be unfolded first. *)
Ltac unfold_lets :=
  repeat match goal with x := _ |- _ => progress (unfold x in *) end.
Ltac sz := first [ solve [cbn; lia] | solve [cbn; unfold_lets; cbn; lia] ].

Section CombinedInd.
  Context {cf : checker_flags}.
  Context (Σ : global_env_ext).
  Context (Ptyping : context -> term -> term -> Type).
  Context (Pcumul : context -> conv_pb -> term -> term -> term -> Type).

  Abbreviation TP := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation TPΣ := (fun (_ : global_env_ext) Δ t T =>
                         ((Σ ;;; Δ |- t : T) × Ptyping Δ t T)%type).
  Abbreviation wflP Δ := (All_local_env (lift_typing1 TP) Δ).
  Abbreviation cumulT Δ pb t u A := (@cumulSpec0 cf typing Σ Δ pb t u A).
  Abbreviation cumulP pb :=
    (fun Δ t u A => ((@cumulSpec0 cf typing Σ Δ pb t u A) × (Pcumul Δ pb t u A))%type).

  (** Discharging one premise of a constructor hypothesis: either it is a side
      condition already in the context, or it is a (possibly nested) recursive
      premise, which one of the [*_conj] helpers turns into the conjoined form,
      the size obligation being closed by [cbn; lia] on the explicit measures. *)
  Ltac conj_step IHt IHc :=
    first
    [ match goal with H : _ ;;; _ |- _ : _ |- _ =>
        apply (IHt _ _ _ H); sz end
    | match goal with H : cumulSpec0 _ _ _ _ _ _ _ |- _ =>
        apply (IHc _ _ _ _ _ H); sz end
    | match goal with H : All_local_env _ _ |- _ =>
        apply (wfl_conj _ _ _ _ IHt IHc H); sz end
    (* the well-formedness of [Gamma ,,, fix_context mfix] handed over in the
       four fixpoint cases; [match goal] backtracks over the two [All
       (on_def_body ...)] hypotheses of [cumul_Fix] / [cumul_CoFix], so
       [mfix] and [mfix'] are told apart by unification, not by order. *)
    | match goal with
      | Hw : All_local_env _ _, Hb : All (on_def_body _ _ _) _ |- _ =>
          apply (fix_wfl_conj _ _ _ _ IHt IHc Hw Hb);
            [ intros ->; reflexivity | sz | sz ]
      end
    | match goal with H : lift_typing0 _ _ |- _ =>
        apply (lt_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : All (on_def_type _ _) _ |- _ =>
        apply (all_on_def_type_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : All (on_def_body _ _ _) _ |- _ =>
        apply (all_on_def_body_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        apply (csc_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : case_branch_typing _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        apply (cbt_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : primitive_typing_hyps _ _ _ _ |- _ =>
        apply (prim_hyps_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : is_relevant _ _ _ _ |- _ =>
        apply (is_relevant_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : is_irrelevant _ _ _ _ |- _ =>
        apply (is_irrelevant_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : cumul_predicate _ _ _ _ _ _ _ |- _ =>
        apply (cumul_predicate_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : cumul_branches _ _ _ _ _ _ |- _ =>
        apply (cumul_branches_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : cumul_mfixpoint _ _ _ _ |- _ =>
        apply (cumul_mfixpoint_conj _ _ _ _ IHt IHc H); sz end
    | match goal with H : All3 _ _ _ _ |- _ =>
        apply (all3_cumul_conj _ _ _ _ IHt IHc H); sz end ].

  Ltac fin IHt IHc := first [ eassumption | reflexivity | conj_step IHt IHc ].

  Lemma typing_cumulSpec0_ind :

  (* ---------------------------------------------------------------- *)
  (* ---  the 15 [typing] constructors  ------------------------------ *)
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
        Σ ;;; Γ ,, vass na A |- B : tSort s2 ->
        Ptyping (Γ ,, vass na A) B (tSort s2) ->
        Ptyping Γ (tProd na A B) (tSort (Sort.sort_of_product s1 s2))) ->

    (* T4. type_Lambda *)
    (forall Γ na A t B,
        lift_typing1 TP Γ (j_vass na A) ->
        Σ ;;; Γ ,, vass na A |- t : B ->
        Ptyping (Γ ,, vass na A) t B ->
        Ptyping Γ (tLambda na A t) (tProd na A B)) ->

    (* T5. type_LetIn *)
    (forall Γ na b B t A,
        lift_typing1 TP Γ (j_vdef na b B) ->
        Σ ;;; Γ ,, vdef na b B |- t : A ->
        Ptyping (Γ ,, vdef na b B) t A ->
        Ptyping Γ (tLetIn na b B t) (tLetIn na b B A)) ->

    (* T6. type_App *)
    (forall Γ t na A B s u,
        Σ ;;; Γ |- tProd na A B : tSort s -> Ptyping Γ (tProd na A B) (tSort s) ->
        Σ ;;; Γ |- t : tProd na A B -> Ptyping Γ t (tProd na A B) ->
        Σ ;;; Γ |- u : A -> Ptyping Γ u A ->
        Ptyping Γ (tApp t u) (B {0 := u})) ->

    (* T7. type_Const *)
    (forall Γ cst u decl,
        wflP Γ ->
        declared_constant Σ cst decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        Ptyping Γ (tConst cst u) decl.(cst_type)@[u]) ->

    (* T8. type_Ind *)
    (forall Γ ind u mdecl idecl,
        wflP Γ ->
        declared_inductive Σ ind mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        Ptyping Γ (tInd ind u) idecl.(ind_type)@[u]) ->

    (* T9. type_Construct *)
    (forall Γ ind i u mdecl idecl cdecl,
        wflP Γ ->
        declared_constructor Σ (ind, i) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        Ptyping Γ (tConstruct ind i u)
                  (type_of_constructor mdecl cdecl (ind, i) u)) ->

    (* T10. type_Case *)
    (forall Γ ci p c brs indices ps mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
        Ptyping Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        Ptyping Γ (tCase ci p c brs) (mkApps ptm (indices ++ [c]))) ->

    (* T11. type_Proj *)
    (forall Γ p c u mdecl idecl cdecl pdecl args s,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
        Ptyping Γ c (mkApps (tInd p.(proj_ind) u) args) ->
        #|args| = ind_npars mdecl ->
        Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
        Ptyping Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
        Ptyping Γ (tProj p c) (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])) ->

    (* T12. type_Fix *)
    (forall Γ mfix n decl,
        wflP Γ ->
        fix_guard Σ Γ mfix ->
        nth_error mfix n = Some decl ->
        All (on_def_type (lift_typing1 TP) Γ) mfix ->
        All (on_def_body (lift_typing1 TP) (fix_context mfix) Γ) mfix ->
        wflP (Γ ,,, fix_context mfix) ->
        wf_fixpoint Σ mfix ->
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

    (* T14. type_Cumul  -- THE POINT: an IH for the conversion derivation *)
    (forall Γ t A B s,
        Σ ;;; Γ |- t : A -> Ptyping Γ t A ->
        Σ ;;; Γ |- B : tSort s -> Ptyping Γ B (tSort s) ->
        cumulT Γ Cumul A B (tSort s) -> Pcumul Γ Cumul A B (tSort s) ->
        Ptyping Γ t B) ->

  (* ---------------------------------------------------------------- *)
  (* ---  the 29 [cumulSpec0] constructors  -------------------------- *)
  (* ---------------------------------------------------------------- *)

    (* C1. cumul_Trans *)
    (forall Γ pb t u v A,
        is_closed_context Γ ->
        cumulT Γ pb t u A -> Pcumul Γ pb t u A ->
        cumulT Γ pb u v A -> Pcumul Γ pb u v A ->
        Pcumul Γ pb t v A) ->

    (* C2. cumul_Sym *)
    (forall Γ pb t u A,
        cumulT Γ Conv t u A -> Pcumul Γ Conv t u A ->
        Pcumul Γ pb u t A) ->

    (* C3. cumul_Refl *)
    (forall Γ pb t A,
        Σ ;;; Γ |- t : A -> Ptyping Γ t A ->
        Pcumul Γ pb t t A) ->

    (* C4. cumul_Cumul -- two recursive conversion premises (one at [pb], one
       at [Cumul]) plus the typing of the new type. *)
    (forall Γ pb t u A B s,
        cumulT Γ pb t u A -> Pcumul Γ pb t u A ->
        Σ ;;; Γ |- B : tSort s -> Ptyping Γ B (tSort s) ->
        cumulT Γ Cumul A B (tSort s) -> Pcumul Γ Cumul A B (tSort s) ->
        Pcumul Γ pb t u B) ->

    (* C5. cumul_Ind *)
    (forall Γ pb i u u' mdecl idecl,
        wflP Γ ->
        declared_inductive Σ i mdecl idecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        Pcumul Γ pb (tInd i u) (tInd i u') (idecl.(ind_type)@[u])) ->

    (* C6. cumul_Construct *)
    (forall Γ pb i k u u' mdecl idecl cdecl,
        wflP Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        Pcumul Γ pb (tConstruct i k u) (tConstruct i k u')
                    (type_of_constructor mdecl cdecl (i, k) u)) ->

    (* C7. cumul_Sort *)
    (forall Γ pb s s',
        wflP Γ -> wf_sort Σ s -> wf_sort Σ s' ->
        compare_sort Σ pb s s' ->
        Pcumul Γ pb (tSort s) (tSort s') (tSort (Sort.super s'))) ->

    (* C8. cumul_Const *)
    (forall Γ pb c decl u u',
        wflP Γ ->
        declared_constant Σ c decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        consistent_instance_ext Σ decl.(cst_universes) u' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        Pcumul Γ pb (tConst c u) (tConst c u') decl.(cst_type)@[u]) ->

    (* C9. cumul_App *)
    (forall Γ pb t t' u u' na A B s,
        Σ ;;; Γ |- tProd na A B : tSort s ->
        Ptyping Γ (tProd na A B) (tSort s) ->
        cumulT Γ pb t t' (tProd na A B) -> Pcumul Γ pb t t' (tProd na A B) ->
        cumulT Γ Conv u u' A -> Pcumul Γ Conv u u' A ->
        Pcumul Γ pb (tApp t u) (tApp t' u') (B {0 := u})) ->

    (* C10. cumul_Lambda *)
    (forall Γ pb na na' ty ty' codom s s2 t t',
        eq_binder_annot na na' ->
        lift_typing1 TP Γ (j_vass_s na ty s) ->
        cumulT Γ Conv ty ty' (tSort s) -> Pcumul Γ Conv ty ty' (tSort s) ->
        Σ ;;; Γ ,, vass na ty |- codom : tSort s2 ->
        Ptyping (Γ ,, vass na ty) codom (tSort s2) ->
        cumulT (Γ ,, vass na ty) Conv t t' codom ->
        Pcumul (Γ ,, vass na ty) Conv t t' codom ->
        Pcumul Γ pb (tLambda na ty t) (tLambda na' ty' t') (tProd na ty codom)) ->

    (* C11. cumul_Prod *)
    (forall Γ pb na na' a a' b b' s1 s2,
        eq_binder_annot na na' ->
        lift_typing1 TP Γ (j_vass_s na a s1) ->
        cumulT Γ Conv a a' (tSort s1) -> Pcumul Γ Conv a a' (tSort s1) ->
        cumulT (Γ ,, vass na a) pb b b' (tSort s2) ->
        Pcumul (Γ ,, vass na a) pb b b' (tSort s2) ->
        Pcumul Γ pb (tProd na a b) (tProd na' a' b')
                    (tSort (Sort.sort_of_product s1 s2))) ->

    (* C12. cumul_LetIn *)
    (forall Γ pb na na' t t' ty ty' codom s s2 u u',
        eq_binder_annot na na' ->
        lift_typing1 TP Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
        cumulT Γ Conv t t' ty -> Pcumul Γ Conv t t' ty ->
        cumulT Γ Conv ty ty' (tSort s) -> Pcumul Γ Conv ty ty' (tSort s) ->
        Σ ;;; Γ ,, vdef na t ty |- codom : tSort s2 ->
        Ptyping (Γ ,, vdef na t ty) codom (tSort s2) ->
        cumulT (Γ ,, vdef na t ty) Conv u u' codom ->
        Pcumul (Γ ,, vdef na t ty) Conv u u' codom ->
        Pcumul Γ pb (tLetIn na t ty u) (tLetIn na' t' ty' u')
                    (tLetIn na t ty codom)) ->

    (* C13. cumul_Case *)
    (forall Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
        let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
        Ptyping (Γ ,,, predctx') p'.(preturn) (tSort ps') ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
        cumul_predicate (cumulP Conv) (compare_universe Σ Conv) Γ p p' pty ps ->
        cumulT Γ Conv c c'
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        Pcumul Γ Conv c c'
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        cumul_branches (cumulP Conv) Γ p brs brs' typs ->
        Pcumul Γ pb (tCase ci p c brs) (tCase ci p' c' brs')
                    (mkApps ptm (indices ++ [c]))) ->

    (* C14. cumul_Proj *)
    (forall Γ pb p c c' u mdecl idecl cdecl pdecl args s,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        #|args| = ind_npars mdecl ->
        Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
        Ptyping Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
          (tSort s) ->
        cumulT Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args) ->
        Pcumul Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args) ->
        Pcumul Γ pb (tProj p c) (tProj p c')
                    (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])) ->

    (* C15. cumul_Fix *)
    (forall Γ pb mfix mfix' idx decl,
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
        cumul_mfixpoint (cumulP Conv) Γ mfix mfix' ->
        Pcumul Γ pb (tFix mfix idx) (tFix mfix' idx) decl.(dtype)) ->

    (* C16. cumul_CoFix *)
    (forall Γ pb mfix mfix' idx decl,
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
        cumul_mfixpoint (cumulP Conv) Γ mfix mfix' ->
        Pcumul Γ pb (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype)) ->

    (* C17. cumul_beta *)
    (forall Γ pb na A t a B sB,
        lift_typing1 TP Γ (j_vass na A) ->
        Σ ;;; Γ ,, vass na A |- t : B -> Ptyping (Γ ,, vass na A) t B ->
        Σ ;;; Γ ,, vass na A |- B : tSort sB ->
        Ptyping (Γ ,, vass na A) B (tSort sB) ->
        Σ ;;; Γ |- a : A -> Ptyping Γ a A ->
        Pcumul Γ pb (tApp (tLambda na A t) a) (t {0 := a}) (B {0 := a})) ->

    (* C18. cumul_zeta *)
    (forall Γ pb na A t a B sB,
        lift_typing1 TP Γ (j_vdef na a A) ->
        Σ ;;; Γ ,, vdef na a A |- t : B -> Ptyping (Γ ,, vdef na a A) t B ->
        Σ ;;; Γ ,, vdef na a A |- B : tSort sB ->
        Ptyping (Γ ,, vdef na a A) B (tSort sB) ->
        Pcumul Γ pb (tLetIn na a A t) (t {0 := a}) (B {0 := a})) ->

    (* C19. cumul_rel *)
    (forall Γ pb i body decl,
        wflP Γ ->
        nth_error Γ i = Some decl ->
        decl.(decl_body) = Some body ->
        Pcumul Γ pb (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type))) ->

    (* C20. cumul_iota_rel *)
    (forall Γ pb ci mdecl idecl c u args p ps brs br indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c u) args
                : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
        Ptyping Γ (mkApps (tConstruct ci.(ci_ind) c u) args)
                  (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        is_relevant TPΣ Σ Γ
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        nth_error brs c = Some br ->
        #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
        Pcumul Γ pb (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
                    (iota_red ci.(ci_npar) p args br)
                    (mkApps ptm
                       (indices ++ [mkApps (tConstruct ci.(ci_ind) c u) args]))) ->

    (* C21. cumul_iota_irrel *)
    (forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
        Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
        Ptyping Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        is_irrelevant TPΣ Σ Γ
          (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
        Ptyping (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        case_side_conditions (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl indices predctx ->
        case_branch_typing (fun _ Δ => wflP Δ) TPΣ Σ Γ ci p ps mdecl idecl ptm brs ->
        nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
        nth_error brs 0 = Some br ->
        let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
        cumulT (Γ ,,, cbty.1) Conv
          (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
        Pcumul (Γ ,,, cbty.1) Conv
          (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
        let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
        let get_proj x := List.rev (make_projections ci_br x p.(pparams)
                            p.(puinst) p.(pcontext)
                            (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                            cbty.1 cbty.1) in
        Pcumul Γ pb (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
                    (mkApps ptm (indices ++ [c]))) ->

    (* C22. cumul_fix *)
    (forall Γ pb mfix idx args narg fn arg Targ T,
        Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
        Ptyping Γ (mkApps (tFix mfix idx) args) T ->
        unfold_fix mfix idx = Some (narg, fn) ->
        is_constructor narg args = true ->
        nth_error args narg = Some arg ->
        Σ ;;; Γ |- arg : Targ ->
        Ptyping Γ arg Targ ->
        is_relevant TPΣ Σ Γ Targ ->
        Pcumul Γ pb (mkApps (tFix mfix idx) args) (mkApps fn args) T) ->

    (* C23. cumul_cofix_case *)
    (forall Γ pb ip p mfix idx args narg fn brs T,
        Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
        Ptyping Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        Pcumul Γ pb (tCase ip p (mkApps (tCoFix mfix idx) args) brs)
                    (tCase ip p (mkApps fn args) brs) T) ->

    (* C24. cumul_cofix_proj *)
    (forall Γ pb p mfix idx args narg fn T,
        Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
        Ptyping Γ (tProj p (mkApps (tCoFix mfix idx) args)) T ->
        unfold_cofix mfix idx = Some (narg, fn) ->
        Pcumul Γ pb (tProj p (mkApps (tCoFix mfix idx) args))
                    (tProj p (mkApps fn args)) T) ->

    (* C25. cumul_delta *)
    (forall Γ pb c decl body (isdecl : declared_constant Σ c decl) u,
        Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
        Ptyping Γ (tConst c u) decl.(cst_type)@[u] ->
        decl.(cst_body) = Some body ->
        Pcumul Γ pb (tConst c u) body@[u] decl.(cst_type)@[u]) ->

    (* C26. cumul_proj *)
    (forall Γ pb p args u arg T,
        Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
        Ptyping Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) T ->
        nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
        Pcumul Γ pb (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg T) ->

    (* C27. cumul_PI *)
    (forall Γ pb t u A,
        Σ ;;; Γ |- t : A -> Ptyping Γ t A ->
        Σ ;;; Γ |- u : A -> Ptyping Γ u A ->
        is_irrelevant TPΣ Σ Γ A ->
        Pcumul Γ pb t u A) ->

    (* C28. cumul_η_fun *)
    (forall Γ pb na t u A B,
        lift_typing1 TP Γ (j_vass na A) ->
        Σ ;;; Γ |- t : tProd na A B -> Ptyping Γ t (tProd na A B) ->
        Σ ;;; Γ |- u : tProd na A B -> Ptyping Γ u (tProd na A B) ->
        cumulT (Γ ,, vass na A) Conv
          (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 u) (tRel 0)) B ->
        Pcumul (Γ ,, vass na A) Conv
          (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 u) (tRel 0)) B ->
        Pcumul Γ pb t u (tProd na A B)) ->

    (* C29. cumul_η_record *)
    (forall Γ pb t u p mdecl idecl cdecl pdecl univ args,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        let ind := p.(proj_ind) in
        Σ ;;; Γ |- t : mkApps (tInd ind univ) args ->
        Ptyping Γ t (mkApps (tInd ind univ) args) ->
        Σ ;;; Γ |- u : mkApps (tInd ind univ) args ->
        Ptyping Γ u (mkApps (tInd ind univ) args) ->
        let nargs := mdecl.(ind_npars) in
        let build_record := tConstruct ind 0 univ in
        let get_proj x i _ := tProj (mkProjection ind nargs i) x in
        cumulT Γ Conv
          (mkApps build_record (args ++ mapi (get_proj t) (idecl.(ind_projs))))
          (mkApps build_record (args ++ mapi (get_proj u) (idecl.(ind_projs))))
          (mkApps (tInd ind univ) args) ->
        Pcumul Γ Conv
          (mkApps build_record (args ++ mapi (get_proj t) (idecl.(ind_projs))))
          (mkApps build_record (args ++ mapi (get_proj u) (idecl.(ind_projs))))
          (mkApps (tInd ind univ) args) ->
        Pcumul Γ pb t u (mkApps (tInd ind univ) args)) ->

    (forall Γ t T, Σ ;;; Γ |- t : T -> Ptyping Γ t T)
    × (forall Γ pb t u A, cumulT Γ pb t u A -> Pcumul Γ pb t u A).
  Proof.
    intros XRel XSort XProd XLam XLet XApp XConst XInd XConstruct XCase XProj
           XFix XCoFix XCumul.
    intros C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 C13 C14 C15 C16 C17 C18 C19
           C20 C21 C22 C23 C24 C25 C26 C27 C28 C29.
    apply typing_cumulSpec0_size_ind.
    - intros Γ t T d IHt IHc.
      destruct d;
        [ eapply XRel | eapply XSort | eapply XProd | eapply XLam | eapply XLet
        | eapply XApp | eapply XConst | eapply XInd | eapply XConstruct
        | eapply XCase | eapply XProj | eapply XFix | eapply XCoFix
        | eapply XCumul ];
        try solve [ fin IHt IHc ].
    - intros Γ pb t u A c IHt IHc.
      destruct c;
        [ eapply C1 | eapply C2 | eapply C3 | eapply C4 | eapply C5 | eapply C6
        | eapply C7 | eapply C8 | eapply C9 | eapply C10 | eapply C11
        | eapply C12 | eapply C13 | eapply C14 | eapply C15 | eapply C16
        | eapply C17 | eapply C18 | eapply C19 | eapply C20 | eapply C21
        | eapply C22 | eapply C23 | eapply C24 | eapply C25 | eapply C26
        | eapply C27 | eapply C28 | eapply C29 ];
        try solve [ fin IHt IHc ].
  Qed.

End CombinedInd.
