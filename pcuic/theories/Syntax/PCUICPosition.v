(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import RelationClasses ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction
     PCUICReflect PCUICEquality PCUICLiftSubst PCUICCases.

Import MRMonadNotation.

From Equations.Prop Require Import DepElim.
From Equations Require Import Equations.

Local Set Keyed Unification.

Set Default Goal Selector "!".

Inductive context_decl_choice :=
| choose_decl_body
| choose_decl_type.

Derive NoConfusion NoConfusionHom EqDec for context_decl_choice.

Definition context_choice := nat * context_decl_choice.

(* A choice is a local position.
   We define positions in a non dependent way to make it more practical.
 *)
(** An annotation carries three terms, so a position into a SPINE picks an
    index in the spine and then one of the three. *)
(** Every term an annotated node carries gets a choice of its own: an
    application's domain and codomain beside its head and its argument, a
    lambda's codomain beside its domain and its body, and a let's type beside
    its three other terms.  The arguments of a fully applied inductive type or
    constructor are plain terms, so one number picks one of them. *)
Inductive choice :=
| app_dom
| app_cod
| app_l
| app_r
| case_par (n : nat)
| case_pind (n : nat)
| case_preturn
| case_c
| case_brsbody (n : nat)
| proj_par (n : nat)
| ind_arg (n : nat)
| construct_arg (n : nat)
| proj_c
| fix_mfix_ty (n : nat)
| fix_mfix_bd (n : nat)
| cofix_mfix_ty (n : nat)
| cofix_mfix_bd (n : nat)
| lam_ty
| lam_cod
| lam_tm
| prod_l
| prod_r
| let_bd
| let_ty
| let_in
| let_ret
| array_def
| array_ty
| array_val (n : nat).

Derive NoConfusion NoConfusionHom EqDec for choice.

#[global]
Instance reflect_choice : ReflectEq choice :=
  let h := EqDec_ReflectEq choice in _.

Definition position := list choice.

Definition context_choice_term (Γ : context) (c : context_choice) : option term :=
  let '(decli, declc) := c in
  match nth_error Γ decli with
  | Some {| decl_body := body; decl_type := type |} =>
    match declc with
    | choose_decl_body => body
    | choose_decl_type => Some type
    end
  | None => None
  end.

Fixpoint validpos t (p : position) {struct p} :=
  match p with
  | [] => true
  | c :: p =>
    match c, t with
    | app_dom, tApp na sA sB A B u v => validpos A p
    | app_cod, tApp na sA sB A B u v => validpos B p
    | app_l, tApp na sA sB A B u v => validpos u p
    | app_r, tApp na sA sB A B u v => validpos v p
    | case_par par, tCase ci pr c brs =>
      match nth_error pr.(pparams) par with
      | Some par =>  validpos par p
      | None => false
      end
    | case_pind ind, tCase ci pr c brs =>
      match nth_error pr.(pindices) ind with
      | Some ind =>  validpos ind p
      | None => false
      end
    | case_preturn, tCase ci pr c brs => validpos pr.(preturn) p
    | case_c, tCase ci pr c brs => validpos c p
    | case_brsbody n, tCase ci pr c brs =>
        match nth_error brs n with
        | Some br => validpos br.(bbody) p
        | None => false
        end
    | proj_par n, tProj pr ui pars s c =>
        match nth_error pars n with
        | Some par => validpos par p
        | None => false
        end
    | proj_c, tProj pr ui pars s c => validpos c p
    | ind_arg n, tInd ind ui args =>
        match nth_error args n with
        | Some a => validpos a p
        | None => false
        end
    | construct_arg n, tConstruct ind k ui args =>
        match nth_error args n with
        | Some a => validpos a p
        | None => false
        end
    | fix_mfix_ty n, tFix mfix idx =>
        match nth_error mfix n with
        | Some d => validpos d.(dtype) p
        | None => false
        end
    | fix_mfix_bd n, tFix mfix idx =>
        match nth_error mfix n with
        | Some d => validpos d.(dbody) p
        | None => false
        end
    | cofix_mfix_ty n, tCoFix mfix idx =>
        match nth_error mfix n with
        | Some d => validpos d.(dtype) p
        | None => false
        end
    | cofix_mfix_bd n, tCoFix mfix idx =>
        match nth_error mfix n with
        | Some d => validpos d.(dbody) p
        | None => false
        end
    | lam_ty, tLambda na sA sB A B t => validpos A p
    | lam_cod, tLambda na sA sB A B t => validpos B p
    | lam_tm, tLambda na sA sB A B t => validpos t p
    | prod_l, tProd na sA sB A B => validpos A p
    | prod_r, tProd na sA sB A B => validpos B p
    | let_bd, tLetIn na sB b B t T => validpos b p
    | let_ty, tLetIn na sB b B t T => validpos B p
    | let_in, tLetIn na sB b B t T => validpos t p
    | let_ret, tLetIn na sB b B t T => validpos T p
    | array_def, tPrim (primArray; primArrayModel a) => validpos (array_default a) p
    | array_ty, tPrim (primArray; primArrayModel a) => validpos (array_type a) p
    | array_val n, tPrim (primArray; primArrayModel a) =>
      match nth_error (array_value a) n with
      | Some d => validpos d p
      | None => false
      end
    | _, _ => false
    end
  end.

Definition pos (t : term) := { p : position | validpos t p = true }.

Arguments exist {_ _} _ _.

Definition dapp_dom na sA sB A B u v (p : pos A) : pos (tApp na sA sB A B u v) :=
  exist (app_dom :: proj1_sig p) (proj2_sig p).

Definition dapp_cod na sA sB A B u v (p : pos B) : pos (tApp na sA sB A B u v) :=
  exist (app_cod :: proj1_sig p) (proj2_sig p).

Definition dapp_l na sA sB A B u v (p : pos u) : pos (tApp na sA sB A B u v) :=
  exist (app_l :: proj1_sig p) (proj2_sig p).

Definition dapp_r na sA sB A B u v (p : pos v) : pos (tApp na sA sB A B u v) :=
  exist (app_r :: proj1_sig p) (proj2_sig p).

Definition dcase_preturn ci pr c brs (p : pos pr.(preturn)) : pos (tCase ci pr c brs) :=
  exist (case_preturn :: proj1_sig p) (proj2_sig p).

Definition dcase_c ci pr c brs (p : pos c) : pos (tCase ci pr c brs) :=
  exist (case_c :: proj1_sig p) (proj2_sig p).

(** The conversion view walks indexed children of matches, saturated heads,
    projections and recursive blocks.  These lifts retain the lookup that
    identifies each child, so a recursive comparison can carry its position
    in the original annotated term. *)
Definition dcase_par ci pr c brs n par
    (selected : nth_error pr.(pparams) n = Some par) (p : pos par) :
    pos (tCase ci pr c brs).
Proof.
  refine (exist (case_par n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dcase_pind ci pr c brs n ind
    (selected : nth_error pr.(pindices) n = Some ind) (p : pos ind) :
    pos (tCase ci pr c brs).
Proof.
  refine (exist (case_pind n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dcase_brsbody ci pr c brs n br
    (selected : nth_error brs n = Some br) (p : pos br.(bbody)) :
    pos (tCase ci pr c brs).
Proof.
  refine (exist (case_brsbody n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dind_arg ind ui args n arg
    (selected : nth_error args n = Some arg) (p : pos arg) :
    pos (tInd ind ui args).
Proof.
  refine (exist (ind_arg n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dconstruct_arg ind k ui args n arg
    (selected : nth_error args n = Some arg) (p : pos arg) :
    pos (tConstruct ind k ui args).
Proof.
  refine (exist (construct_arg n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dproj_c pr ui pars s c (p : pos c) : pos (tProj pr ui pars s c) :=
  exist (proj_c :: proj1_sig p) (proj2_sig p).

Definition dproj_par pr ui pars s c n par
    (selected : nth_error pars n = Some par) (p : pos par) :
    pos (tProj pr ui pars s c).
Proof.
  refine (exist (proj_par n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dfix_ty mfix idx n d
    (selected : nth_error mfix n = Some d) (p : pos d.(dtype)) :
    pos (tFix mfix idx).
Proof.
  refine (exist (fix_mfix_ty n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dfix_bd mfix idx n d
    (selected : nth_error mfix n = Some d) (p : pos d.(dbody)) :
    pos (tFix mfix idx).
Proof.
  refine (exist (fix_mfix_bd n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dcofix_ty mfix idx n d
    (selected : nth_error mfix n = Some d) (p : pos d.(dtype)) :
    pos (tCoFix mfix idx).
Proof.
  refine (exist (cofix_mfix_ty n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dcofix_bd mfix idx n d
    (selected : nth_error mfix n = Some d) (p : pos d.(dbody)) :
    pos (tCoFix mfix idx).
Proof.
  refine (exist (cofix_mfix_bd n :: proj1_sig p) _).
  cbn. rewrite selected. exact (proj2_sig p).
Defined.

Definition dlam_ty na sA sB A B t (p : pos A) : pos (tLambda na sA sB A B t) :=
  exist (lam_ty :: proj1_sig p) (proj2_sig p).

Definition dlam_cod na sA sB A B t (p : pos B) : pos (tLambda na sA sB A B t) :=
  exist (lam_cod :: proj1_sig p) (proj2_sig p).

Definition dlam_tm na sA sB A B t (p : pos t) : pos (tLambda na sA sB A B t) :=
  exist (lam_tm :: proj1_sig p) (proj2_sig p).

Definition dprod_l na sA sB A B (p : pos A) : pos (tProd na sA sB A B) :=
  exist (prod_l :: proj1_sig p) (proj2_sig p).

Definition dprod_r na sA sB A B (p : pos B) : pos (tProd na sA sB A B) :=
  exist (prod_r :: proj1_sig p) (proj2_sig p).

Definition dlet_bd na sB b B t T (p : pos b) : pos (tLetIn na sB b B t T) :=
  exist (let_bd :: proj1_sig p) (proj2_sig p).

Definition dlet_ty na sB b B t T (p : pos B) : pos (tLetIn na sB b B t T) :=
  exist (let_ty :: proj1_sig p) (proj2_sig p).

Definition dlet_in na sB b B t T (p : pos t) : pos (tLetIn na sB b B t T) :=
  exist (let_in :: proj1_sig p) (proj2_sig p).

Definition dlet_ret na sB b B t T (p : pos T) : pos (tLetIn na sB b B t T) :=
  exist (let_ret :: proj1_sig p) (proj2_sig p).

Lemma eq_context_upto_context_choice_term Σ cmp_universe cmp_sort pb Γ Γ' c :
  eq_context_upto Σ cmp_universe cmp_sort pb Γ Γ' ->
  rel_option (eq_term_upto_univ Σ cmp_universe cmp_sort (match c.2 with
                                      | choose_decl_body => Conv
                                      | choose_decl_type => pb
                                      end) )
             (context_choice_term Γ c)
             (context_choice_term Γ' c).
Proof.
  intros eq.
  destruct c as (n&c).
  eapply eq_context_upto_nth_error with (ctx := Γ) (ctx' := Γ') (n := n) in eq.
  depelim eq; cbn in *.
  - rewrite H, H0.
    destruct e as (((?&?)&?)&?); cbn in *.
    destruct a, b; cbn in *.
    destruct c; auto.
    constructor; auto.
  - rewrite H, H0.
    constructor.
Qed.

Lemma eq_term_upto_valid_pos :
  forall {Σ u v p cmp_universe cmp_sort pb napp},
    validpos u p ->
    eq_term_upto_univ_napp Σ cmp_universe cmp_sort pb napp u v ->
    validpos v p.
Proof.
  intros Σ u v p cmp_universe cmp_sort pb napp vp e.
  induction p as [| c p ih ] in u, v, pb, napp, vp, e |- *.
  - reflexivity.
  - destruct c, u. all: try discriminate.
    all: try solve [
      dependent destruction e ; simpl ;
      eapply ih ; eauto
    ].
    (* A position into one of the lists of plain terms picks one term of it. *)
    + dependent destruction e. simpl in *.
      destruct (nth_error (pparams p0) n) as [par|] eqn:enth. 2: discriminate.
      destruct e as (epar & eind & esort & euinst & ectx & eret).
      eapply All2_nth_error_Some in epar as [par' [-> hpar]]; tea.
      eapply ih; eauto.
    + dependent destruction e. simpl in *.
      destruct (nth_error (pindices p0) n) as [ind|] eqn:enth. 2: discriminate.
      destruct e as (epar & eind & esort & euinst & ectx & eret).
      eapply All2_nth_error_Some in eind as [ind' [-> hind]]; tea.
      eapply ih; eauto.
    + dependent destruction e. simpl in *.
      eapply ih; eauto. apply e.
    + dependent destruction e. simpl in *.
      destruct nth_error eqn:nth; [|congruence].
      eapply All2_nth_error_Some in e1; eauto.
      destruct e1 as (?&->&_&eq).
      eauto.
    + dependent destruction e. simpl in *.
      destruct nth_error as [par|] eqn:enth. 2: discriminate.
      eapply All2_nth_error_Some in a as [par' [-> hpar]]; tea.
      eapply ih; eauto.
    (* The arguments of a fully applied inductive type or constructor. *)
    + dependent destruction e. simpl in *.
      destruct nth_error as [arg|] eqn:enth. 2: discriminate.
      eapply All2_nth_error_Some in a as [arg' [-> harg]]; tea.
      eapply ih; eauto.
    + dependent destruction e. simpl in *.
      destruct nth_error as [arg|] eqn:enth. 2: discriminate.
      eapply All2_nth_error_Some in a as [arg' [-> harg]]; tea.
      eapply ih; eauto.
    + dependent destruction e. simpl in *.
      destruct (nth_error mfix n) as [[na ty bo ra]|] eqn:e1. 2: discriminate.
      eapply All2_nth_error_Some in e; eauto.
      destruct e as (?&->&H&_).
      now eapply ih.
    + dependent destruction e. simpl in *.
      destruct (nth_error mfix n) as [[na ty bo ra]|] eqn:e1. 2: discriminate.
      eapply All2_nth_error_Some in e; eauto.
      destruct e as (?&->&_&H&_).
      now eapply ih.
    + dependent destruction e. simpl in *.
      destruct (nth_error mfix n) as [[na ty bo ra]|] eqn:e1. 2: discriminate.
      eapply All2_nth_error_Some in e; eauto.
      destruct e as (?&->&H&_).
      now eapply ih.
    + dependent destruction e. simpl in *.
      destruct (nth_error mfix n) as [[na ty bo ra]|] eqn:e1. 2: discriminate.
      eapply All2_nth_error_Some in e; eauto.
      destruct e as (?&->&_&H&_).
      now eapply ih.
    + depelim e. depelim o; eauto.
    + depelim e; depelim o; eauto.
    + depelim e. depelim o; eauto.
      cbn in vp. destruct (nth_error (array_value a) n) eqn:e'; try discriminate.
      cbn. eapply All2_nth_error_Some in a0 as [t' [-> ?]]; tea. eapply ih; tea.
Qed.

Lemma eq_term_valid_pos :
  forall `{cf : checker_flags} {Σ G u v p},
    validpos u p ->
    eq_term Σ G u v ->
    validpos v p.
Proof.
  intros cf Σ G u v p vp e.
  eapply eq_term_upto_valid_pos. all: eauto.
Qed.

Inductive positionR : position -> position -> Prop :=
| positionR_app_lr p q : positionR (app_r :: p) (app_l :: q)
| positionR_deep c p q : positionR p q -> positionR (c :: p) (c :: q)
| positionR_root c p : positionR (c :: p) [].

Derive Signature for positionR.

Definition posR {t} (p q : pos t) : Prop :=
  positionR (proj1_sig p) (proj1_sig q).

Definition root_pos (t : term) : pos t := exist [] eq_refl.

(** Every selected immediate child precedes the root, including children
    selected from the annotated nodes' argument and definition lists. *)
Lemma immediate_child_posR t c
    (selected : validpos t [c] = true) :
    posR (exist [c] selected) (root_pos t).
Proof. constructor. Qed.

(** Only [app_l] has another choice below it, namely [app_r]; below every
    other choice a position can only go DEEPER. *)
Lemma positionR_cons_inv c q1 q2 :
  c <> app_l ->
  positionR q1 (c :: q2) ->
  exists q1', q1 = c :: q1' /\ positionR q1' q2.
Proof.
  intros hc h. dependent destruction h.
  - exfalso. apply hc. reflexivity.
  - eexists. split; [reflexivity | assumption].
Qed.

(** Accessibility travels down ONE choice, and the same argument serves every
    choice a node offers: a position under [c] is reached only through [c],
    and being valid under [c] is the same question as being valid in the
    subterm [c] selects.  This is what saves writing the argument once per
    field of the annotated syntax. *)
Lemma Acc_posR_cons c t u :
  c <> app_l ->
  (forall q, validpos t (c :: q) = validpos u q) ->
  (forall p : pos u, Acc (@posR u) p) ->
  forall (q : position) (h : validpos t (c :: q) = true),
    Acc (@posR t) (exist (c :: q) h).
Proof.
  intros hc hv hacc.
  assert (forall (p : pos u) (h : validpos t (c :: proj1_sig p) = true),
            Acc (@posR t) (exist (c :: proj1_sig p) h)) as key.
  { intros p hp. specialize (hacc p).
    induction hacc as [p ih1 ih2] in hp |- *.
    constructor. intros [q hq] hlt.
    unfold posR in hlt. cbn in hlt.
    eapply positionR_cons_inv in hlt as [q' [eq hlt]]; tea. subst q.
    unshelve eapply (ih2 (exist q' _)); cbn.
    - rewrite <- hv. exact hq.
    - assumption. }
  intros q h. exact (key (exist q (eq_trans (eq_sym (hv q)) h)) h).
Qed.

(** The head of an application is the one place where a position can move
    SIDEWAYS, to the argument, so its accessibility needs the argument's. *)
Lemma Acc_posR_app_l na sA sB A B u v :
  (forall p : pos u, Acc (@posR u) p) ->
  (forall p : pos v, Acc (@posR v) p) ->
  forall (q : position) (h : validpos (tApp na sA sB A B u v) (app_l :: q) = true),
    Acc (@posR (tApp na sA sB A B u v)) (exist (app_l :: q) h).
Proof.
  intros hu hv.
  assert (forall (p : pos u)
            (h : validpos (tApp na sA sB A B u v) (app_l :: proj1_sig p) = true),
            Acc (@posR (tApp na sA sB A B u v)) (exist (app_l :: proj1_sig p) h)) as key.
  { intros p hp. specialize (hu p).
    induction hu as [p ih1 ih2] in hp |- *.
    constructor. intros [q hq] hlt.
    unfold posR in hlt. cbn in hlt.
    dependent destruction hlt.
    - now eapply (Acc_posR_cons app_r _ v).
    - unshelve eapply (ih2 (exist p0 _)); cbn; [exact hq | assumption]. }
  intros q h. exact (key (exist q h) h).
Qed.

(** A position is either the root or goes through one choice, and the root is
    the maximum, so accessibility follows from accessibility under a choice. *)
Lemma posR_Acc_cons t :
  (forall c q (e : validpos t (c :: q) = true), Acc (@posR t) (exist (c :: q) e)) ->
  forall p, Acc (@posR t) p.
Proof.
  intros h [q e]. destruct q as [| c q].
  - constructor. intros [p' e'] hlt.
    unfold posR in hlt. cbn in hlt.
    dependent destruction hlt. apply h.
  - apply h.
Qed.

Lemma posR_Acc :
  forall t p, Acc (@posR t) p.
Proof.
  intro t. induction t using term_forall_list_ind.
  all: apply posR_Acc_cons; intros c q e.
  all: destruct c; cbn in e; try discriminate.
  (* Every choice but [app_l] goes straight down, at a product, a lambda, a
     let and an application alike. *)
  1-11, 13: now (eapply Acc_posR_cons; [discriminate | intro; reflexivity | assumption]).
  1: now eapply Acc_posR_app_l.
  (* The arguments of a fully applied inductive type, then of a constructor. *)
  - case_eq (nth_error args n).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros arg enth.
    eapply All_nth_error in X as iharg. 2: exact enth.
    eapply (Acc_posR_cons _ _ arg).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - case_eq (nth_error args n0).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros arg enth.
    eapply All_nth_error in X as iharg. 2: exact enth.
    eapply (Acc_posR_cons _ _ arg).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - destruct X as [IHpars [IHinds [IHctx IHpred]]].
    case_eq (nth_error (pparams p) n).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros par enth.
    eapply All_nth_error in IHpars as ihpar. 2: exact enth.
    eapply (Acc_posR_cons _ _ par).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - destruct X as [IHpars [IHinds [IHctx IHpred]]].
    case_eq (nth_error (pindices p) n).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros idx enth.
    eapply All_nth_error in IHinds as ihind. 2: exact enth.
    eapply (Acc_posR_cons _ _ idx).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - destruct X as [IHpars [IHinds [IHctx IHpred]]].
    now eapply Acc_posR_cons; [discriminate | intro; reflexivity | assumption].
  - now eapply Acc_posR_cons; [discriminate | intro; reflexivity | assumption].
  - case_eq (nth_error l n).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros br enth.
    eapply All_nth_error in X0 as ihbr. 2: exact enth.
    eapply (Acc_posR_cons _ _ br.(bbody)).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    apply ihbr.
  - case_eq (nth_error pars n).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros par enth.
    eapply All_nth_error in X as ihpar. 2: exact enth.
    eapply (Acc_posR_cons _ _ par).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - now eapply Acc_posR_cons; [discriminate | intro; reflexivity | assumption].
  - case_eq (nth_error m n0).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros d enth.
    eapply All_nth_error in X as ihd. 2: exact enth.
    destruct ihd as [hty hbd].
    eapply (Acc_posR_cons _ _ d.(dtype)).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - case_eq (nth_error m n0).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros d enth.
    eapply All_nth_error in X as ihd. 2: exact enth.
    destruct ihd as [hty hbd].
    eapply (Acc_posR_cons _ _ d.(dbody)).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - case_eq (nth_error m n0).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros d enth.
    eapply All_nth_error in X as ihd. 2: exact enth.
    destruct ihd as [hty hbd].
    eapply (Acc_posR_cons _ _ d.(dtype)).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - case_eq (nth_error m n0).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros d enth.
    eapply All_nth_error in X as ihd. 2: exact enth.
    destruct ihd as [hty hbd].
    eapply (Acc_posR_cons _ _ d.(dbody)).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
  - destruct p as [? []]; cbn in e; try discriminate.
    cbn in X. eapply Acc_posR_cons; [discriminate | intro; reflexivity | apply X].
  - destruct p as [? []]; cbn in e; try discriminate.
    cbn in X. eapply Acc_posR_cons; [discriminate | intro; reflexivity | apply X].
  - destruct p as [? []]; cbn in e; try discriminate.
    cbn in X. destruct X as [_ [_ X]].
    case_eq (nth_error (array_value a) n).
    2:{ intro h. pose proof e as hh. rewrite h in hh. discriminate. }
    intros w enth.
    eapply All_nth_error in X as ihw. 2: exact enth.
    eapply (Acc_posR_cons _ _ w).
    1: discriminate.
    1: intro; cbn; now rewrite enth.
    assumption.
Qed.

Fixpoint atpos t (p : position) {struct p} : term :=
  match p with
  | [] => t
  | c :: p =>
    match c, t with
    | app_dom, tApp na sA sB A B u v => atpos A p
    | app_cod, tApp na sA sB A B u v => atpos B p
    | app_l, tApp na sA sB A B u v => atpos u p
    | app_r, tApp na sA sB A B u v => atpos v p
    | case_par n, tCase ci pr c brs =>
      match nth_error pr.(pparams) n with
      | Some par => atpos par p
      | None => tRel 0
      end
    | case_pind n, tCase ci pr c brs =>
      match nth_error pr.(pindices) n with
      | Some ind => atpos ind p
      | None => tRel 0
      end
    | case_preturn, tCase ci pr c brs => atpos pr.(preturn) p
    | case_c, tCase ci pr c brs => atpos c p
    | case_brsbody n, tCase ci pr c brs =>
        match nth_error brs n with
        | Some br => atpos br.(bbody) p
        | None => tRel 0
        end
    | proj_par n, tProj pr ui pars s c =>
        match nth_error pars n with
        | Some par => atpos par p
        | None => tRel 0
        end
    | proj_c, tProj pr ui pars s c => atpos c p
    | ind_arg n, tInd ind ui args =>
        match nth_error args n with
        | Some a => atpos a p
        | None => tRel 0
        end
    | construct_arg n, tConstruct ind k ui args =>
        match nth_error args n with
        | Some a => atpos a p
        | None => tRel 0
        end
    | fix_mfix_ty n, tFix mfix idx =>
        match nth_error mfix n with
        | Some d => atpos d.(dtype) p
        | None => tRel 0
        end
    | fix_mfix_bd n, tFix mfix idx =>
        match nth_error mfix n with
        | Some d => atpos d.(dbody) p
        | None => tRel 0
        end
    | cofix_mfix_ty n, tCoFix mfix idx =>
        match nth_error mfix n with
        | Some d => atpos d.(dtype) p
        | None => tRel 0
        end
    | cofix_mfix_bd n, tCoFix mfix idx =>
        match nth_error mfix n with
        | Some d => atpos d.(dbody) p
        | None => tRel 0
        end
    | lam_ty, tLambda na sA sB A B t => atpos A p
    | lam_cod, tLambda na sA sB A B t => atpos B p
    | lam_tm, tLambda na sA sB A B t => atpos t p
    | prod_l, tProd na sA sB A B => atpos A p
    | prod_r, tProd na sA sB A B => atpos B p
    | let_bd, tLetIn na sB b B t T => atpos b p
    | let_ty, tLetIn na sB b B t T => atpos B p
    | let_in, tLetIn na sB b B t T => atpos t p
    | let_ret, tLetIn na sB b B t T => atpos T p
    | array_def, tPrim (primArray; primArrayModel a) => atpos a.(array_default) p
    | array_ty, tPrim (primArray; primArrayModel a) => atpos a.(array_type) p
    | array_val n, tPrim (primArray; primArrayModel a) =>
      match nth_error a.(array_value) n with
      | Some v => atpos v p
      | None => tRel 0
      end
    | _, _ => tRel 0
    end
  end.

Lemma atpos_dcase_par ci pr c brs n par selected (p : pos par) :
  atpos (tCase ci pr c brs)
    (proj1_sig (dcase_par ci pr c brs n par selected p)) =
  atpos par (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dcase_pind ci pr c brs n ind selected (p : pos ind) :
  atpos (tCase ci pr c brs)
    (proj1_sig (dcase_pind ci pr c brs n ind selected p)) =
  atpos ind (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dcase_brsbody ci pr c brs n br selected (p : pos br.(bbody)) :
  atpos (tCase ci pr c brs)
    (proj1_sig (dcase_brsbody ci pr c brs n br selected p)) =
  atpos br.(bbody) (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dind_arg ind ui args n arg selected (p : pos arg) :
  atpos (tInd ind ui args)
    (proj1_sig (dind_arg ind ui args n arg selected p)) =
  atpos arg (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dconstruct_arg ind k ui args n arg selected (p : pos arg) :
  atpos (tConstruct ind k ui args)
    (proj1_sig (dconstruct_arg ind k ui args n arg selected p)) =
  atpos arg (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dproj_par pr ui pars s c n par selected (p : pos par) :
  atpos (tProj pr ui pars s c)
    (proj1_sig (dproj_par pr ui pars s c n par selected p)) =
  atpos par (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dfix_ty mfix idx n d selected (p : pos d.(dtype)) :
  atpos (tFix mfix idx)
    (proj1_sig (dfix_ty mfix idx n d selected p)) =
  atpos d.(dtype) (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dfix_bd mfix idx n d selected (p : pos d.(dbody)) :
  atpos (tFix mfix idx)
    (proj1_sig (dfix_bd mfix idx n d selected p)) =
  atpos d.(dbody) (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dcofix_ty mfix idx n d selected (p : pos d.(dtype)) :
  atpos (tCoFix mfix idx)
    (proj1_sig (dcofix_ty mfix idx n d selected p)) =
  atpos d.(dtype) (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma atpos_dcofix_bd mfix idx n d selected (p : pos d.(dbody)) :
  atpos (tCoFix mfix idx)
    (proj1_sig (dcofix_bd mfix idx n d selected p)) =
  atpos d.(dbody) (proj1_sig p).
Proof. cbn. now rewrite selected. Qed.

Lemma poscat_atpos :
  forall t p q, atpos t (p ++ q) = atpos (atpos t p) q.
Proof.
  assert (forall p, atpos (tRel 0) p = tRel 0) as hh.
  { intros p. destruct p.
    - reflexivity.
    - destruct c ; reflexivity.
  }
  intros t p q.
  revert t q. induction p ; intros t q.
  - cbn. reflexivity.
  - destruct t ; destruct a.
    all: try solve [ rewrite hh ; reflexivity ].
    all: try apply IHp.
    (* The arguments of the two fully applied nodes, the two lists of a
       predicate, a projection's parameters, the two fields of a definition and
       an array's values all go through [nth_error]. *)
    1-10: (simpl; destruct nth_error; [apply IHp | rewrite hh; reflexivity]).
    all: destruct prim as [? []]; simpl; try solve [now rewrite hh].
    1-2: now rewrite IHp.
    destruct nth_error eqn:e.
    * now rewrite IHp.
    * now rewrite hh.
Qed.

Lemma poscat_valid :
  forall t p q,
    validpos t p ->
    validpos (atpos t p) q ->
    validpos t (p ++ q).
Proof.
  intros t p q hp hq.
  revert t q hp hq.
  induction p ; intros t q hp hq.
  - assumption.
  - destruct t ; destruct a.
    all: try noconf hp.
    all: try (apply IHp ; assumption).
    all: simpl in *;
      repeat
        match goal with
        | [prim: prim_val |- _] => destruct prim as [? []]
        | [H: context[nth_error ?a ?b] |- _] =>
          destruct (nth_error a b); [|discriminate]
        | [H: context[context_choice_term ?a ?b] |- _] =>
          destruct (context_choice_term a b); [|discriminate]
        end;
      auto.
Qed.

Lemma positionR_poscat :
  forall p q1 q2,
    positionR q1 q2 ->
    positionR (p ++ q1) (p ++ q2).
Proof.
  intro p. induction p ; intros q1 q2 h.
  - assumption.
  - cbn. constructor. eapply IHp. assumption.
Qed.

Lemma atpos_assoc :
  forall t p q,
    atpos (atpos t p) q = atpos t (p ++ q).
Proof.
  intros t p q. revert t q.
  induction p ; intros t q.
  - reflexivity.
  - destruct a, t.
    all: simpl.
    all: try apply IHp.
    all: destruct q ; try reflexivity.
    all: try (destruct c ; reflexivity).
    all:
      repeat
        match goal with
        | [prim: prim_val |- _] => destruct prim as [? []]
        | |- context[nth_error ?a ?b] =>
          destruct (nth_error a b); auto
        | |- context[context_choice_term ?a ?b] =>
          destruct (context_choice_term a b); auto
        end.
    all: rewrite ?app_nil_r.
    all: simpl; auto.
    all: try solve [destruct c; auto]; try solve [destruct c0; auto].
    all: rewrite <- IHp; auto.
Qed.

Lemma positionR_trans : Transitive positionR.
Proof.
  intros p q r h1 h2.
  revert r h2.
  induction h1 ; intros r h2.
  - dependent induction h2.
    + constructor.
    + constructor.
  - dependent induction h2.
    + constructor.
    + constructor. eapply IHh1. assumption.
    + constructor.
  - dependent induction h2.
Qed.

Lemma posR_trans :
  forall t, Transitive (@posR t).
Proof.
  intros t p q r h1 h2.
  eapply positionR_trans ; eassumption.
Qed.

Lemma positionR_poscat_nonil :
  forall p q, q <> [] -> positionR (p ++ q) p.
Proof.
  intros p q e.
  revert q e.
  induction p ; intros q e.
  - destruct q ; nodec.
    exfalso. apply e. reflexivity.
  - cbn. constructor. apply IHp. assumption.
Qed.

(* Hole in fixpoint definition *)
Variant def_hole :=
| def_hole_type (dname : aname) (dbody : term) (rarg : nat) (dsort : sort)
| def_hole_body (dname : aname) (dtype : term) (rarg : nat) (dsort : sort).

Definition mfix_hole := mfixpoint * def_hole * mfixpoint.

(* Represents a context_decl with a hole in it *)
Variant context_decl_hole : Type :=
| decl_hole_type (na : aname) (body : option term) (s : sort)
| decl_hole_body (na : aname) (type : term) (s : sort).

(* Represents a context with a hole in it *)
Definition context_hole := context * context_decl_hole * context.

(** A hole in a LIST of plain terms: the predicate's parameters and indices
    and a projection's parameters are such lists, since the type they are the
    arguments of is a fully applied [tInd] node. *)
Definition spine_hole := list term * list term.

Definition fill_spine_hole '((l1, l2) : spine_hole) (t : term) : list term :=
  l1 ++ (t :: l2).

Variant predicate_hole :=
| pred_hole_params
    (params : spine_hole)
    (pindices : list term)
    (psort : sort)
    (puinst : Instance.t)
    (pcontext : context)
    (preturn : term)
| pred_hole_indices
    (pparams : list term)
    (indices : spine_hole)
    (psort : sort)
    (puinst : Instance.t)
    (pcontext : context)
    (preturn : term)
| pred_hole_return
    (pparams : list term)
    (pindices : list term)
    (psort : sort)
    (puinst : Instance.t)
    (pcontext : context).

Variant branch_hole :=
| branch_hole_body (bcontext : context).

Definition branches_hole := list (branch term) * branch_hole * list (branch term).

(* Represents a non-nested term with a hole in it *)
Variant stack_entry : Type :=
(** The hole is in the HEAD, and what surrounds it is exactly one annotation. *)
| App_l (a : app_annot)
| App_r (na : aname) (sA sB : sort) (A B u : term) (* Hole in arg *)
| App_dom (na : aname) (sA sB : sort) (B u v : term) (* Hole in the domain *)
| App_cod (na : aname) (sA sB : sort) (A u v : term) (* Hole in the codomain *)
| Fix_app (* Hole in last arg *)
    (mfix : mfixpoint) (idx : nat) (args : list app_annot)
    (na : aname) (sA sB : sort) (A B : term)
| Fix (mfix : mfix_hole) (idx : nat)
| CoFix_app (* Hole in last arg *)
    (mfix : mfixpoint) (idx : nat) (args : list app_annot)
    (na : aname) (sA sB : sort) (A B : term)
| CoFix (mfix : mfix_hole) (idx : nat)
| Case_pred (* Hole in predicate *)
    (ci : case_info)
    (p : predicate_hole)
    (c : term)
    (brs : list (branch term))
| Case_discr (* Hole in scrutinee *)
    (ci : case_info)
    (p : predicate term)
    (brs : list (branch term))
| Case_branch (* Hole in branch *)
    (ci : case_info)
    (p : predicate term)
    (c : term)
    (brs : branches_hole)
| Proj (* Hole in projectee *)
    (p : projection) (ui : Instance.t) (pars : list term) (s : sort)
| Proj_par (* Hole in one of the parameters *)
    (p : projection) (ui : Instance.t) (pars : spine_hole) (s : sort) (c : term)
| Prod_l (na : aname) (sA sB : sort) (B : term)
| Prod_r (na : aname) (sA sB : sort) (A : term)
| Lambda_ty (na : aname) (sA sB : sort) (B b : term)
| Lambda_cod (na : aname) (sA sB : sort) (A b : term)
| Lambda_bd (na : aname) (sA sB : sort) (A B : term)
| LetIn_bd (na : aname) (sB : sort) (B t T : term)
| LetIn_ty (na : aname) (sB : sort) (b t T : term)
| LetIn_in (na : aname) (sB : sort) (b B T : term)
| LetIn_ret (na : aname) (sB : sort) (b B t : term)
| PrimArray_ty (l : Universe.t) (l : list term) (def : term)
| PrimArray_def (l : Universe.t) (l : list term) (ty : term)
(* Hole in one of the values *)
| PrimArray_val (l : Universe.t) (bef : list term) (after : list term) (def : term) (ty : term).

Definition stack := list stack_entry.

Derive NoConfusion for def_hole context_decl_hole predicate_hole
  branch_hole stack_entry.

#[global]
Instance EqDec_def_hole : EqDec def_hole.
Proof. intros ? ?; decide equality; apply eq_dec. Defined.

#[global]
Instance EqDec_context_decl_hole : EqDec context_decl_hole.
Proof. intros ? ?; decide equality; apply eq_dec. Defined.

#[global]
Instance EqDec_predicate_hole : EqDec predicate_hole.
Proof. intros ? ?; decide equality; apply eq_dec. Defined.

#[global]
Instance EqDec_branch_hole : EqDec branch_hole.
Proof. intros ? ?; decide equality; apply eq_dec. Defined.

#[global]
Instance EqDec_stack_entry : EqDec stack_entry.
Proof. intros ? ?; decide equality; apply eq_dec. Defined.

#[global]
Instance reflect_stack : ReflectEq stack :=
  let h := EqDec_ReflectEq stack in _.

Definition fill_mfix_hole '((mfix1, m, mfix2) : mfix_hole) (t : term) : mfixpoint :=
  let def :=
      match m with
      | def_hole_type dname dbody rarg dsort =>
        {| dname := dname;
           dtype := t;
           dbody := dbody;
           rarg := rarg;
           dsort := dsort |}
      | def_hole_body dname dtype rarg dsort =>
        {| dname := dname;
           dtype := dtype;
           dbody := t;
           rarg := rarg;
           dsort := dsort |}
      end in
  mfix1 ++ (def :: mfix2).

Definition fill_context_hole '((ctx1, decl, ctx2) : context_hole) (t : term) : context :=
  let decl :=
      match decl with
      | decl_hole_type na body s =>
        {| decl_name := na; decl_body := body; decl_type := t; decl_sort := s |}
      | decl_hole_body na type s =>
        {| decl_name := na; decl_body := Some t; decl_type := type; decl_sort := s |}
      end in
  ctx1 ,,, [decl] ,,, ctx2.

Definition fill_predicate_hole (p : predicate_hole) (t : term) : predicate term :=
  match p with
  | pred_hole_params params pindices psort puinst pcontext preturn =>
    {| pparams := fill_spine_hole params t;
       pindices := pindices;
       psort := psort;
       puinst := puinst;
       pcontext := pcontext;
       preturn := preturn |}
  | pred_hole_indices pparams indices psort puinst pcontext preturn =>
    {| pparams := pparams;
       pindices := fill_spine_hole indices t;
       psort := psort;
       puinst := puinst;
       pcontext := pcontext;
       preturn := preturn |}
  | pred_hole_return pparams pindices psort puinst pcontext =>
    {| pparams := pparams;
       pindices := pindices;
       psort := psort;
       puinst := puinst;
       pcontext := pcontext;
       preturn := t |}
  end.

Definition fill_branches_hole '((brs1, br, brs2) : branches_hole) (t : term) : list (branch term) :=
  let br :=
      match br with
      | branch_hole_body bcontext =>
        {| bcontext := bcontext; bbody := t |}
      end in
  brs1 ++ (br :: brs2).

Definition fill_hole (t : term) (se : stack_entry) : term :=
  match se with
  | App_l a => mkApp a t
  | App_r na sA sB A B u => tApp na sA sB A B u t
  | App_dom na sA sB B u v => tApp na sA sB t B u v
  | App_cod na sA sB A u v => tApp na sA sB A t u v
  | Fix_app mfix idx args na sA sB A B =>
    tApp na sA sB A B (mkApps (tFix mfix idx) args) t
  | Fix mfix idx => tFix (fill_mfix_hole mfix t) idx
  | CoFix_app mfix idx args na sA sB A B =>
    tApp na sA sB A B (mkApps (tCoFix mfix idx) args) t
  | CoFix mfix idx => tCoFix (fill_mfix_hole mfix t) idx
  | Case_pred ci p c brs => tCase ci (fill_predicate_hole p t) c brs
  | Case_discr ci p brs => tCase ci p t brs
  | Case_branch ci p c brs => tCase ci p c (fill_branches_hole brs t)
  | Proj p ui pars s => tProj p ui pars s t
  | Proj_par p ui pars s c => tProj p ui (fill_spine_hole pars t) s c
  | Prod_l na sA sB B => tProd na sA sB t B
  | Prod_r na sA sB A => tProd na sA sB A t
  | Lambda_ty na sA sB B b => tLambda na sA sB t B b
  | Lambda_cod na sA sB A b => tLambda na sA sB A t b
  | Lambda_bd na sA sB A B => tLambda na sA sB A B t
  | LetIn_bd na sB B u T => tLetIn na sB t B u T
  | LetIn_ty na sB b u T => tLetIn na sB b t u T
  | LetIn_in na sB b B T => tLetIn na sB b B t T
  | LetIn_ret na sB b B u => tLetIn na sB b B u t
  | PrimArray_def l v ty => tPrim (primArray; primArrayModel {| array_universe := l; array_value := v; array_default := t; array_type := ty |})
  | PrimArray_ty l v def => tPrim (primArray; primArrayModel {| array_universe := l; array_value := v; array_default := def; array_type := t |})
  | PrimArray_val l bef after def ty => tPrim (primArray; primArrayModel {| array_universe := l; array_value := bef ++ (t :: after); array_default := def; array_type := ty |})
  end.

(* Not using fold_left here to get the right unfolding behavior *)
Fixpoint zipc (t : term) (stack : stack) : term :=
  match stack with
  | [] => t
  | se :: stack => zipc (fill_hole t se) stack
  end.

Definition zip (t : term * stack) : term := zipc (fst t) (snd t).

Tactic Notation "zip" "fold" "in" hyp(h) :=
  lazymatch type of h with
  | context C[ zipc ?t ?π ] =>
    let C' := context C[ zip (t,π) ] in
    change C' in h
  end.

Tactic Notation "zip" "fold" :=
  lazymatch goal with
  | |- context C[ zipc ?t ?π ] =>
    let C' := context C[ zip (t,π) ] in
    change C'
  end.

(* TODO Tail-rec version *)
(* Get the arguments out of a stack *)
Fixpoint decompose_stack (π : stack) : list app_annot × stack :=
  match π with
  | App_l u :: π => let '(l,π) := decompose_stack π in (u :: l, π)
  | _ => ([], π)
  end.

(* TODO Tail-rec *)
Definition appstack (l : list app_annot) (π : stack) : stack :=
  map App_l l ++ π.

Lemma decompose_stack_eq :
  forall π l ρ,
    decompose_stack π = (l, ρ) ->
    π = appstack l ρ.
Proof.
  intros π l ρ eq.
  revert l ρ eq. induction π ; intros l ρ eq.
  - noconf eq; auto.
  - cbn in *.
    destruct decompose_stack.
    destruct a; noconf eq; cbn in *; auto.
    f_equal.
    eauto.
Qed.

Lemma decompose_stack_not_app :
  forall π l u ρ,
    decompose_stack π = (l, App_l u :: ρ) -> False.
Proof.
  intros π l u ρ eq.
  revert u l ρ eq. induction π ; intros u l ρ eq.
  - noconf eq.
  - cbn in eq.
    destruct decompose_stack.
    destruct a; noconf eq; cbn in *; auto.
    eauto.
Qed.

Lemma zipc_appstack :
  forall {t args ρ},
    zipc t (appstack args ρ) = zipc (mkApps t args) ρ.
Proof.
  intros t args ρ. revert t ρ. induction args ; intros t ρ.
  - cbn. reflexivity.
  - cbn. apply IHargs.
Qed.

Lemma decompose_stack_appstack :
  forall l ρ,
    decompose_stack (appstack l ρ) =
    (l ++ fst (decompose_stack ρ), snd (decompose_stack ρ)).
Proof.
  intros l. induction l ; intros ρ.
  - cbn. destruct (decompose_stack ρ). reflexivity.
  - cbn. rewrite IHl. reflexivity.
Qed.

Fixpoint decompose_stack_at π n : option (list app_annot * app_annot * stack) :=
  match π with
  | App_l u :: π =>
    match n with
    | 0 => ret ([], u, π)
    | S n =>
      r <- decompose_stack_at π n ;;
        let '(l, v, π) := r in
        ret (u :: l, v, π)
    end
  | _ => None
  end.

Lemma decompose_stack_at_eq :
  forall π n l u ρ,
    decompose_stack_at π n = Some (l,u,ρ) ->
    π = appstack l (App_l u :: ρ).
Proof.
  intros π n l u ρ h.
  induction π in n, l, u, ρ, h |- *.
  - noconf h.
  - cbn in h.
    destruct n as [|n].
    + destruct a; noconf h; auto.
    + specialize (IHπ n).
      destruct decompose_stack_at.
      * destruct p as ((?&?)&?).
        destruct a; noconf h.
        cbn.
        f_equal; eauto.
      * destruct a; noconf h.
Qed.

Lemma decompose_stack_at_length :
  forall π n l u ρ,
    decompose_stack_at π n = Some (l,u,ρ) ->
    #|l| = n.
Proof.
  intros π n l u ρ h.
  induction π in n, l, u, ρ, h |- *.
  - noconf h.
  - cbn in h.
    destruct n as [|n].
    + destruct a; noconf h; auto.
    + specialize (IHπ n).
      destruct decompose_stack_at.
      * destruct p as ((?&?)&?).
        destruct a; noconf h.
        cbn.
        f_equal; eauto.
      * destruct a; noconf h.
Qed.

(* TODO Find a better place for this. *)
(* The current fix_context asks for too much information. *)
Definition fix_context_alt (l : list ((aname × sort) × term)) : context :=
  List.rev (mapi (fun i d => vass d.1.1 d.1.2 (lift0 i d.2)) l).

(** A definition's signature now carries the SORT of its type, since
    [fix_context] builds a [vass] out of it. *)
Definition def_sig (d : def Sort.t term) : (aname × sort) × term :=
  (d.(dname), d.(dsort), d.(dtype)).

Lemma fix_context_fix_context_alt :
  forall m,
    fix_context m = fix_context_alt (map def_sig m).
Proof.
  intros m.
  unfold fix_context_alt, fix_context.
  f_equal. rewrite mapi_map. eapply mapi_ext.
  intros i [na ty bo ra s]. simpl. reflexivity.
Qed.

Definition mfix_hole_context '((mfix1, def, mfix2) : mfix_hole) : context :=
  match def with
  | def_hole_type _ _ _ _ => []
  | def_hole_body na ty _ s =>
    fix_context_alt (map def_sig mfix1 ++ (na, s, ty) :: map def_sig mfix2)
  end.

Definition context_hole_context '((ctx1, decl, ctx2) : context_hole) : context :=
  ctx1.

Definition predicate_hole_context (p : predicate_hole) : context :=
  match p with
  | pred_hole_params _ _ _ _ _ _ => []
  | pred_hole_indices _ _ _ _ _ _ => []
  | pred_hole_return pparams _ _ puinst pcontext =>
    inst_case_context pparams puinst pcontext
  end.

Definition branches_hole_context p '((brs1, br, brs2) : branches_hole) : context :=
  match br with
  | branch_hole_body bcontext =>
    inst_case_context p.(pparams) p.(puinst) bcontext
  end.

Definition stack_entry_context (se : stack_entry) : context :=
  match se with
  | Fix mfix idx => mfix_hole_context mfix
  | CoFix mfix idx => mfix_hole_context mfix
  | Case_pred ci p c brs => predicate_hole_context p
  | Case_branch ci p c brs => branches_hole_context p brs
  | App_cod na sA sB A u v => [vass na sA A]
  | Prod_r na sA sB A => [vass na sA A]
  | Lambda_cod na sA sB A b => [vass na sA A]
  | Lambda_bd na sA sB A B => [vass na sA A]
  | LetIn_in na sB b B T => [vdef na sB b B]
  | LetIn_ret na sB b B t => [vdef na sB b B]
  | _ => []
  end.

Definition stack_context : stack -> context :=
  flat_map stack_entry_context.

Lemma stack_context_appstack :
  forall {π args},
    stack_context (appstack args π) = stack_context π.
Proof.
  intros π args.
  revert π. induction args ; intros π.
  - reflexivity.
  - simpl. apply IHargs.
Qed.

Definition closedn_mfix_hole k '((mfix1, m, mfix2) : mfix_hole) : bool :=
  let k' := (k + #|mfix1| + 1 + #|mfix2|) in
  let def :=
      match m with
      | def_hole_type dname dbody rarg dsort =>
        closedn k' dbody
      | def_hole_body dname dtype rarg dsort =>
        closedn k dtype
      end in
  [&& forallb (test_def (closedn k) (closedn k')) mfix1,
      def & forallb (test_def (closedn k) (closedn k')) mfix2].

Definition closedn_context_hole k '((ctx1, decl, ctx2) : context_hole) : bool :=
  let decl :=
      match decl with
      | decl_hole_type na body s => option_default (closedn (k + #|ctx1|)) body true
      | decl_hole_body na type s => closedn (k + #|ctx1|) type
      end in
  [&& closedn_ctx k ctx1, decl & closedn_ctx (k + S #|ctx1|) ctx2].

(** The two terms of an annotation the hole does not sit in.  The codomain is
    the one that lives under the annotation's binder. *)
Definition closedn_spine_hole k '((l1, l2) : spine_hole) : bool :=
  forallb (closedn k) l1 && forallb (closedn k) l2.

Definition spine_hole_length '((l1, l2) : spine_hole) : nat :=
  #|l1| + 1 + #|l2|.

Definition closedn_predicate_hole k (p : predicate_hole) : bool :=
  match p with
  | pred_hole_params params pindices psort puinst pcontext preturn =>
    [&& closedn_spine_hole k params,
        forallb (closedn k) pindices,
        closedn_ctx (spine_hole_length params) pcontext &
        closedn (k + #|pcontext|) preturn]
  | pred_hole_indices pparams indices psort puinst pcontext preturn =>
    [&& forallb (closedn k) pparams,
        closedn_spine_hole k indices,
        closedn_ctx #|pparams| pcontext &
        closedn (k + #|pcontext|) preturn]
  | pred_hole_return pparams pindices psort puinst pcontext =>
    [&& forallb (closedn k) pparams,
        forallb (closedn k) pindices & closedn_ctx #|pparams| pcontext]
  end.

Definition predicate_hole_pars (p : predicate_hole) : nat :=
  match p with
  | pred_hole_params params _ _ _ _ _ => spine_hole_length params
  | pred_hole_indices pparams _ _ _ _ _ => #|pparams|
  | pred_hole_return pparams _ _ _ _ => #|pparams|
  end.

Definition closedn_branches_hole k (pred : predicate term) '((brs1, br, brs2) : branches_hole) : bool :=
  let br :=
      match br with
      | branch_hole_body bcontext => closedn_ctx #|pparams pred| bcontext
      end in
  [&& test_branches_k pred closedn k brs1, br &
      test_branches_k pred closedn k brs2].

Definition test_branch_k_pars ppars (p : nat -> term -> bool) k (b : branch term) :=
  test_context_k p ppars b.(bcontext) && p (#|b.(bcontext)| + k) b.(bbody).

Abbreviation test_branches_k_pars p test k brs :=
  (List.forallb (test_branch_k_pars p test k) brs).

Definition closedn_stack_entry k se :=
  match se with
  | App_l a => closedn k a.(aa_dom) && closedn (S k) a.(aa_cod) && closedn k a.(aa_arg)
  | App_r na sA sB A B u => closedn k A && closedn (S k) B && closedn k u
  | App_dom na sA sB B u v => closedn (S k) B && closedn k u && closedn k v
  | App_cod na sA sB A u v => closedn k A && closedn k u && closedn k v
  | Fix_app mfix idx args na sA sB A B =>
    closedn k A && closedn (S k) B && closedn k (mkApps (tFix mfix idx) args)
  | Fix mfix idx => closedn_mfix_hole k mfix
  | CoFix_app mfix idx args na sA sB A B =>
    closedn k A && closedn (S k) B && closedn k (mkApps (tCoFix mfix idx) args)
  | CoFix mfix idx => closedn_mfix_hole k mfix
  | Case_pred ci p c brs =>
    [&& closedn_predicate_hole k p, closedn k c &
        test_branches_k_pars (predicate_hole_pars p) closedn k brs]
  | Case_discr ci p brs =>
    test_predicate_k xpredT closedn k p && test_branches_k p closedn k brs
  | Case_branch ci p c brs =>
    [&& test_predicate_k xpredT closedn k p, closedn k c &
        closedn_branches_hole k p brs]
  | Proj p ui pars s => forallb (closedn k) pars
  | Proj_par p ui pars s c => closedn_spine_hole k pars && closedn k c
  | Prod_l na sA sB B => closedn (S k) B
  | Prod_r na sA sB A => closedn k A
  | Lambda_ty na sA sB B b => closedn (S k) B && closedn (S k) b
  | Lambda_cod na sA sB A b => closedn k A && closedn (S k) b
  | Lambda_bd na sA sB A B => closedn k A && closedn (S k) B
  | LetIn_bd na sB B u T => closedn k B && closedn (S k) u && closedn (S k) T
  | LetIn_ty na sB b u T => closedn k b && closedn (S k) u && closedn (S k) T
  | LetIn_in na sB b B T => closedn k b && closedn k B && closedn (S k) T
  | LetIn_ret na sB b B u => closedn k b && closedn k B && closedn (S k) u
  | PrimArray_def l v ty => forallb (closedn k) v && closedn k ty
  | PrimArray_ty l v def => forallb (closedn k) v && closedn k def
  | PrimArray_val l bef after def ty => forallb (closedn k) bef && forallb (closedn k) after && closedn k def && closedn k ty
  end.

Fixpoint closedn_stack k π :=
  match π with
  | [] => true
  | se :: π =>
    closedn_stack_entry (k + #|stack_context π|) se &&
    closedn_stack k π
  end.

Definition context_hole_choice '((ctx1, decl, ctx2) : context_hole) : context_choice :=
  let decl :=
      match decl with
      | decl_hole_type _ _ _ => choose_decl_type
      | decl_hole_body _ _ _ => choose_decl_body
      end in
  (#|ctx2|, decl).

Definition stack_entry_choice (se : stack_entry) : choice :=
  match se with
  | App_l a => app_l
  | App_r na sA sB A B u => app_r
  | App_dom na sA sB B u v => app_dom
  | App_cod na sA sB A u v => app_cod
  | Fix_app mfix idx args na sA sB A B => app_r
  | Fix (mfix1, def_hole_type _ _ _ _, _) idx => fix_mfix_ty #|mfix1|
  | Fix (mfix1, def_hole_body _ _ _ _, _) idx => fix_mfix_bd #|mfix1|
  | CoFix_app mfix idx args na sA sB A B => app_r
  | CoFix (mfix1, def_hole_type _ _ _ _, _) idx => cofix_mfix_ty #|mfix1|
  | CoFix (mfix1, def_hole_body _ _ _ _, _) idx => cofix_mfix_bd #|mfix1|
  | Case_pred ci (pred_hole_params (pars1, _) _ _ _ _ _) c brs =>
    case_par #|pars1|
  | Case_pred ci (pred_hole_indices _ (inds1, _) _ _ _ _) c brs =>
    case_pind #|inds1|
  | Case_pred ci (pred_hole_return _ _ _ _ _) c brs => case_preturn
  | Case_discr ci p brs => case_c
  | Case_branch ci p c (brs1, branch_hole_body _, brs2) => case_brsbody #|brs1|
  | Proj p ui pars s => proj_c
  | Proj_par p ui (pars1, _) s c => proj_par #|pars1|
  | Prod_l na sA sB B => prod_l
  | Prod_r na sA sB A => prod_r
  | Lambda_ty na sA sB B b => lam_ty
  | Lambda_cod na sA sB A b => lam_cod
  | Lambda_bd na sA sB A B => lam_tm
  | LetIn_bd na sB B t T => let_bd
  | LetIn_ty na sB b t T => let_ty
  | LetIn_in na sB b B T => let_in
  | LetIn_ret na sB b B t => let_ret
  | PrimArray_def u v ty => array_def
  | PrimArray_ty u v def => array_ty
  | PrimArray_val l bef aft def ty => array_val #|bef|
  end.

Definition stack_position : stack -> position :=
  rev_map stack_entry_choice.

Lemma stack_position_cons se π :
  stack_position (se :: π) =
  stack_position π ++ [stack_entry_choice se].
Proof.
  unfold stack_position.
  rewrite rev_map_cons; auto.
Qed.

Lemma stack_position_atpos :
  forall t π, atpos (zipc t π) (stack_position π) = t.
Proof.
  intros t π. revert t. induction π ; intros u; auto.
  rewrite stack_position_cons.
  cbn.
  rewrite poscat_atpos.
  rewrite IHπ.
  destruct a; cbn; auto.
  - destruct mfix as ((?&?)&?). destruct d; cbn.
    all: rewrite nth_error_snoc; auto.
  - destruct mfix as ((?&?)&?). destruct d; cbn.
    all: rewrite nth_error_snoc; auto.
  - destruct p as [[? ?] | ? [? ?] | ]; cbn; auto.
    all: rewrite nth_error_snoc; auto.
  - destruct brs as ((?&[])&?); cbn.
    all: rewrite nth_error_snoc; auto.
  - destruct pars as (?&?); cbn.
    rewrite nth_error_snoc; auto.
  - rewrite nth_error_snoc; auto.
Qed.

Lemma stack_position_valid :
  forall t π, validpos (zipc t π) (stack_position π).
Proof.
  intros t π. revert t. induction π ; intros u; auto.
  rewrite stack_position_cons.
  cbn.
  apply poscat_valid; eauto.
  rewrite stack_position_atpos.
  destruct a; cbn; auto.
  - destruct mfix as ((?&?)&?), d.
    all: rewrite nth_error_snoc; auto.
  - destruct mfix as ((?&?)&?), d.
    all: rewrite nth_error_snoc; auto.
  - destruct p as [[? ?] | ? [? ?] | ]; cbn; auto.
    all: rewrite nth_error_snoc; auto.
  - destruct brs as ((?&[])&?); cbn.
    all: rewrite nth_error_snoc; auto.
  - destruct pars as (?&?); cbn.
    rewrite nth_error_snoc; auto.
  - rewrite nth_error_snoc; auto.
Qed.

Definition stack_pos (t : term) (π : stack) : pos (zipc t π) :=
  exist (stack_position π) (stack_position_valid t π).

(* TODO: Move *)
Lemma map_const {X Y} (y : Y) (l : list X) :
  map (fun _ => y) l = repeat y #|l|.
Proof.
  induction l; cbn; auto.
  f_equal; auto.
Qed.

Lemma repeat_snoc {A} (a : A) n :
  repeat a (S n) = repeat a n ++ [a].
Proof.
  induction n; auto.
  cbn.
  f_equal; auto.
Qed.

Lemma rev_repeat {A} (a : A) n :
  List.rev (repeat a n) = repeat a n.
Proof.
  induction n; auto.
  rewrite repeat_snoc at 1.
  rewrite rev_app_distr; cbn.
  f_equal; auto.
Qed.

Lemma stack_position_appstack :
  forall args ρ,
    stack_position (appstack args ρ) =
    stack_position ρ ++ repeat app_l #|args|.
Proof.
  intros args ρ.
  unfold stack_position, appstack.
  rewrite rev_map_app.
  f_equal.
  rewrite rev_map_spec, map_map.
  cbn.
  rewrite map_const, rev_repeat; auto.
Qed.

(** Peeling one declaration off [it_mkLambda_or_LetIn]: the type and the sort
    it threads are updated by the declaration, which is why the lemmas below
    generalise over both. *)
Lemma it_mkLambda_or_LetIn_cons d Γ T s t :
  it_mkLambda_or_LetIn (d :: Γ) T s t =
  it_mkLambda_or_LetIn Γ (type_of_lambda_or_LetIn d (T, s)).1
    (type_of_lambda_or_LetIn d (T, s)).2 (mkLambda_or_LetIn d T s t).
Proof.
  unfold it_mkLambda_or_LetIn. cbn.
  now destruct (type_of_lambda_or_LetIn d (T, s)).
Qed.

Section Stacks.
  Context (Σ : global_env_ext).
  Context `{checker_flags}.

  Lemma fill_context_hole_inj c t t' :
    fill_context_hole c t = fill_context_hole c t' ->
    t = t'.
  Proof using Type.
    intros eq.
    destruct c as ((?&[])&?); cbn in *.
    all: apply app_inj_length_l in eq as (_&eq); noconf eq; auto.
  Qed.

  (** A hole in a list of plain terms is filled by one term, so filling it is
      injective. *)
  Lemma fill_spine_hole_inj a t t' :
    fill_spine_hole a t = fill_spine_hole a t' ->
    t = t'.
  Proof using Type.
    intros eq.
    destruct a as (l1&l2). unfold fill_spine_hole in eq.
    apply app_inj_length_l in eq as (_&eq); auto.
    now noconf eq.
  Qed.

  Lemma zipc_inj :
    forall u v π, zipc u π = zipc v π -> u = v.
  Proof using Type.
    intros u v π e. revert u v e.
    induction π ; intros u v e; auto.
    cbn in e.
    apply IHπ in e.
    destruct a; cbn in e; noconf e; auto.
    - destruct mfix as ((?&[])&?); cbn in *.
      all: apply app_inj_length_l in H0 as (_&H0); auto.
      all: noconf H0; auto.
    - destruct mfix as ((?&[])&?); cbn in *.
      all: apply app_inj_length_l in H0 as (_&H0); auto.
      all: noconf H0; auto.
    - destruct p; cbn in *; noconf H0; auto.
      all: now eapply fill_spine_hole_inj.
    - destruct brs as ((?&[])&?); cbn in *.
      + apply app_inj_length_l in H0 as (_&H0); auto; noconf H0.
        reflexivity.
    - now eapply fill_spine_hole_inj.
    - eapply app_inj_length_l in H0 as (_&H0); auto.
      now noconf H0.
  Qed.

  Definition isStackApp (π : stack) : bool :=
    match π with
    | App_l _ :: _ => true
    | _ => false
    end.

  Lemma isStackApp_false_appstack :
    forall l π,
      isStackApp (appstack l π) = false ->
      l = [].
  Proof using Type.
    intros l π h. destruct l ; try discriminate. reflexivity.
  Qed.

  (* Before we were zipping terms and stacks.
     Now, we even add the context into the mix.
     [it_mkLambda_or_LetIn] threads the type of the term it abstracts over and
     that type's sort, since an annotated binder records its codomain, so a
     zipper with a context carries them too. *)
  Definition zipx (Γ : context) (T : term) (s : sort) (t : term) (π : stack) : term :=
    it_mkLambda_or_LetIn Γ T s (zipc t π).

  Fixpoint context_position (Γ : context) : position :=
    match Γ with
    | [] => []
    | {| decl_name := na ; decl_body := None ; decl_type := A |} :: Γ =>
      context_position Γ ++ [ lam_tm ]
    | {| decl_name := na ; decl_body := Some b ; decl_type := A |} :: Γ =>
      context_position Γ ++ [ let_in ]
    end.

  Lemma context_position_atpos :
    forall Γ T s t, atpos (it_mkLambda_or_LetIn Γ T s t) (context_position Γ) = t.
  Proof using Type.
    intros Γ. induction Γ as [| d Γ ih ] ; intros T s t.
    - reflexivity.
    - destruct d as [na [b|] A ds].
      + simpl. rewrite poscat_atpos. rewrite ih. reflexivity.
      + simpl. rewrite poscat_atpos. rewrite ih. reflexivity.
  Qed.

  Lemma context_position_valid :
    forall Γ T s t, validpos (it_mkLambda_or_LetIn Γ T s t) (context_position Γ).
  Proof using Type.
    intros Γ. induction Γ as [| [na [b|] A ds] Γ ih ] ; intros T s t.
    - reflexivity.
    - simpl. rewrite it_mkLambda_or_LetIn_cons. eapply poscat_valid.
      + eapply ih.
      + rewrite context_position_atpos. reflexivity.
    - simpl. rewrite it_mkLambda_or_LetIn_cons. eapply poscat_valid.
      + eapply ih.
      + rewrite context_position_atpos. reflexivity.
  Qed.

  Lemma positionR_context_position_inv :
    forall Γ p q,
      positionR (context_position Γ ++ p) (context_position Γ ++ q) ->
      positionR p q.
  Proof using Type.
    intros Γ p q h.
    revert p q h.
    induction Γ as [| [na [b|] A ds] Γ ih ] ; intros p q h.
    - assumption.
    - cbn in h. rewrite <- 2!app_assoc in h. apply ih in h.
      cbn in h. dependent destruction h.
      assumption.
    - cbn in h. rewrite <- 2!app_assoc in h. apply ih in h.
      cbn in h. dependent destruction h.
      assumption.
  Qed.

  Definition xposition (Γ : context) (π : stack) : position :=
    context_position Γ ++ stack_position π.

  Lemma xposition_atpos :
    forall Γ T s t π, atpos (zipx Γ T s t π) (xposition Γ π) = t.
  Proof using Type.
    intros Γ T s t π. unfold xposition.
    rewrite poscat_atpos.
    rewrite context_position_atpos.
    apply stack_position_atpos.
  Qed.

  Lemma xposition_valid :
    forall Γ T s t π, validpos (zipx Γ T s t π) (xposition Γ π).
  Proof using Type.
    intros Γ T s t π. unfold xposition.
    eapply poscat_valid.
    - apply context_position_valid.
    - rewrite context_position_atpos.
      apply stack_position_valid.
  Qed.

  Lemma positionR_xposition_inv :
    forall Γ ρ1 ρ2,
      positionR (xposition Γ ρ1) (xposition Γ ρ2) ->
      positionR (stack_position ρ1) (stack_position ρ2).
  Proof using Type.
    intros Γ ρ1 ρ2 h.
    eapply positionR_context_position_inv.
    eassumption.
  Qed.

  Definition xpos (Γ : context) (T : term) (s : sort) (t : term) (π : stack)
    : pos (zipx Γ T s t π) :=
    exist (xposition Γ π) (xposition_valid Γ T s t π).

  Lemma positionR_stack_pos_xpos :
    forall Γ π1 π2,
      positionR (stack_position π1) (stack_position π2) ->
      positionR (xposition Γ π1) (xposition Γ π2).
  Proof using Type.
    intros Γ π1 π2 h.
    unfold xposition.
    eapply positionR_poscat. assumption.
  Qed.

  Definition zipp (t : term) (π : stack) : term :=
    let '(args, ρ) := decompose_stack π in
    mkApps t args.

  Lemma stack_cat_appstack :
    forall args ρ,
      appstack args [] ++ ρ = appstack args ρ.
  Proof using Type.
    intros args ρ.
    revert ρ. induction args ; intros ρ.
    - reflexivity.
    - simpl. rewrite IHargs. reflexivity.
  Qed.

  Lemma decompose_stack_twice :
    forall π args ρ,
      decompose_stack π = (args, ρ) ->
      decompose_stack ρ = ([], ρ).
  Proof using Type.
    intros π args ρ e.
    pose proof (decompose_stack_eq _ _ _ e). subst.
    rewrite decompose_stack_appstack in e.
    case_eq (decompose_stack ρ). intros l θ eq.
    rewrite eq in e. cbn in e. inversion e. subst.
    f_equal. clear - H1.
    revert l H1.
    induction args ; intros l h.
    - assumption.
    - apply IHargs. cbn in h. inversion h. rewrite H0. assumption.
  Qed.

  Lemma zipc_stack_cat :
    forall t π ρ,
      zipc t (π ++ ρ) = zipc (zipc t π) ρ.
  Proof using Type.
    intros t π ρ. revert t ρ.
    induction π ; intros u ρ; auto.
    simpl.
    rewrite IHπ; auto.
  Qed.

  Lemma stack_position_stack_cat :
    forall π ρ,
      stack_position (ρ ++ π) =
      stack_position π ++ stack_position ρ.
  Proof using Type.
    intros π ρ. apply rev_map_app.
  Qed.

  Lemma stack_context_stack_cat :
    forall π ρ,
      stack_context (ρ ++ π) = stack_context π ,,, stack_context ρ.
  Proof using Type.
    intros π ρ.
    unfold stack_context.
    rewrite !flat_map_concat_map.
    rewrite map_app, concat_app; auto.
  Qed.

  Definition zippx (T : term) (s : sort) (t : term) (π : stack) : term :=
    let '(args, ρ) := decompose_stack π in
    it_mkLambda_or_LetIn (stack_context ρ) T s (mkApps t args).

  (* Alternatively, we could go for the following definition. *)
  (* Definition zippx t π := *)
  (*   it_mkLambda_or_LetIn (stack_context π) (zipp t π). *)

End Stacks.

(* Context closure *)
Definition context_clos (R : term -> term -> Type) u v :=
  ∑ u' v' π,
    R u' v' ×
    (u = zipc u' π /\ v = zipc v' π).

Definition context_env_clos (R : context -> term -> term -> Type) Γ u v :=
  ∑ u' v' π,
    R (Γ ,,, stack_context π) u' v' ×
    (u = zipc u' π /\ v = zipc v' π).

From Stdlib Require Import ssreflect.

(* Lemma fill_mfix_hole_length mfix t : #|fill_mfix_hole mfix t| = #| *)

(* Lemma closedn_fill_hole k mfix t : closedn k (fill_mfix_hole mfix t) = closedn (#|stack_entry_context se| + k) t &&
  closedn_stack_entry k se.
Proof.
  destruct se; simpl => //; try bool_congr. *)

Lemma closedn_fill_hole k t se : closedn k (fill_hole t se) = closedn (#|stack_entry_context se| + k) t &&
  closedn_stack_entry k se.
Proof.
  destruct se; simpl => //; try bool_congr; try ring.
  - destruct mfix as ((mfix1&[])&mfix2); cbn; len.
    * rw -app_tip_assoc !forallb_app.
      replace (k + #|mfix1| + 1 + #|mfix2|) with (#|mfix1| + S #|mfix2| + k) by lia.
      rw !andb_assoc andb_true_r /=. ring.
    * rw -app_tip_assoc !forallb_app.
      replace (k + #|mfix1| + 1 + #|mfix2|) with (#|mfix1| + S #|mfix2| + k) by lia.
      rw !andb_assoc andb_true_r /= length_map. ring.
  - destruct mfix as ((mfix1&[])&mfix2); cbn; len.
    * rw -app_tip_assoc !forallb_app.
      replace (k + #|mfix1| + 1 + #|mfix2|) with (#|mfix1| + S #|mfix2| + k) by lia.
      rw !andb_assoc andb_true_r /=. ring.
    * rw -app_tip_assoc !forallb_app.
      replace (k + #|mfix1| + 1 + #|mfix2|) with (#|mfix1| + S #|mfix2| + k) by lia.
      rw !andb_assoc andb_true_r /= length_map. ring.
  (* A hole in one of the predicate's two lists of arguments, and a hole in its
     return type; only the first changes the number of parameters the branches
     see. *)
  - destruct p as [[l1 l2] pind psort pu pctx pret
                  | pparams [l1 l2] psort pu pctx pret
                  | pparams pind psort pu pctx]; cbn.
    + unfold test_predicate_k; cbn.
      rw !forallb_app /=; len; ring_simplify.
      rw - !andb_assoc; repeat bool_congr.
      unfold test_branches_k, test_branch_k, test_branch_k_pars; cbn; len.
      replace (k + #|pctx|) with (#|pctx| + k) by lia.
      replace (#|l1| + S #|l2|) with (#|l1| + 1 + #|l2|) by lia.
      ring.
    + unfold test_predicate_k; cbn.
      rw !forallb_app /=; len; ring_simplify.
      unfold test_branches_k, test_branch_k, test_branch_k_pars; cbn; len.
      replace (k + #|pctx|) with (#|pctx| + k) by lia.
      ring.
    + unfold test_predicate_k; cbn; len.
      rw - !andb_assoc. repeat bool_congr.
  - destruct brs as [[brs []] brs']; cbn.
    rw -app_tip_assoc !forallb_app; cbn.
    len; ring_simplify; rw - !andb_assoc; repeat bool_congr.
  - destruct pars as (l1&l2); cbn.
    rw !forallb_app; cbn. ring.
  - cbn. bool_congr.
  - cbn; rw -!andb_assoc; bool_congr.
  - cbn. rw !forallb_app -!andb_assoc; repeat bool_congr.
Qed.

Lemma closedn_zip k t π : closedn k (zipc t π) = closedn_stack k π && closedn (#|stack_context π| + k) t.
Proof.
  induction π in k, t |- * => //.
  simpl.
  rw IHπ. bool_congr. len.
  rw closedn_fill_hole.
  rw Nat.add_assoc (Nat.add_comm #|stack_context π| k). ring.
Qed.
