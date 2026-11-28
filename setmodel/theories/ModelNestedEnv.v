(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive SupportedDec.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations NestedMvpCompile NestedMvpTarget NestedSupportedTarget ModelNestedGenv ModelNestedEnvCons.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedNewInd ModelTypedOccurrences ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpBodyCheck ModelNestedMvpCorr ModelNestedTau ModelNestedTauCert.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpStripPass NestedMvpNormPassOn.
From MetaRocq.SetModel Require Import NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require NestedMvpCtorTyping.
From MetaRocq.SetModel Require Import NestedMvpShare NestedMvpShareChecks NestedMvpOxMono NestedMvpTxMono NestedMvpBxMono NestedMvpDxMono NestedMvpExMono NestedMvpRxMono NestedMvpYxMono NestedMvpAxMono NestedMvpFxMono.

(** ** G6b: the capture counts of the compiled target block

    [mvp_caps_fn Σ kn tg md j] is the number of captured binders of the body
    [j] of the compiled target [mvp_compile Σ kn tg md]: [0] on the original
    bodies, [#|mvp_key_caps k|] on the copies of the key [k] (which occupy
    the positions [#|bodies| + mvp_base k + b], [b < mvp_width k]). *)
Fixpoint mvp_caps_in (width capsof : mvp_key -> nat) (keys : list mvp_key) (i : nat) : nat :=
  match keys with
  | [] => 0
  | k :: keys => if i <? width k then capsof k else mvp_caps_in width capsof keys (i - width k)
  end.

(** Run 30 (S2): a syntactic pretest of the run 30 arm.  [mvp_has_up t] holds
    when [t] contains a lift ([tUp], [tUpA]); it also answers [true] on the
    term formers it does not traverse (matches, fixpoints, primitive values),
    so that [false] means "no lift occurs in [t]".  [mvp_s2_preb rest md]
    holds when a lift may occur in the block or in a declaration of the
    environment.  The run 30 arm differs from the run 29 one only on fields
    and arguments that are lifts ([mvp_up_ref], [mvp_s2_arg_mb]), and no
    function of the gate builds a lift that is not already in its input, so
    the arm is not tried when the pretest fails: a refused block without any
    lift then costs what it cost at run 29.  The scan of the environment is
    needed: a lifted field of a container ([mku : tUp s s' A -> ubox A]) makes
    a lifted reference out of a plain direct occurrence ([ubox U]).  That the
    pretest refuses no block that the arm would accept is read off the code,
    not proved. *)
Fixpoint mvp_has_up (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => false
  | tEvar _ l => existsb mvp_has_up l
  | tProd _ _ _ A B => if mvp_has_up A then true else mvp_has_up B
  | tLambda _ _ _ A B t => if mvp_has_up A then true else if mvp_has_up B then true else mvp_has_up t
  | tLetIn _ _ b B t T =>
    if mvp_has_up b then true else if mvp_has_up B then true else if mvp_has_up t then true else mvp_has_up T
  | tApp _ _ _ A B u w =>
    if mvp_has_up A then true else if mvp_has_up B then true else if mvp_has_up u then true else mvp_has_up w
  | tInd _ _ args => existsb mvp_has_up args
  | tConstruct _ _ _ args => existsb mvp_has_up args
  | tProj _ _ params _ c => if existsb mvp_has_up params then true else mvp_has_up c
  | _ => true
  end.

Definition mvp_has_up_decl (d : context_decl) : bool :=
  if (match d.(decl_body) with Some b => mvp_has_up b | None => false end) then true else mvp_has_up d.(decl_type).

Definition mvp_has_up_ind (md : mutual_inductive_body) : bool :=
  if existsb mvp_has_up_decl md.(ind_params) then true
  else existsb (fun b => if existsb mvp_has_up_decl b.(ind_indices) then true
    else existsb (fun c => if existsb mvp_has_up_decl c.(cstr_args) then true else existsb mvp_has_up c.(cstr_indices))
           b.(ind_ctors)) md.(ind_bodies).

Definition mvp_has_up_gdecl (d : kername × global_decl) : bool :=
  match d.2 with
  | InductiveDecl md => mvp_has_up_ind md
  | ConstantDecl cb =>
    if (match cb.(cst_body) with Some b => mvp_has_up b | None => false end) then true else mvp_has_up cb.(cst_type)
  end.

Definition mvp_s2_preb (rest : global_declarations) (md : mutual_inductive_body) : bool :=
  if mvp_has_up_ind md then true else existsb mvp_has_up_gdecl rest.

(** Run 49 (route G): a syntactic pretest of the run 49 arms.
    [mvp_has_lamup t] holds when [t] contains a lambda whose body is a lift
    ([fun x : A => tUp s s' b]); as [mvp_has_up], it answers [true] on the
    term formers it does not traverse, and also on a [let] whose value
    contains a lift (the expansion of the [let] may put that lift under a
    lambda), so that [false] means "no lambda over a lift occurs in [t], nor
    in its zeta-expansion".  The run 49 arms differ from the run 47 ones
    only on key arguments of that form ([mvp_lam_up_inner_u],
    [mvp_lamupc_arg_mb], [mvp_beta_lcupb]).  Without certificates no
    function of the gate builds such a lambda that is not in the block, so
    the arm is then tried only when the block has one; with certificates a
    normalisation step can build one out of a lift of the block or of the
    environment, so the arm is tried when [mvp_s2_preb] holds.  As for
    [mvp_s2_preb], that the pretest refuses no block that the arm would
    accept is read off the code, not proved: a block the pretest refuses is
    refused by the run 49 arms, whatever they would have answered. *)
Fixpoint mvp_has_lamup (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => false
  | tEvar _ l => existsb mvp_has_lamup l
  | tProd _ _ _ A B => if mvp_has_lamup A then true else mvp_has_lamup B
  | tLambda _ _ _ A B t =>
    match t with
    | tUp _ _ _ => true
    | _ => if mvp_has_lamup A then true else if mvp_has_lamup B then true else mvp_has_lamup t
    end
  | tLetIn _ _ b B t T =>
    if mvp_has_up b then true else if mvp_has_lamup B then true else if mvp_has_lamup t then true else mvp_has_lamup T
  | tApp _ _ _ A B u w =>
    if mvp_has_lamup A then true else if mvp_has_lamup B then true else if mvp_has_lamup u then true else mvp_has_lamup w
  | tInd _ _ args => existsb mvp_has_lamup args
  | tConstruct _ _ _ args => existsb mvp_has_lamup args
  | tProj _ _ params _ c => if existsb mvp_has_lamup params then true else mvp_has_lamup c
  | tUp _ _ t => mvp_has_lamup t
  | _ => true
  end.

Definition mvp_has_lamup_decl (d : context_decl) : bool :=
  if (match d.(decl_body) with Some b => mvp_has_up b | None => false end) then true else mvp_has_lamup d.(decl_type).

Definition mvp_has_lamup_ind (md : mutual_inductive_body) : bool :=
  if existsb mvp_has_lamup_decl md.(ind_params) then true
  else existsb (fun b => if existsb mvp_has_lamup_decl b.(ind_indices) then true
    else existsb (fun c => if existsb mvp_has_lamup_decl c.(cstr_args) then true else existsb mvp_has_lamup c.(cstr_indices))
           b.(ind_ctors)) md.(ind_bodies).

(** Run 50: a term without any lift has no lambda over a lift, so the run 49
    pretest of the empty table implies the run 30 one ([mvp_s2_preb]). *)
Lemma existsb_false_All {A} (p q : A -> bool) l :
  All (fun x => p x = false -> q x = false) l -> existsb p l = false -> existsb q l = false.
Proof.
  induction 1 as [|x l hx _ IH]; [reflexivity|]. cbn [existsb]. move=> /orb_false_elim [h1 h2].
  by rewrite (hx h1) (IH h2).
Qed.

Lemma mvp_has_lamup_up t : mvp_has_up t = false -> mvp_has_lamup t = false.
Proof.
  induction t using PCUICInduction.term_forall_list_ind; cbn [mvp_has_lamup mvp_has_up]; try reflexivity; try discriminate.
  all: repeat match goal with
    | |- (if ?b then true else _) = false -> _ => let e := fresh "e" in destruct b eqn:e; [discriminate|]
    end.
  all: intros h.
  all: repeat match goal with
    | IH : false = false -> _ |- _ => specialize (IH eq_refl)
    | IH : mvp_has_up ?t = false -> _, h : mvp_has_up ?t = false |- _ => specialize (IH h)
    | IH : All _ ?l, h : existsb mvp_has_up ?l = false |- _ => apply (existsb_false_All _ _ _ IH) in h; clear IH
    end.
  all: try match goal with |- match ?t with _ => _ end = false => destruct t; try discriminate end.
  all: repeat match goal with
    | H : mvp_has_lamup _ = false |- _ => rewrite H; clear H
    | H : existsb mvp_has_lamup _ = false |- _ => rewrite H; clear H
    | H : mvp_has_up _ = false |- _ => rewrite ?H; clear H
    end.
  all: reflexivity.
Qed.

Lemma mvp_has_lamup_decl_up d : mvp_has_up_decl d = false -> mvp_has_lamup_decl d = false.
Proof.
  rewrite /mvp_has_up_decl /mvp_has_lamup_decl. destruct (match decl_body d with Some b => mvp_has_up b | None => false end); [discriminate|].
  exact (mvp_has_lamup_up _).
Qed.

Lemma existsb_false_impl {A} (p q : A -> bool) l :
  (forall x, p x = false -> q x = false) -> existsb p l = false -> existsb q l = false.
Proof.
  intros hpq. induction l as [|x l IH]; [reflexivity|]. cbn [existsb]. move=> /orb_false_elim [h1 h2].
  by rewrite (hpq _ h1) (IH h2).
Qed.

Lemma mvp_has_lamup_ind_up md : mvp_has_lamup_ind md = true -> mvp_has_up_ind md = true.
Proof.
  rewrite /mvp_has_lamup_ind /mvp_has_up_ind. destruct (existsb mvp_has_up_decl (ind_params md)) eqn:e1; [reflexivity|].
  rewrite (existsb_false_impl _ _ _ mvp_has_lamup_decl_up e1).
  destruct (existsb _ (ind_bodies md)) eqn:e2 in |- * at 2; [reflexivity|]. intros h. exfalso. move: h.
  rewrite (existsb_false_impl _ _ _ _ e2); [|discriminate].
  intros b. destruct (existsb mvp_has_up_decl (ind_indices b)) eqn:e3; [discriminate|].
  rewrite (existsb_false_impl _ _ _ mvp_has_lamup_decl_up e3). apply existsb_false_impl => c.
  destruct (existsb mvp_has_up_decl (cstr_args c)) eqn:e4; [discriminate|].
  rewrite (existsb_false_impl _ _ _ mvp_has_lamup_decl_up e4). exact (existsb_false_impl _ _ _ mvp_has_lamup_up).
Qed.

Section CapsFnX.
Context {hxf : NestedMvpIContainer.mvp_hxf}.
Definition mvp_caps_fn (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (j : nat) : nat :=
  if j <? #|md.(ind_bodies)| then 0
  else mvp_caps_in (mvp_width Σ) (fun k => #|mvp_key_caps Σ kn tg md k|) (mvp_keys Σ kn tg md) (j - #|md.(ind_bodies)|).

(** Run 21: the compiled target and the capture counts read the flag record
    only through [mvp_kx] (the run 19 flag [mvp_hx] is read by the checks
    alone). *)
(* run 35: [mvp_compile_kx] and its components [mvp_originals_kx],
   [mvp_copies_kx], [mvp_caps_okb_kx] are in NestedMvpOxMono.v. *)

Lemma mvp_caps_in_base Σ (capsof : mvp_key -> nat) keys k b :
  In k keys -> b < mvp_width Σ k ->
  mvp_caps_in (mvp_width Σ) capsof keys (mvp_base_in Σ keys k + b) = capsof k.
Proof.
  induction keys as [|k' keys IH]; cbn; [intros []|]. intros hin hb.
  destruct (eqb_spec k k') as [<-|ne].
  - cbn. now rw (proj2 (Nat.ltb_lt _ _) hb).
  - destruct hin as [e|hin]; [congruence|].
    have -> : (mvp_width Σ k' + mvp_base_in Σ keys k + b <? mvp_width Σ k') = false by apply Nat.ltb_ge; lia.
    replace (mvp_width Σ k' + mvp_base_in Σ keys k + b - mvp_width Σ k') with (mvp_base_in Σ keys k + b) by lia.
    exact (IH hin hb).
Qed.

Lemma mvp_caps_fn_original Σ kn tg md i : i < #|md.(ind_bodies)| -> mvp_caps_fn Σ kn tg md i = 0.
Proof. intros h. rw /mvp_caps_fn. now rw (proj2 (Nat.ltb_lt _ _) h). Qed.
End CapsFnX.

Lemma mvp_caps_fn_kx (h1 h2 : NestedMvpIContainer.mvp_hxf) Σ kn tg md :
  @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h2 ->
  @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h2 ->
  @NestedMvpIContainer.mvp_ux h1 = @NestedMvpIContainer.mvp_ux h2 ->
  @NestedMvpIContainer.mvp_sx h1 = @NestedMvpIContainer.mvp_sx h2 ->
  @NestedMvpIContainer.mvp_wx h1 = @NestedMvpIContainer.mvp_wx h2 ->
  @NestedMvpIContainer.mvp_nx h1 = @NestedMvpIContainer.mvp_nx h2 ->
  @NestedMvpIContainer.mvp_lx h1 = @NestedMvpIContainer.mvp_lx h2 ->
  @NestedMvpIContainer.mvp_lc h1 = @NestedMvpIContainer.mvp_lc h2 ->
  @NestedMvpIContainer.mvp_li h1 = @NestedMvpIContainer.mvp_li h2 ->
  @NestedMvpIContainer.mvp_gsw h1 = @NestedMvpIContainer.mvp_gsw h2 ->
  mvp_caps_fn (hxf := h1) Σ kn tg md = mvp_caps_fn (hxf := h2) Σ kn tg md.
Proof. intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10. by rw /mvp_caps_fn (mvp_key_caps_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_keys_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10). Qed.

(** Run 38: [_kxr] equations for the gate conjuncts of [mvp_nested_okb]
    (generated from the dependency closure; same technique as Section KXR of
    [NestedMvpOxMono.v]).  They let the extended-gate proofs move between
    two flag records by rewriting instead of by conversion. *)
Section GateKXR.
Context {orc : NestedMvpInfer.mvp_orc} (h1 h2 : NestedMvpIContainer.mvp_hxf).
Hypotheses (ekx : @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h2) (ecx : @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h2) (eux : @NestedMvpIContainer.mvp_ux h1 = @NestedMvpIContainer.mvp_ux h2)
  (esx : @NestedMvpIContainer.mvp_sx h1 = @NestedMvpIContainer.mvp_sx h2) (ewx : @NestedMvpIContainer.mvp_wx h1 = @NestedMvpIContainer.mvp_wx h2) (enx : @NestedMvpIContainer.mvp_nx h1 = @NestedMvpIContainer.mvp_nx h2) (elx : @NestedMvpIContainer.mvp_lx h1 = @NestedMvpIContainer.mvp_lx h2) (elc : @NestedMvpIContainer.mvp_lc h1 = @NestedMvpIContainer.mvp_lc h2) (eli : @NestedMvpIContainer.mvp_li h1 = @NestedMvpIContainer.mvp_li h2) (egx : @NestedMvpIContainer.mvp_gsw h1 = @NestedMvpIContainer.mvp_gsw h2).
Lemma mvp_field_okb_kxr : mvp_field_okb (hxf := h1) = mvp_field_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_field_okb ?(mvp_iocc_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_fields_okb_kxr : mvp_fields_okb (hxf := h1) = mvp_fields_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_fields_okb ?mvp_field_okb_kxr. reflexivity. Qed.
Lemma mvp_copies_validb_kxr : mvp_copies_validb (hxf := h1) = mvp_copies_validb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_copies_validb ?(mvp_caps_okb_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?(mvp_compile_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?(mvp_copies_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?(mvp_originals_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_containers_orderb_kxr : mvp_containers_orderb (hxf := h1) = mvp_containers_orderb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_containers_orderb ?(mvp_keys_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_late_fieldsb_kxr : mvp_late_fieldsb (hxf := h1) = mvp_late_fieldsb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_late_fieldsb ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_late_okb_kxr : mvp_late_okb (hxf := h1) = mvp_late_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_late_okb ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?mvp_late_fieldsb_kxr. reflexivity. Qed.
Lemma mvp_orig_leadsb_kxr : mvp_orig_leadsb (hxf := h1) = mvp_orig_leadsb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_orig_leadsb ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_orig_lead_okb_kxr : mvp_orig_lead_okb (hxf := h1) = mvp_orig_lead_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_orig_lead_okb ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?mvp_orig_leadsb_kxr. reflexivity. Qed.
Lemma mvp_order_okb_kxr : mvp_order_okb (hxf := h1) = mvp_order_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_order_okb ?mvp_containers_orderb_kxr ?mvp_late_okb_kxr ?mvp_orig_lead_okb_kxr. reflexivity. Qed.
Lemma mvp_occ_sorts_okb_kxr : mvp_occ_sorts_okb (hxf := h1) = mvp_occ_sorts_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_occ_sorts_okb ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_copy_sorts_okb_kxr : mvp_copy_sorts_okb (hxf := h1) = mvp_copy_sorts_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_copy_sorts_okb ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?mvp_occ_sorts_okb_kxr. reflexivity. Qed.
Lemma mvp_copies_recb_kxr : mvp_copies_recb (hxf := h1) = mvp_copies_recb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_copies_recb ?(mvp_copies_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?(mvp_originals_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_copy_okb_kxr : mvp_copy_okb (hxf := h1) = mvp_copy_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_copy_okb ?mvp_copies_recb_kxr ?(mvp_keys_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_res_instb_kxr : mvp_res_instb (hxf := h1) = mvp_res_instb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_res_instb ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_indexed_okb_kxr : mvp_indexed_okb (hxf := h1) = mvp_indexed_okb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_indexed_okb ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?mvp_res_instb_kxr. reflexivity. Qed.
Lemma mvp_fixedb_kxr : mvp_fixedb (hxf := h1) = mvp_fixedb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_fixedb ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_depsgb_kxr : mvp_depsgb (hxf := h1) = mvp_depsgb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_depsgb ?mvp_fixedb_kxr ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_deps_gokb_kxr : mvp_deps_gokb (hxf := h1) = mvp_deps_gokb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_deps_gokb ?mvp_depsgb_kxr ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
(* Run 44: the same for the capture-gate conjuncts stated over an oracle. *)
Lemma mvp_orig_leads_cvb_kxr : mvp_orig_leads_cvb (hxf := h1) = mvp_orig_leads_cvb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_orig_leads_cvb ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_orig_lead_cvb_kxr : mvp_orig_lead_cvb (hxf := h1) = mvp_orig_lead_cvb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_orig_lead_cvb ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?mvp_orig_leads_cvb_kxr. reflexivity. Qed.
Lemma mvp_order_cvb_kxr : mvp_order_cvb (hxf := h1) = mvp_order_cvb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_order_cvb ?mvp_late_okb_kxr ?mvp_containers_orderb_kxr ?mvp_orig_lead_cvb_kxr. reflexivity. Qed.
(* Run 45 (D2): the order check with the conversion-aware late arm; the
   capture conjunct [mvp_order_capb] also reads the fifteenth switch
   [mvp_dx], hence the extra equation. *)
Lemma mvp_late_fieldsb_d_kxr : mvp_late_fieldsb_d (hxf := h1) = mvp_late_fieldsb_d (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_late_fieldsb_d ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_late_okb_d_kxr : mvp_late_okb_d (hxf := h1) = mvp_late_okb_d (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_late_okb_d ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?mvp_late_fieldsb_d_kxr. reflexivity. Qed.
Lemma mvp_order_dvb_kxr : mvp_order_dvb (hxf := h1) = mvp_order_dvb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_order_dvb /mvp_orig_lead_dvb ?mvp_late_okb_d_kxr ?mvp_containers_orderb_kxr ?mvp_orig_lead_cvb_kxr. reflexivity. Qed.
Lemma mvp_order_capb_kxr (edx : @NestedMvpIContainer.mvp_dx h1 = @NestedMvpIContainer.mvp_dx h2)
  (eex : @NestedMvpIContainer.mvp_ex h1 = @NestedMvpIContainer.mvp_ex h2) :
  mvp_order_capb (orc := orc) (hxf := h1) = mvp_order_capb (orc := orc) (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_order_capb ?mvp_order_dvb_kxr edx eex. reflexivity. Qed.
Lemma mvp_res_inst_cvib_kxr : mvp_res_inst_cvib (hxf := h1) = mvp_res_inst_cvib (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_res_inst_cvib ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?(mvp_occurrence_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx). reflexivity. Qed.
Lemma mvp_indexed_cvb_kxr : mvp_indexed_cvb (hxf := h1) = mvp_indexed_cvb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_indexed_cvb ?(mvp_first_occ_kxr h1 h2 ekx ecx eux esx ewx enx elx elc eli egx) ?mvp_res_inst_cvib_kxr. reflexivity. Qed.
Lemma mvp_indexed_dvb_kxr : mvp_indexed_dvb (hxf := h1) = mvp_indexed_dvb (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_indexed_dvb ?mvp_indexed_cvb_kxr. reflexivity. Qed.
Lemma mvp_indexed_capb_kxr (eex : @NestedMvpIContainer.mvp_ex h1 = @NestedMvpIContainer.mvp_ex h2)
  (erx : @NestedMvpIContainer.mvp_rx h1 = @NestedMvpIContainer.mvp_rx h2) :
  mvp_indexed_capb (orc := orc) (hxf := h1) = mvp_indexed_capb (orc := orc) (hxf := h2).
Proof using ekx ecx eux esx ewx enx elx elc eli egx. rewrite /mvp_indexed_capb ?mvp_indexed_dvb_kxr eex erx. reflexivity. Qed.
End GateKXR.


(** ** Task 4: spine facts for the occurrence certificate *)

Lemma ind_occ_ok_spine (p : inductive -> bool) X o t :
  (forall i, p i -> negb (i.(inductive_mind) == X) || (i.(inductive_ind) <? o)) ->
  ind_occ_ok p t -> mvp_spine_below X o t.
Proof.
  intros hp. induction t; cbn; try reflexivity; intros h; rtoProp; auto.
Qed.

Lemma no_ind_occ_spine X o t : no_ind_occ X t -> mvp_spine_below X o t.
Proof.
  induction t; cbn; try reflexivity; intros h; rtoProp; auto.
  destruct (eqb_spec (inductive_mind ind) X) as [e|]; [|reflexivity].
  subst. now rw eqb_refl in H.
Qed.

Lemma spine_below_lower X o q k t : mvp_spine_below X o t ->
  mvp_spine_below X o (subst (repeat (tRel 0) q) k t).
Proof.
  induction t in k |- *; cbn; try reflexivity; auto.
  destruct (k <=? n); [|reflexivity].
  destruct (nth_error _ _) as [t'|] eqn:e; [|reflexivity].
  intros _. rw mvp_spine_below_lift. apply nth_error_In, repeat_spec in e. now subst.
Qed.

(** G6b: abstracting captured fields substitutes variables for variables. *)
Lemma spine_below_subst_rels X o s k t : (forall x, In x s -> exists i, x = tRel i) ->
  mvp_spine_below X o t -> mvp_spine_below X o (subst s k t).
Proof.
  intros hs. induction t in k |- *; cbn; try reflexivity; auto.
  destruct (k <=? n); [|reflexivity].
  destruct (nth_error _ _) as [t'|] eqn:e; [|reflexivity].
  intros _. rw mvp_spine_below_lift. apply nth_error_In in e. destruct (hs _ e) as [i ->]. reflexivity.
Qed.

Lemma spine_below_abstract X o cs q t : mvp_spine_below X o t ->
  mvp_spine_below X o (mvp_abstract cs q t).
Proof.
  intros h. rw /mvp_abstract. apply spine_below_subst_rels.
  - intros x hx. apply in_map_iff in hx as [i [<- _]]. destruct (existsb _ _); eexists; reflexivity.
  - now rw mvp_spine_below_lift.
Qed.

Lemma spine_below_map_names X kn o t :
  mvp_spine_below kn o t -> mvp_spine_below X 0 t ->
  mvp_spine_below X o (nested_map_names (fun k => if k == kn then X else k) t).
Proof.
  induction t; cbn; try reflexivity; auto.
  destruct (eqb_spec (inductive_mind ind) kn) as [e|ne]; cbn.
  - now rw eqb_refl.
  - intros _ h. destruct (inductive_mind ind == X); [|reflexivity]. cbn in h. now destruct (inductive_ind ind).
Qed.

Lemma lookup_global_In_decl (Σ : global_declarations) c d :
  lookup_global Σ c = Some d -> In (c, d) Σ.
Proof.
  induction Σ as [|[c' d'] Σ IH]; cbn; [discriminate|].
  destruct (eqb_spec c c') as [->|]; [intros [= ->]; now left|intros h; right; exact (IH h)].
Qed.

Lemma mvp_field_keys_inv Σ kn target {md} g q T k : In k (mvp_field_keys Σ kn target md g q T) ->
  exists d q' ind, In d T /\ mvp_occurrence Σ kn target md g q' d.(decl_type) = Some (ind, k).
Proof.
  induction T as [|d T IH] in q |- *; cbn; [intros []|].
  destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k']|] eqn:e.
  - intros [<-|h]; [now exists d, q, ind; split; [left|]|].
    destruct (IH _ h) as [d' [q' [ind' [hi ho]]]]. exists d', q', ind'. split; [right|]; assumption.
  - intros h. destruct (IH _ h) as [d' [q' [ind' [hi ho]]]]. exists d', q', ind'. split; [right|]; assumption.
Qed.


Module ModelNestedEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedZetaBlock.ModelNestedZetaBlock Z C.
Import Tau. Import TauCopy. Import TauGenv. Import TauCorr. Import TauSource. Import TauNewInd. Import TauCert.

Lemma mvp_container_fields_ok_of P C X w n q T :
  tclosed P (q + n) T ->
  forallb (fun d => no_ind_occ X d.(decl_type) && ind_occ_ok (kn_bounded C w) d.(decl_type)) T ->
  mvp_container_fields_ok C X w n q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn; [reflexivity|].
  move=> /andP [/andP [hw _] hT] /andP [/andP [hn hb] hall].
  rw (wfm_impl _ _ _ _ (fun _ _ => eq_refl) hw) hn (IH (S q) hT hall) /= andb_true_r.
  exact (ind_occ_ok_spine _ _ _ _ (fun i h => h) hb).
Qed.

(** * B4: the nested interpretation of a checked environment is a realized model

    [mvp_env_okb decls] is the decidable restriction under which the nested
    set model is built: every inductive block of [decls] is either plain and
    supported ([plain_blockb], interpreted by [block_step] as in [genv_of]),
    or passes [mvp_nested_okb] against the declarations before it
    (interpreted by [nested_step] through the compiled target, see
    [ModelNestedNewInd.v]).  [mvp_nested_okb] bundles every per-block check
    used by [nested_env_model_cons]:
    - [mvp_nested_block_checksb] (source shape, fields, copies, order, copy
      sorts, copy restriction: [mvp_block_checksb] of [ModelNestedStep.v]
      without the closedness conjunct of [mvp_source_okb], plus the G4
      index checks [mvp_indexed_okb] and [mvp_indices_okb]);
    - [mvp_nested_transfer_okb] (monomorphic source; since G2 the key
      instances are arbitrary, their consistency is derived from typing by
      [mvp_key_consistent] and their closedness is checked by [mvp_copy_okb]:
      [mvp_transfer_okb] of [ModelNestedSourceTransfer.v] without the
      occurrence certificate);
    - [closedu_mindb] of the source and of the compiled target and
      [no_projsb] ([ModelNestedNewInd.v]).
    [mvp_params_noocb] (parameter types mention neither the block nor its
    target) and [mvp_bounded_okb] (decision (a): block references in
    constructor arguments are in range) are no longer checked: they follow
    from the typing of the block ([mvp_params_noocb_typed] and
    [mvp_bounded_okb_typed], [ModelTypedOccurrences.v]).  Neither is the
    scope closedness [mvp_closedb], derived as on the plain path
    ([mvp_closedb_typed] below, from [ind_closed_typed]), nor the closedness
    conjunct [mvp_source_closedb] of [mvp_source_okb]
    ([mvp_fields_closed_typed]), nor the occurrence certificate
    [mvp_occurrences_okb] ([mvp_occurrences_okb_typed] below, from the
    typing of the containers and the target freeness checked by
    [mvp_fields_okb]).
    Every check is computed on the syntax of the environment. Chained
    nesting such as Rose (a container that is itself nested) is rejected by
    [mvp_copy_okb] (see the tests at the end). *)

Section WithOrc1.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (hftnil : NestedMvpCompile.mvp_ftl = []).

(** [mvp_block_checksb] without the closedness conjunct of [mvp_source_okb]
    ([mvp_source_closedb], derived from typing by [mvp_fields_closed_typed]). *)
Definition mvp_nested_block_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_okb false rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_okb rest kn tg md &&
  mvp_deps_okb rest kn tg md && mvp_indexed_okb rest kn tg md && mvp_indices_okb kn tg md.

Lemma mvp_block_checksb_of rest kn md :
  mvp_nested_block_checksb rest kn md -> mvp_source_closedb md -> mvp_block_checksb rest kn md.
Proof.
  rw /mvp_nested_block_checksb /mvp_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7] h8] h9] h10] _] hc.
  rw (mvp_source_okb_of_shape md h1 hc). now rw h2 h3 h4 h5 h6 h7 h8 h9 h10.
Qed.

(** [mvp_transfer_okb] without the occurrence certificate
    [mvp_occurrences_okb] (derived from typing by [mvp_occurrences_okb_typed]). *)
Definition mvp_nested_transfer_okb (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) : bool :=
  mvp_monomorphicb md && mvp_counts_okb rest kn tg md.

Lemma mvp_transfer_okb_of rest kn tg md :
  mvp_occurrences_okb rest kn tg md -> mvp_nested_transfer_okb rest kn tg md -> mvp_transfer_okb rest kn tg md.
Proof. rw /mvp_nested_transfer_okb /mvp_transfer_okb. move=> -> /andP [-> ->]. reflexivity. Qed.

Definition mvp_nested_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_block_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md.

(** G6b, capture mode.  [mvp_nested_cap_okb] is [mvp_nested_okb] with the
    closed-arguments copy restriction [mvp_copy_okb] replaced by its capture
    form [mvp_copy_capb] (key arguments may mention earlier fields of the
    constructor, which the copies then capture as leading parameters), plus
    [tau_block_okb] on the compiled target (no function-typed recursive
    field in the target, and the checked field shape of the value
    translation, [ModelNestedTauCorr.v]).  Such a block is interpreted by
    [nested_tau_step]: its sets are the images of the compiled target sets
    under the value translation ([ModelNestedTauGenv.v]). *)
Definition mvp_nested_cap_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_capb rest kn tg md && mvp_indices_okb kn tg md.

(** Run 31 (D3): the capture gate as it was until run 30, kept literally
    under the name [mvp_nested_cap_okb_r30]. *)
Definition mvp_nested_cap_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

(** Run 31 (D3, option (ii)).  Under the call-by-value [vm_compute] the
    text above compiles the block again at every [mvp_compile] /
    [mvp_copies] / [mvp_keys] / [mvp_key_caps] met by the conjuncts
    [mvp_copies_validb] and [mvp_copy_capb] (on the real [typing] block the
    capture conjunct does not answer in 5400 s).  The gate now computes the
    shared pieces ONCE ([mvp_share], [NestedMvpShare.v]) and hands them to
    the two conjuncts ([mvp_copies_validb_sh], [mvp_copy_capb_sh],
    [NestedMvpShareChecks.v]).  Each shared piece is equal to what the old
    text computes, so this is the SAME boolean on every input:
    [mvp_nested_cap_okb_r30_eq].  Every statement about the gate is
    unchanged; the proofs rewrite with that equation first. *)
Definition mvp_nested_cap_checksb_sh (rest : global_declarations) kn (md : mutual_inductive_body)
  (sh : NestedMvpShare.mvp_shared) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb_sh rest kn tg md sh &&
  mvp_order_capb_sh rest kn tg md sh && mvp_copy_sorts_okb_sh rest kn tg md sh && mvp_copy_capb_sh rest kn tg md sh &&
  mvp_deps_capb_sh rest kn tg md sh && mvp_indexed_capb rest kn tg md && mvp_indices_okb kn tg md.

Lemma mvp_nested_cap_checksb_sh_eq rest kn md :
  mvp_nested_cap_checksb_sh rest kn md (NestedMvpShare.mvp_share rest kn (mvp_target_name rest kn) md) =
  mvp_nested_cap_checksb rest kn md.
Proof.
  rewrite /mvp_nested_cap_checksb_sh /mvp_nested_cap_checksb. cbv zeta.
  rewrite mvp_copies_validb_sh_eq mvp_copy_capb_sh_eq mvp_order_capb_sh_eq mvp_copy_sorts_okb_sh_eq mvp_deps_capb_sh_eq.
  reflexivity.
Qed.

(** Run 50: every reader of the gate reads the shared record.  Until run 49
    the conjuncts [mvp_order_capb], [mvp_copy_sorts_okb], [mvp_deps_capb],
    the closedness of the captures inside [mvp_copy_capb_sh] and the count
    check [mvp_counts_okb] still called [mvp_occurrence] / [mvp_keys]
    directly, each call recomputing the inner keys of the block.  They now
    read [msh_ik] / [msh_keys] ([NestedMvpShareChecks.v], twins [_k] /
    [_sh] with proved equations), and the gate is stated with the record
    as an ARGUMENT ([mvp_nested_cap_okb_sh]) so that the arms can hand the
    same record to their own per-key checks.  [mvp_nested_cap_okb] is its
    value at [mvp_share]: the SAME boolean as before on every input
    ([mvp_nested_cap_okb_r30_eq], statement unchanged). *)
Definition mvp_counts_okb_in (rest : global_declarations) (keys : list mvp_key) : bool :=
  forallb (fun k => match mvp_container rest k with Some cmd => mvp_container_countb k.1.1 cmd | None => false end) keys.

Definition mvp_nested_transfer_okb_sh (rest : global_declarations) (md : mutual_inductive_body)
  (sh : NestedMvpShare.mvp_shared) : bool :=
  mvp_monomorphicb md && mvp_counts_okb_in rest sh.(NestedMvpShare.msh_keys).

Lemma mvp_nested_transfer_okb_sh_eq rest kn tg md :
  mvp_nested_transfer_okb_sh rest md (NestedMvpShare.mvp_share rest kn tg md) = mvp_nested_transfer_okb rest kn tg md.
Proof. rewrite /mvp_nested_transfer_okb_sh NestedMvpShare.mvp_share_keys. reflexivity. Qed.

Definition mvp_nested_cap_okb_sh (rest : global_declarations) (kn : kername) (md : mutual_inductive_body)
  (sh : NestedMvpShare.mvp_shared) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := sh.(NestedMvpShare.msh_mt) in
  mvp_nested_cap_checksb_sh rest kn md sh && mvp_nested_transfer_okb_sh rest md sh &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Definition mvp_nested_cap_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb_sh rest kn md (NestedMvpShare.mvp_share rest kn (mvp_target_name rest kn) md).

Lemma mvp_nested_cap_okb_r30_eq rest kn md : mvp_nested_cap_okb rest kn md = mvp_nested_cap_okb_r30 rest kn md.
Proof.
  rewrite /mvp_nested_cap_okb /mvp_nested_cap_okb_sh /mvp_nested_cap_okb_r30. cbv zeta.
  rewrite mvp_nested_cap_checksb_sh_eq mvp_nested_transfer_okb_sh_eq NestedMvpShare.mvp_share_mt. reflexivity.
Qed.

(** A block accepted by the capture gate carries no variance ([mvp_block_okb]). *)
Lemma mvp_nested_cap_okb_novar rest kn md : mvp_nested_cap_okb rest kn md -> md.(ind_variance) = None.
Proof.
  rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [hchk _] _] _] _] _].
  move: hchk => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [_ hblk] _] _] _] _] _] _] _] _] _].
  exact (proj1 (proj2 (proj1 (mvp_block_okb_spec md) hblk))).
Qed.

(** Item 6 (index contexts over the container parameters, scoped).  The
    capture gate as it was before item 6: the index contexts of every
    container closed and checked alone ([mvp_copy_g7e2_capb]), and the
    index arguments of the original occurrences checked against the
    container's index telescope ([mvp_order_okb true]).  It is kept as a
    reference (its result-index check is the literal [mvp_indexed_i6_capb]
    of that time): it implies the present gate ([mvp_nested_cap_okb_of_g7e2]),
    so no block accepted before item 6 is rejected, and the compiler
    [mvp_compile] was not changed, so its target is the same. *)
Definition mvp_nested_cap_g7e2_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_okb true rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_g7e2_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_i6_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_g7e2_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_g7e2_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_g7e2 rest kn md : mvp_nested_cap_g7e2_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_g7e2_okb mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_g7e2_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_g7e2 _ _ _ _ h8 h6) (mvp_copy_g7e2_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_i6 _ _ _ _ h10).
Qed.

(** E1, smallest instance (conversion certificates at result indices).  The
    capture gate as it was after item 6 and before E1: the result indices of
    the block's constructors compared syntactically
    ([mvp_indexed_i6_capb]).  It implies the present gate
    ([mvp_nested_cap_okb_of_i6]), and [mvp_compile] was not changed. *)
Definition mvp_nested_cap_i6_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_i6_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_i6_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_i6_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_i6 rest kn md : mvp_nested_cap_i6_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_i6_okb mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_i6_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_i6 _ _ _ _ h10).
Qed.

(** E1 step 1 (conversion inside the inference).  The capture gate as it
    was after the smallest instance of E1: the oracle used at the top
    comparison of a result index only ([mvp_indexed_e1a_capb]).  It implies
    the present gate ([mvp_nested_cap_okb_of_e1a]), and [mvp_compile] was
    not changed. *)
Definition mvp_nested_cap_e1a_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_e1a_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_e1a_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_e1a_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_e1a rest kn md : mvp_nested_cap_e1a_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1a_okb mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_e1a_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_e1a _ _ _ _ h10).
Qed.

(** E1 step 2 (congruence steps).  The capture gate as it was with the
    head-δ oracle ([mvp_indexed_e1b_capb]); it implies the present gate
    ([mvp_nested_cap_okb_of_e1b]), and [mvp_compile] was not changed. *)
Definition mvp_nested_cap_e1b_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_e1b_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_e1b_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_e1b_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_e1b rest kn md : mvp_nested_cap_e1b_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1b_okb mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_e1b_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_e1b _ _ _ _ h10).
Qed.

Lemma mvp_nested_cap_e1b_okb_of_e1a rest kn md : mvp_nested_cap_e1a_okb rest kn md -> mvp_nested_cap_e1b_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1a_okb /mvp_nested_cap_e1b_okb /mvp_nested_cap_e1a_checksb /mvp_nested_cap_e1b_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] ->] ->] ->] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_indexed_e1b_capb_of_e1a _ _ _ _ h10).
Qed.

(** E1 step 3 (copy-side and occurrence telescopes).  The capture gate as
    it was after E1 step 2: the lead restriction of the copies, the index
    contexts of the containers and the index arguments of the original
    occurrences compared syntactically ([mvp_order_e1c_capb],
    [mvp_copy_e1c_capb]).  It implies the present gate
    ([mvp_nested_cap_okb_of_e1c]), and [mvp_compile] was not changed.  The
    earlier reference gates above ([i6], [e1a], [e1b]) are stated with these
    literal order and copy checks. *)
Definition mvp_nested_cap_e1c_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_e1c_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_e1c_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_e1c rest kn md : mvp_nested_cap_e1c_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1c_okb mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_e1c_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] ->] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8).
Qed.

Lemma mvp_nested_cap_e1c_okb_of_e1b rest kn md : mvp_nested_cap_e1b_okb rest kn md -> mvp_nested_cap_e1c_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1b_okb /mvp_nested_cap_e1c_okb /mvp_nested_cap_e1b_checksb /mvp_nested_cap_e1c_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] ->] ->] ->] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_indexed_capb_of_e1b _ _ _ _ h10).
Qed.

Lemma mvp_nested_cap_e1a_okb_of_i6 rest kn md : mvp_nested_cap_i6_okb rest kn md -> mvp_nested_cap_e1a_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_i6_okb /mvp_nested_cap_e1a_okb /mvp_nested_cap_i6_checksb /mvp_nested_cap_e1a_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] ->] ->] ->] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_indexed_e1a_capb_of_i6 _ _ _ _ h10).
Qed.

Lemma mvp_nested_cap_i6_okb_of_g7e2 rest kn md : mvp_nested_cap_g7e2_okb rest kn md -> mvp_nested_cap_i6_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_g7e2_okb /mvp_nested_cap_i6_okb /mvp_nested_cap_g7e2_checksb /mvp_nested_cap_i6_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] ->] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_e1c_capb_of_g7e2 _ _ _ _ h8 h6) (mvp_copy_g7e2_capb_e1c _ _ _ _ h8).
Qed.

Lemma mvp_nested_okb_copy rest kn md :
  mvp_nested_okb rest kn md -> mvp_copy_okb rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _] _] _]. exact h.
Qed.

(** Capture mode only extends the closed mode: a block passing the capture
    checks whose copy restriction holds in its closed form already passes
    [mvp_nested_okb]. *)
Lemma mvp_nested_okb_deps rest kn md :
  mvp_nested_okb rest kn md -> mvp_deps_okb rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _] _]. exact h.
Qed.

(** G7b-2: the capture gate uses the weak dependency check
    [mvp_deps_capb]; the closed gate keeps the strict one, from which the
    absence of captures is derived ([mvp_deps_okb_simple]).  So the closed
    form of the copy restriction alone no longer brings a capture-mode
    block back to the closed gate: the strict dependency check is needed
    too. *)
Lemma mvp_nested_okb_indexed rest kn md :
  mvp_nested_okb rest kn md -> mvp_indexed_okb rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _]. exact h.
Qed.

Lemma mvp_nested_okb_order rest kn md :
  mvp_nested_okb rest kn md -> mvp_order_okb false rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _] _] _] _] _]. exact h.
Qed.

(** G7d: the capture gate reads the result indices with the
    application-aware check [mvp_indexed_capb]; the closed gate keeps
    [mvp_indexed_okb].  So coming back to the closed gate also needs the
    closed form of that check.  G7d-2: likewise for the order checks
    ([mvp_order_okb true] in the capture gate, [mvp_order_okb false] in the
    closed gate; since item 6 the capture gate has [mvp_order_capb]). *)
Lemma mvp_nested_okb_of_cap rest kn md :
  mvp_nested_cap_okb rest kn md -> mvp_copy_okb rest kn (mvp_target_name rest kn) md ->
  mvp_deps_okb rest kn (mvp_target_name rest kn) md ->
  mvp_indexed_okb rest kn (mvp_target_name rest kn) md ->
  mvp_order_okb false rest kn (mvp_target_name rest kn) md -> mvp_nested_okb rest kn md.
Proof.
  rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_okb /mvp_nested_cap_checksb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] _] h7] _] _] _] h11] h12] h13] h14] h15] _] hc hd hi h6.
  now rw h1 h2 h3 h4 h5 h6 h7 hc hd hi h11 h12 h13 h14 h15.
Qed.

End WithOrc1.

Section AtNone1.
(* The gate of the checked environments as it was before E2: every check at
   the external inputs that refuse every lift and carry no trace
   ([mvp_orc_none]). *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

Fixpoint mvp_env_okb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb rest
  | (kn, InductiveDecl md) :: rest =>
    (plain_blockb kn md || mvp_nested_okb rest kn md || mvp_nested_cap_okb rest kn md) && mvp_env_okb rest
  end.

(** The nested interpretation of a checked environment: plain blocks by
    [block_step], closed-mode nested blocks ([mvp_copy_okb] and the strict
    dependency check [mvp_deps_okb]) by [nested_step], capture-mode nested
    blocks by [nested_tau_step].  (Before G7b-2 the discriminator was
    [mvp_copy_okb] alone; both gates then contained [mvp_deps_okb], so the
    branch taken on a block accepted then is unchanged.  G7d adds
    [mvp_indexed_okb] to the discriminator: both gates contained it before
    G7d, so the branch taken on a block accepted then is again unchanged;
    a block whose result indices pass only the application-aware check
    [mvp_indexed_capb] is a capture-mode block.  G7d-2 adds
    [mvp_order_okb false] in the same way: both gates contained the order
    check in that (then only) form.) *)
Fixpoint genv_checked (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, d) :: rest =>
    let g := genv_checked rest in
    match d with
    | ConstantDecl cb => mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
    | InductiveDecl mdecl =>
      if plain_blockb kn mdecl then block_step g kn mdecl
      else
        let tg := mvp_target_name rest kn in
        let mt := mvp_compile rest kn tg mdecl in
        if mvp_copy_okb rest kn tg mdecl && mvp_deps_okb rest kn tg mdecl && mvp_indexed_okb rest kn tg mdecl &&
           mvp_order_okb false rest kn tg mdecl
        then nested_step g kn tg mt #|mdecl.(ind_bodies)|
        else nested_tau_step g kn tg mt (mvp_caps_fn rest kn tg mdecl) #|mdecl.(ind_bodies)|
    end
  end.

(** The propositional reading of [mvp_env_okb]. *)
Fixpoint mvp_env_ok (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => mvp_env_ok rest
  | (kn, InductiveDecl md) :: rest =>
    ((supported_decl kn md /\ plain_decl kn md) \/ mvp_nested_okb rest kn md \/ mvp_nested_cap_okb rest kn md) /\
    mvp_env_ok rest
  end.

Lemma plain_blockb_spec kn md : plain_blockb kn md <-> supported_decl kn md /\ plain_decl kn md.
Proof.
  rewrite /plain_blockb -supported_declb_spec -plain_declb_spec.
  split; [move/andP; tauto|intros [-> ->]; reflexivity].
Qed.

Lemma mvp_env_okbP decls : reflect (mvp_env_ok decls) (mvp_env_okb decls).
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [now constructor|exact IH|].
  destruct IH as [h|h].
  - rewrite andb_true_r. destruct (plain_blockb kn md) eqn:hp; cbn.
    + constructor. split; [left; exact (proj1 (plain_blockb_spec kn md) hp)|exact h].
    + destruct (mvp_nested_okb rest kn md) eqn:hn; cbn; [constructor; split; [right; left; reflexivity|exact h]|].
      destruct (mvp_nested_cap_okb rest kn md) eqn:hn2; constructor; [split; [right; right; reflexivity|exact h]|].
      intros [[hpl|[hn'|hn']] _]; [|discriminate|discriminate].
      rewrite (proj2 (plain_blockb_spec kn md) hpl) in hp. discriminate.
  - rewrite andb_false_r. constructor. intros [_ h']. exact (h h').
Qed.

End AtNone1.

Section WithOrc2.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (hftnil : NestedMvpCompile.mvp_ftl = []).

Lemma mvp_nested_okb_spec rest kn md : mvp_nested_okb rest kn md ->
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_block_checksb rest kn md /\ mvp_nested_transfer_okb rest kn tg md /\
  closedu_mindb md /\ closedu_mindb mt /\ no_projsb md.
Proof. unfold mvp_nested_okb; cbv zeta. move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  repeat split; assumption.
Qed.

Lemma assumptions_context_length (Γ : context) : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof.
  induction Γ as [|d Γ IH]; cbn; [reflexivity|]. rewrite /is_assumption.
  destruct (decl_body d); cbn; [discriminate|]. intros h. now rewrite IH.
Qed.

(** The scope closedness of a typed nested source: [mvp_closedb] follows from
    the typing of the block, as [bo_closed] on the plain path. *)
Lemma mvp_closedb_typed {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md.
Proof.
  intros wfr hfresh IH hud hon. rw /mvp_closedb. apply forallb_forall. intros b hin.
  destruct (In_nth_error _ _ hin) as [i hi]. apply/andP; split; cycle 1.
  { destruct (realized_sound_in _ _ (ind_universes md) _ IH wfr eq_refl) as [sndr _].
    eapply tclosed_impl; [|exact (ind_indices_closed _ _ sndr _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hon) hi))].
    intros c h. exact (declared_name_cons _ _ _ _ _ _ h). }
  apply ind_closedb_complete.
  eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
  intros c h. exact h.
Qed.

(** Run 9 (O2): the certificate of ONE occurrence with the previous
    (source) key arguments, and the container half of the certificate for
    every key (inner keys included), which is all the tau route uses. *)
Lemma mvp_occ_key_certb {cf : checker_flags} univs retro rest kn md (g : genv) ind' ui args cs q :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  mvp_iocc rest kn (tInd ind' ui args) = true ->
  ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) (tInd ind' ui args) ->
  no_ind_occ (mvp_target_name rest kn) (tInd ind' ui args) ->
  mvp_key_certb rest (mvp_target_name rest kn) md
    (inductive_mind ind', ui, map (fun a => nested_map_names (mvp_rename kn (mvp_target_name rest kn)) (mvp_abstract cs q a))
       (firstn (mvp_ind_npars rest ind' args) args)).
Proof.
  intros wfr IH hn hbd htg. set (tg := mvp_target_name rest kn) in *.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hl & hbody & hic & hnp' & hlen' & _).
  have hics := proj1 (mvp_icontainer_spec _) hic.
  rewrite hnp'.
  rw /mvp_key_certb /mvp_container /= hl. apply/andP; split.
  - cbn in hbd, htg. move/andP: hbd => [_ hbd]. move/andP: htg => [_ htg].
    rw forallb_map. apply forallb_forall. intros a ha.
    have {}ha : In a args by rewrite -(firstn_skipn (ind_npars cdecl) args); apply in_or_app; left.
    move: hbd => /forallb_forall /(_ a ha) hba. move: htg => /forallb_forall /(_ a ha) hta.
    rw /mvp_rename. apply spine_below_map_names.
    + apply spine_below_abstract. exact (ind_occ_ok_spine _ _ _ _ (fun i h => h) hba).
    + apply spine_below_abstract. exact (no_ind_occ_spine _ _ _ hta).
  - have hcf := container_fields_typed univs retro rest tg _ cdecl wfr (mvp_target_name_fresh rest kn) hl.
    rw /mvp_container_ok. apply forallb_forall. intros bc hbc. apply forallb_forall. intros ct hct.
    destruct (In_nth_error _ _ hbc) as [i hi].
    have hcl := rm_closed _ _ IH (mkInd (inductive_mind ind') i) cdecl bc (conj (lookup_global_In_decl _ _ _ hl) hi).
    destruct hcl as [_ _ hctors]. move: (proj1 (Forall_forall _ _) hctors ct hct) => [hta _].
    move: hcf => /forallb_forall /(_ bc hbc) /forallb_forall /(_ ct hct) hcf.
    cbn. apply (mvp_container_fields_ok_of (declared_name (mk_global_env univs rest retro))).
    + rw Nat.add_0_l -(ics_count _ hics). exact hta.
    + rw forallb_rev. exact hcf.
Qed.

Lemma mvp_keys_container_ok {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  mvp_source_okb md ->
  forall k cmd, In k (mvp_keys rest kn (mvp_target_name rest kn) md) -> mvp_container rest k = Some cmd ->
  mvp_container_ok (mvp_target_name rest kn) k cmd.
Proof.
  intros wfr IH hsrc k cmd hk hcm. set (tg := mvp_target_name rest kn) in *.
  destruct (mvp_keys_ok rest kn tg md hsrc k hk) as [[cmd' [e [hic _]]] _]. rw hcm in e. injection e as <-.
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have hl : lookup_global rest k.1.1 = Some (InductiveDecl cmd).
  { move: hcm. rw /mvp_container. destruct (lookup_global rest k.1.1) as [[|cd]|]; try discriminate. now intros [= ->]. }
  have hcf := container_fields_typed univs retro rest tg _ cmd wfr (mvp_target_name_fresh rest kn) hl.
  rw /mvp_container_ok. apply forallb_forall. intros bc hbc. apply forallb_forall. intros ct hct.
  destruct (In_nth_error _ _ hbc) as [i hi].
  have hcl := rm_closed _ _ IH (mkInd k.1.1 i) cmd bc (conj (lookup_global_In_decl _ _ _ hl) hi).
  destruct hcl as [_ _ hctors]. move: (proj1 (Forall_forall _ _) hctors ct hct) => [hta _].
  move: hcf => /forallb_forall /(_ bc hbc) /forallb_forall /(_ ct hct) hcf.
  cbn. apply (mvp_container_fields_ok_of (declared_name (mk_global_env univs rest retro))).
  + rw Nat.add_0_l -(ics_count _ hics). exact hta.
  + rw forallb_rev. exact hcf.
Qed.

Lemma mvp_icontainer_ok_of_count target k cmd :
  mvp_container_ok target k cmd -> mvp_container_countb k.1.1 cmd -> mvp_icontainer_ok target k cmd.
Proof.
  rewrite /mvp_container_ok /mvp_container_countb /mvp_icontainer_ok.
  move=> /forallb_forall hok /forallb_forall hcnt. apply forallb_forall. intros bc hbc.
  move: (hok bc hbc) (hcnt bc hbc) => /forallb_forall hok' /forallb_forall hcnt'.
  apply forallb_forall. intros c hc. move: (hok' c hc) (hcnt' c hc) => hf /andP [hfc ->].
  by rewrite (mvp_icontainer_fields_ok_of _ _ _ _ _ _ _ _ hf hfc).
Qed.

(** Task 4: the occurrence certificate [mvp_occurrences_okb] follows from
    the typing of the block and of the containers ([container_fields_typed]),
    the scope closedness of the containers ([rm_closed]) and the target
    freeness of the source fields (checked by [mvp_fields_okb]).  Run 9:
    the certificate bounds the heads of the key arguments below the
    originals, which fails for a reference to an earlier copy; the closed
    gate refuses such a key ([mvp_args_okb_arg_c]), hence the hypothesis
    [mvp_copy_okb]. *)
Lemma mvp_occurrences_okb_bounded {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  mvp_bounded_okb kn md ->
  mvp_fields_okb rest kn (mvp_target_name rest kn) md ->
  mvp_copy_okb rest kn (mvp_target_name rest kn) md ->
  mvp_occurrences_okb rest kn (mvp_target_name rest kn) md.
Proof.
  intros wfr IH hbd hfo copy. set (tg := mvp_target_name rest kn) in *.
  rw /mvp_occurrences_okb. apply forallb_forall. intros k hk. have hk0 := hk.
  (* run 9 stage 4: the key of an occurrence reachable from a field *)
  destruct (mvp_keys_inv_reach rest kn tg md k hk) as (b & c & Ξ1 & d & Ξ2 & q & t & ind & args & hb & hc & e & hr & ho & et & _ & _).
  have hdin : In d (cstr_args c) by apply in_rev; rewrite e; apply in_or_app; right; left.
  move: hbd => /forallb_forall /(_ b hb) /forallb_forall /(_ c hc) /forallb_forall /(_ d hdin) hbd.
  move: hfo => /forallb_forall /(_ b hb) /forallb_forall /(_ c hc) /forallb_forall /(_ d hdin) /andP [htg _].
  have [hbt htt] : ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) t /\ no_ind_occ tg t.
  { refine (mvp_reach_pres rest kn (fun t => ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) t /\ no_ind_occ tg t) _ _ _ _ _ _ _ _ hr (conj hbd htg)).
    - intros ind0 u0 args0 a0 [h1 h2] ha0. cbn in h1, h2. move/andP: h1 => [_ h1]. move/andP: h2 => [_ h2].
      split; [exact (proj1 (forallb_forall _ _) h1 a0 ha0)|exact (proj1 (forallb_forall _ _) h2 a0 ha0)].
    - intros na sA sS A B b0 [h1 h2]. cbn in h1, h2. move/andP: h1 => [_ h1]. move/andP: h2 => [_ h2]. by split.
    - intros s0 s0' b0 [h1 h2]. cbn in h1, h2. by split. }
  clear hr hbd htg. subst t. destruct k as [[km ui] kargs]. cbn in hbt, htt.
  set (g0 := mvp_first_occ rest kn (List.rev (cstr_args c))) in *.
  have [hn hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
  move: ho. rewrite /mvp_occurrence hn (proj2 (Nat.leb_le _ _) hle) /=.
  intros e0. injection e0 as ekm ekargs. subst km kargs.
  set (cs := mvp_occ_captures rest q (tInd ind ui args)) in *.
  have ekc : map (fun a => mvp_arg_c rest kn tg md g0 q cs a) (firstn (mvp_ind_npars rest ind args) args)
    = map (fun a => nested_map_names (mvp_rename kn tg) (mvp_abstract cs q a)) (firstn (mvp_ind_npars rest ind args) args).
  { destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & _).
    have hcmd0 : mvp_container rest (inductive_mind ind, ui,
        map (fun a => mvp_arg_c rest kn tg md g0 q cs a) (firstn (mvp_ind_npars rest ind args) args)) = Some cdecl
      by rw /mvp_container /= hlk.
    destruct (proj1 (proj1 (mvp_copy_okb_spec rest kn tg md) copy) _ _ hk0 hcmd0) as (_ & hargs0 & _).
    refine (mvp_args_okb_arg_c None rest tg md kn _ q _ _ (inductive_mind ind) ui cdecl _ _).
    - move: (mvp_target_name_fresh rest kn) => /fresh_global_iff_lookup_global_None. exact.
    - apply/mvp_args_okb_spec. exact hargs0. }
  rewrite ekc.
  have hbt' : ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) (tInd ind ui args) by exact hbt.
  have htt' : no_ind_occ tg (tInd ind ui args) by exact htt.
  exact (mvp_occ_key_certb univs retro rest kn md g _ _ _ _ _ wfr IH hn hbt' htt').
Qed.

Theorem mvp_occurrences_okb_typed {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_fields_okb rest kn (mvp_target_name rest kn) md ->
  mvp_copy_okb rest kn (mvp_target_name rest kn) md ->
  mvp_occurrences_okb rest kn (mvp_target_name rest kn) md.
Proof.
  intros wfr hfresh IH hud hon hfo copy.
  exact (mvp_occurrences_okb_bounded univs retro rest kn md g wfr IH
    (mvp_bounded_okb_typed univs retro rest kn md wfr hfresh hud hon) hfo copy).
Qed.

(** One nested step, from the checks and the typing of the source block. *)
Theorem nested_cons_checked {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  NestedMvpIContainer.mvp_cx = false -> NestedMvpIContainer.mvp_ssw = false ->
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_nested_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros hcx hsw wfr hfresh IH hud hon hck.
  destruct (mvp_nested_okb_spec rest kn md hck) as [hb0 [htr0 [cls [clt nop]]]].
  have hind : mvp_indices_okb kn (mvp_target_name rest kn) md by move: (hb0) => /andP [_ ->].
  have hb := mvp_block_checksb_of rest kn md hb0 (mvp_fields_closed_typed univs retro rest kn md wfr hfresh hud hon).
  have clo := mvp_closedb_typed univs retro rest kn md g wfr hfresh IH hud hon.
  have hpn : mvp_params_noocb kn (mvp_target_name rest kn) md
    := mvp_params_noocb_typed univs retro rest kn md wfr hfresh hon.
  have hbd : mvp_bounded_okb kn md := mvp_bounded_okb_typed univs retro rest kn md wfr hfresh hud hon.
  pose proof hb as hb'.
  unfold mvp_block_checksb in hb'.
  move: hb' => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hsrc hblk] hpa] hfo] _] _] _] hcopy] hdeps] _].
  have htr := mvp_transfer_okb_of rest kn _ md
    (mvp_occurrences_okb_typed univs retro rest kn md g wfr hfresh IH hud hon hfo hcopy) htr0.
  have hkc : forall k cmd, In k (mvp_keys rest kn (mvp_target_name rest kn) md) -> mvp_container rest k = Some cmd ->
      consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2.
  { intros k cmd hk hcm.
    exact (NestedMvpCtorTyping.mvp_key_consistent (mk_global_env univs rest retro) kn (mvp_target_name rest kn) md
      wfr hon hsrc k cmd hk hcm). }
  destruct (nested_target_step univs retro rest kn md g hcx hsw wfr IH hud hfresh hon hb) as [wft modeled].
  have hnp : md.(ind_npars) = #|md.(ind_params)|.
  { rewrite -(onNpars hon). exact (assumptions_context_length _ hpa). }
  exact (nested_env_model_cons univs retro rest kn md g hftnil wft modeled (rm_ok _ _ IH) hfresh
    (fun sel => nested_compiled_target_iblock_shape _ _ _ _ _ sel
                  (mvp_compile_itargetb rest kn (mvp_target_name rest kn) md hsrc hdeps hfo (mvp_copy_okb_capb _ _ _ _ hcx hcopy hdeps)))
    htr hcx hsw hcopy hkc hsrc hdeps hfo hbd hind hpn hpa hnp cls clt nop hud
    (proj1 (proj2 (proj1 (mvp_block_okb_spec md) hblk))) clo IH).
Qed.

(** ** G6b: one capture-mode nested step *)

(** The target step from the capture form of the copy restriction, with the
    indexed block shape of the compiled target. *)
Lemma nested_target_step_cap_gen {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc -> realized_env_model Σ0 g -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn tg md ->
  mvp_fields_okb rest kn tg md -> mvp_copies_validb rest kn tg md ->
  mvp_order_capb rest kn tg md -> mvp_copy_sorts_okb rest kn tg md -> mvp_copy_capb rest kn tg md ->
  mvp_deps_capb rest kn tg md -> mvp_s2_keys_okb rest kn tg md = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g tg mt) ×
  (forall sel, ModelNestedBlockRealization.iblock_shape mt sel).
Proof.
  intros Σ0 tg mt wfr acc IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  destruct (mvp_compiled_target_environment_gen (gcc := structural_guard_checker_correct)
              univs retro rest kn tg md wfr acc hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2)
    as [wft [onT [[hsup hpl] hsh]]].
  split; [exact wft|]. split; [|exact hsh].
  exact (G.realized_cons_block univs retro tg mt rest g wfr ftg IH hud onT hsup hpl).
Qed.

Lemma nested_target_step_cap {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  wf Σ0 -> realized_env_model Σ0 g -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn tg md ->
  mvp_fields_okb rest kn tg md -> mvp_copies_validb rest kn tg md ->
  mvp_order_capb rest kn tg md -> mvp_copy_sorts_okb rest kn tg md -> mvp_copy_capb rest kn tg md ->
  mvp_deps_capb rest kn tg md -> mvp_s2_keys_okb rest kn tg md = true ->
  wf (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g tg mt) ×
  (forall sel, ModelNestedBlockRealization.iblock_shape mt sel).
Proof.
  intros Σ0 tg mt wfr IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  exact (nested_target_step_cap_gen
    (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct))
    univs retro rest kn md g wfr (fun _ _ _ _ _ h => h) IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2).
Qed.

Lemma tau_cfields_free_of (P : kername -> bool) tg n q (T : context) :
  (forall c, P c -> negb (c == tg)) -> tclosed P (q + n) T -> tau_cfields_freeb tg n q T.
Proof.
  intros hP. induction T as [|d T IH] in q |- *; cbn; [reflexivity|].
  move=> /andP [/andP [hw _] hT].
  apply/andP; split; [exact (wfm_impl _ _ _ _ hP hw)|exact (IH (S q) hT)].
Qed.

(** The containers of a realized environment do not mention the fresh
    target name ([rm_closed]). *)
Lemma tau_container_free_typed {cf : checker_flags} univs retro rest tg (g : genv) (k : mvp_key) cmd :
  realized_env_model (mk_global_env univs rest retro) g -> fresh_global tg rest ->
  mvp_container rest k = Some cmd -> #|cmd.(ind_params)| = cmd.(ind_npars) ->
  tau_container_freeb tg cmd.
Proof.
  intros IH ftg hc hnp. rw /tau_container_freeb.
  have hl : lookup_global rest k.1.1 = Some (InductiveDecl cmd).
  { move: hc. rw /mvp_container. destruct (lookup_global rest k.1.1) as [[?|c]|]; try discriminate. now intros [= ->]. }
  have hP : forall c, declared_name (mk_global_env univs rest retro) c -> negb (c == tg).
  { intros c hc'. destruct (eqb_spec c tg) as [e|]; [|reflexivity]. exfalso.
    exact (declared_name_fresh univs retro tg rest c ftg hc' e). }
  apply forallb_forall. intros bc hbc. destruct (In_nth_error _ _ hbc) as [i hi].
  have hcl := rm_closed _ _ IH (mkInd k.1.1 i) cmd bc (conj (lookup_global_In_decl _ _ _ hl) hi).
  destruct hcl as [_ _ hctors].
  apply forallb_forall. intros ct hct.
  move: (proj1 (Forall_forall _ _) hctors ct hct) => [hta [hidx _]].
  rw -hnp. apply/andP; split.
  - exact (tau_cfields_free_of _ tg _ 0 _ hP hta).
  - apply forallb_forall. intros t ht.
    exact (wfm_impl _ _ _ _ hP (proj1 (forallb_forall _ _) hidx t ht)).
Qed.

(** One capture-mode nested step, from the checks and the typing of the
    source block. *)
(** Run 27: without the run 26 hypothesis [mvp_cx = false] (the τ side reads C3). *)
Theorem nested_tau_cons_checked_gen_c {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  mvp_s2_keys_okb rest kn (mvp_target_name rest kn) md = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro) -> accepts_production_positivity pc -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md ->
  mvp_tbl_fok rest (mvp_target_name rest kn) md kn -> mvp_nested_cap_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md)
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros hs2 wfr acc hfresh IH hud hon clo htbl hck.
  have wfg : wf (positivity_criterion := pc) (mk_global_env univs rest retro) := wf_production_transfer acc _ wfr.
  set (tg := mvp_target_name rest kn) in *.
  move: hck. rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_checksb /mvp_nested_transfer_okb -/tg.
  move=> /andP [/andP [/andP [/andP [/andP [hchk /andP [hmono hcnt]] cls] clt] nop] blk].
  move: hchk => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hshape hblk] hpa] hfo] hcv] hord] hsorts] hcopy] hdeps] hidx] hind].
  have hsrc : mvp_source_okb md
    := mvp_source_okb_of_shape md hshape (mvp_fields_closed_typed univs retro rest kn md wfg hfresh hud hon).
  have hpn : mvp_params_noocb kn tg md := mvp_params_noocb_typed univs retro rest kn md wfg hfresh hon.
  have hbd : mvp_bounded_okb kn md := mvp_bounded_okb_typed univs retro rest kn md wfg hfresh hud hon.
  have inoc := mvp_indices_nooc_typed univs retro rest kn md wfg hfresh hon.
  have mono : ind_universes md = Monomorphic_ctx by apply/mvp_monomorphicb_spec.
  have hcaps : mvp_caps_okb rest kn tg md by move: (hcv) => /andP [-> _].
  have nopi : tau_nopib tg (mvp_compile rest kn tg md) xpredT by move: (blk) => /andP [-> _].
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have hkc : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2.
  { intros k cmd hk hcm.
    exact (NestedMvpCtorTyping.mvp_key_consistent (mk_global_env univs rest retro) kn tg md wfg hon hsrc k cmd hk hcm). }
  have hkl : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      LevelSet.Subset (NestedMvpInfer.mvp_levels md cmd) (global_levels univs).
  { intros k cmd _ hcm.
    exact (@NestedMvpCtorTyping.mvp_key_levels _ _ _ pst _ (mk_global_env univs rest retro) kn md wfg hud hfresh hon k cmd hcm). }
  destruct (nested_target_step_cap_gen univs retro rest kn md g wfr acc IH hud hfresh hon
              hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2) as [wft [modeled hsh]].
  have hnp : md.(ind_npars) = #|md.(ind_params)|.
  { rewrite -(onNpars hon). exact (assumptions_context_length _ hpa). }
  have certs : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      tau_icopies_certb tg (mvp_compile rest kn tg md) k.1.1 cmd (fun _ => true) k.1.2
        (mvp_copy_indices rest kn tg md k cmd) #|mvp_key_caps rest kn tg md k| k.2
        (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true.
  { intros k cmd hk hcm.
    have hok : mvp_icontainer_ok tg k cmd.
    { apply mvp_icontainer_ok_of_count.
      - exact (mvp_keys_container_ok univs retro rest kn md g wfr IH hsrc k cmd hk hcm).
      - move: (proj1 (forallb_forall _ _) hcnt k hk). now rw hcm. }
    have hcnt' : #|cmd.(ind_params)| = cmd.(ind_npars).
    { destruct (mvp_keys_ok rest kn tg md hsrc k hk) as [[cmd' [e [hic _]]] _]. rw hcm in e. injection e as <-.
      exact (ics_count _ (proj1 (mvp_icontainer_spec _) hic)). }
    have hfree := tau_container_free_typed univs retro rest tg g k cmd IH ftg hcm hcnt'.
    destruct (mvp_copy_capb_spec rest kn tg md hcopy) as [hkeys _].
    destruct (hkeys k cmd hk hcm) as (_ & _ & _ & _ & _ & _ & hbk).
    exact (tau_compile_icopies_certb rest kn tg md k cmd htbl hk hcm hok hfree hbk nopi). }
  have capsc : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j ->
      mvp_caps_fn rest kn tg md j = #|mvp_key_caps rest kn tg md k|.
  { intros k cmd b j hk hcm. rw /mvp_copy_indices nth_error_map.
    destruct (nth_error (seq 0 #|ind_bodies cmd|) b) as [b'|] eqn:hb; [|discriminate]. cbn. intros [= <-].
    have hlt := nth_error_Some_length hb. rw length_seq in hlt.
    have e' : b' = b by (move: hb; rw nth_error_seq (proj2 (Nat.ltb_lt _ _) hlt); now intros [= <-]).
    subst b'. rw /mvp_caps_fn.
    have -> : (#|ind_bodies md| + mvp_base rest kn tg md k + b <? #|ind_bodies md|) = false by apply Nat.ltb_ge; lia.
    replace (#|ind_bodies md| + mvp_base rest kn tg md k + b - #|ind_bodies md|) with (mvp_base rest kn tg md k + b) by lia.
    apply (mvp_caps_in_base rest (fun k => #|mvp_key_caps rest kn tg md k|) _ k b hk).
    now rw /mvp_width hcm. }
  exact (tau_env_model_cons univs retro rest kn md g (block_step g tg (mvp_compile rest kn tg md)) (mvp_caps_fn rest kn tg md)
    modeled (rm_ok _ _ IH) (block_step_ok g tg _ (rm_ok _ _ IH)) (block_step_target_of g tg _) wfr IH hfresh
    (hsh (fun _ => true)) mono hcopy hkc hkl blk certs capsc (mvp_caps_fn_original rest kn tg md)
    hsrc hdeps hfo hbd hcaps hind hpn hpa hnp cls clt nop hud (proj1 (proj2 (proj1 (mvp_block_okb_spec md) hblk))) inoc clo).
Qed.

(** The run 26 statement. *)
Theorem nested_tau_cons_checked_gen {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  NestedMvpIContainer.mvp_cx = false -> NestedMvpIContainer.mvp_ssw = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro) -> accepts_production_positivity pc -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md ->
  mvp_tbl_fok rest (mvp_target_name rest kn) md kn -> mvp_nested_cap_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md)
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros _ hsw. exact (nested_tau_cons_checked_gen_c (pc := pc) (pst := pst) (hup := hup) univs retro rest kn md g (mvp_s2_keys_okb_off _ _ _ _ hsw)).
Qed.

(** Run 27: without the run 26 hypothesis [mvp_cx = false] (the τ side reads C3). *)
Theorem nested_tau_cons_checked_c {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  mvp_s2_keys_okb rest kn (mvp_target_name rest kn) md = true ->
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_tbl_fok rest (mvp_target_name rest kn) md kn -> mvp_nested_cap_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md)
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros hs2 wfr hfresh IH hud hon htbl hck.
  exact (nested_tau_cons_checked_gen_c
    (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct))
    univs retro rest kn md g hs2 wfr (fun _ _ _ _ _ h => h) hfresh IH hud hon
    (mvp_closedb_typed univs retro rest kn md g wfr hfresh IH hud hon) htbl hck).
Qed.

(** The run 26 statement. *)
Theorem nested_tau_cons_checked {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  NestedMvpIContainer.mvp_cx = false -> NestedMvpIContainer.mvp_ssw = false ->
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_tbl_fok rest (mvp_target_name rest kn) md kn -> mvp_nested_cap_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md)
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros _ hsw. exact (nested_tau_cons_checked_c (hup := hup) univs retro rest kn md g (mvp_s2_keys_okb_off _ _ _ _ hsw)).
Qed.

End WithOrc2.

Section AtNone2.
(* The gate of the checked environments as it was before E2: every check at
   the external inputs that refuse every lift and carry no trace
   ([mvp_orc_none]). *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

(** B4: environment induction. *)
Theorem nested_env_model {cf : checker_flags} univs retro decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (plain_blockb kn md) eqn:hp.
    + destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
      exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
    + cbn in hblk.
      destruct (mvp_copy_okb rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                mvp_order_okb false rest kn (mvp_target_name rest kn) md) eqn:hco.
      * apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (ft := mvp_ft_nil) eq_refl univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon).
        destruct (mvp_nested_okb rest kn md) eqn:hn; [reflexivity|].
        rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor]. exact (mvp_nested_okb_of_cap rest kn md hblk hco hde hix hor).
      * destruct (mvp_nested_okb rest kn md) eqn:hn.
        { exfalso. have h' := mvp_nested_okb_copy rest kn md hn. have h'' := mvp_nested_okb_deps rest kn md hn.
          have h3 := mvp_nested_okb_indexed rest kn md hn. have h4 := mvp_nested_okb_order rest kn md hn.
          rw h' h'' h3 h4 in hco. discriminate. }
        exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
Qed.

End AtNone2.
(** * E2 stage 1: the extended gate

    [mvp_env_okb_x] is [mvp_env_okb] with one more alternative per block: the
    capture gate [mvp_nested_cap_okb] at the external inputs [orc] (the lift
    oracle [mvp_upb], [NestedMvpInfer.v]).  The closed gate and the capture
    gate of [mvp_env_okb] are kept at the inputs that refuse every lift
    ([mvp_orc_none]), so the extension is of the [old || new] form:
    [mvp_env_okb_x_of] below, with no monotonicity argument.  The
    interpretation is the same [genv_checked]: its discriminator between
    [nested_step] and [nested_tau_step] is unchanged (closed-mode checks at
    [mvp_orc_none]) and neither [mvp_compile] nor [mvp_caps_fn] reads the
    inputs.  The oracle is trusted only through [mvp_up_sound]: every
    accepted lift pair is a [leq_sort] of the global constraints. *)
Section Extended.
Context {orc : NestedMvpInfer.mvp_orc}.
Local Notation o0 := NestedMvpInfer.mvp_orc_none.

(** Run 19: the run 18 form (four alternatives, every one at the default
    [mvp_hx_off]: the run 18 parameter-open hole arm and the replay of
    declared predecessors are not reached), kept under its own name. *)
Fixpoint mvp_env_okb_x_r18 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_x_r18 rest
  | (kn, InductiveDecl md) :: rest =>
    (plain_blockb kn md || mvp_nested_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := orc) rest kn md) && mvp_env_okb_x_r18 rest
  end.

(** Run 19: the extended gate has a fifth alternative, the capture gate at
    [orc] with the run 18 arms switched on ([mvp_hx_on]); the four earlier
    alternatives are those of [mvp_env_okb_x_r18], untouched. *)
Fixpoint mvp_env_okb_x (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_x rest
  | (kn, InductiveDecl md) :: rest =>
    (plain_blockb kn md || mvp_nested_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := orc) rest kn md ||
     mvp_nested_cap_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md) && mvp_env_okb_x rest
  end.

Lemma mvp_env_okb_x_of_r18 decls : mvp_env_okb_x_r18 decls -> mvp_env_okb_x decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [-> h]. now rw (IH h).
Qed.

(** Everything accepted by [mvp_env_okb] is accepted by the run 18
    extended gate, whatever the inputs. *)
Lemma mvp_env_okb_x_r18_of decls : mvp_env_okb decls -> mvp_env_okb_x_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [-> h]. now rw (IH h).
Qed.

(** Everything accepted by [mvp_env_okb] is accepted by the extended gate,
    whatever the inputs. *)
Lemma mvp_env_okb_x_of decls : mvp_env_okb decls -> mvp_env_okb_x decls.
Proof. intros h. exact (mvp_env_okb_x_of_r18 _ (mvp_env_okb_x_r18_of _ h)). Qed.

(** [mvp_nested_okb_of_cap] from the capture gate at [orc]: the conjuncts
    that the closed gate does not replace do not read the inputs. *)
Lemma mvp_nested_okb_of_cap_x (hxf : NestedMvpIContainer.mvp_hxf) rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := hxf) rest kn md ->
  mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md ->
  mvp_deps_okb rest kn (mvp_target_name rest kn) md ->
  mvp_indexed_okb rest kn (mvp_target_name rest kn) md ->
  mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md -> mvp_nested_okb (orc := o0) rest kn md.
Proof.
  rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_okb /mvp_nested_cap_checksb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] _] h7] _] _] _] h11] h12] h13] h14] h15] _] hc hd hi h6.
  now rw h1 h2 h3 h4 h5 h6 h7 hc hd hi h11 h12 h13 h14 h15.
Qed.

(** Run 38: [mvp_nested_okb_of_cap_x] across two flag records that agree on
    every field but [mvp_hx] / [mvp_ox] / [mvp_px].  The closed-gate side is
    moved from [h] to [h'] by rewriting with the [_kxr] equations
    ([Section GateKXR]), never by conversion (two literal records would make
    the conversion compare dead [if mvp_lsw] branches). *)
Lemma mvp_counts_okb_kxr (h1 h2 : NestedMvpIContainer.mvp_hxf) :
  @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h2 ->
  @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h2 ->
  @NestedMvpIContainer.mvp_ux h1 = @NestedMvpIContainer.mvp_ux h2 ->
  @NestedMvpIContainer.mvp_sx h1 = @NestedMvpIContainer.mvp_sx h2 ->
  @NestedMvpIContainer.mvp_wx h1 = @NestedMvpIContainer.mvp_wx h2 ->
  @NestedMvpIContainer.mvp_nx h1 = @NestedMvpIContainer.mvp_nx h2 ->
  @NestedMvpIContainer.mvp_lx h1 = @NestedMvpIContainer.mvp_lx h2 ->
  @NestedMvpIContainer.mvp_lc h1 = @NestedMvpIContainer.mvp_lc h2 ->
  @NestedMvpIContainer.mvp_li h1 = @NestedMvpIContainer.mvp_li h2 ->
  @NestedMvpIContainer.mvp_gsw h1 = @NestedMvpIContainer.mvp_gsw h2 ->
  mvp_counts_okb (hxf := h1) = mvp_counts_okb (hxf := h2).
Proof. intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10. rewrite /mvp_counts_okb (mvp_keys_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10). reflexivity. Qed.

Lemma mvp_nested_okb_kxr (h1 h2 : NestedMvpIContainer.mvp_hxf) rest kn md :
  @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h2 ->
  @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h2 ->
  @NestedMvpIContainer.mvp_ux h1 = @NestedMvpIContainer.mvp_ux h2 ->
  @NestedMvpIContainer.mvp_sx h1 = @NestedMvpIContainer.mvp_sx h2 ->
  @NestedMvpIContainer.mvp_wx h1 = @NestedMvpIContainer.mvp_wx h2 ->
  @NestedMvpIContainer.mvp_nx h1 = @NestedMvpIContainer.mvp_nx h2 ->
  @NestedMvpIContainer.mvp_lx h1 = @NestedMvpIContainer.mvp_lx h2 ->
  @NestedMvpIContainer.mvp_lc h1 = @NestedMvpIContainer.mvp_lc h2 ->
  @NestedMvpIContainer.mvp_li h1 = @NestedMvpIContainer.mvp_li h2 ->
  @NestedMvpIContainer.mvp_gsw h1 = @NestedMvpIContainer.mvp_gsw h2 ->
  mvp_nested_okb (orc := o0) (hxf := h1) rest kn md = mvp_nested_okb (orc := o0) (hxf := h2) rest kn md.
Proof.
  intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10.
  rewrite /mvp_nested_okb /mvp_nested_block_checksb /mvp_nested_transfer_okb
    (mvp_fields_okb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_copies_validb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10)
    (mvp_order_okb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_copy_sorts_okb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10)
    (mvp_copy_okb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_indexed_okb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10)
    (mvp_counts_okb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_deps_gokb_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_compile_kxr h1 h2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10).
  reflexivity.
Qed.

Lemma mvp_nested_okb_of_cap_xx (h h' : NestedMvpIContainer.mvp_hxf) rest kn md :
  @NestedMvpIContainer.mvp_kx h = @NestedMvpIContainer.mvp_kx h' ->
  @NestedMvpIContainer.mvp_cx h = @NestedMvpIContainer.mvp_cx h' ->
  @NestedMvpIContainer.mvp_ux h = @NestedMvpIContainer.mvp_ux h' ->
  @NestedMvpIContainer.mvp_sx h = @NestedMvpIContainer.mvp_sx h' ->
  @NestedMvpIContainer.mvp_wx h = @NestedMvpIContainer.mvp_wx h' ->
  @NestedMvpIContainer.mvp_nx h = @NestedMvpIContainer.mvp_nx h' ->
  @NestedMvpIContainer.mvp_lx h = @NestedMvpIContainer.mvp_lx h' ->
  @NestedMvpIContainer.mvp_lc h = @NestedMvpIContainer.mvp_lc h' ->
  @NestedMvpIContainer.mvp_li h = @NestedMvpIContainer.mvp_li h' ->
  @NestedMvpIContainer.mvp_gsw h = @NestedMvpIContainer.mvp_gsw h' ->
  mvp_nested_cap_okb (orc := orc) (hxf := h) rest kn md ->
  mvp_copy_okb (orc := o0) (hxf := h') rest kn (mvp_target_name rest kn) md ->
  mvp_deps_gokb (hxf := h') false rest kn (mvp_target_name rest kn) md ->
  mvp_indexed_okb (hxf := h') rest kn (mvp_target_name rest kn) md ->
  mvp_order_okb (orc := o0) (hxf := h') false rest kn (mvp_target_name rest kn) md ->
  mvp_nested_okb (orc := o0) (hxf := h') rest kn md.
Proof.
  intros e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hc hco hde hix hor.
  rewrite -(mvp_nested_okb_kxr h h' rest kn md e1 e2 e3 e4 e5 e6 e7 e8 e9 e10).
  rewrite -(mvp_copy_okb_kxr h h' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) in hco.
  rewrite -(mvp_indexed_okb_kxr h h' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) in hix.
  rewrite -(mvp_deps_gokb_kxr h h' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) in hde.
  rewrite -(mvp_order_okb_kxr h h' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) in hor.
  exact (mvp_nested_okb_of_cap_x h rest kn md hc hco hde hix hor).
Qed.

(** B4 for the extended gate: the same interpretation [genv_checked]. *)
Theorem nested_env_model_x {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_x decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (plain_blockb kn md) eqn:hp.
    + destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
      exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
    + cbn in hblk.
      destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
      * apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
                 univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon).
        destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn; [reflexivity|].
        rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor].
        destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
        { exact (mvp_nested_okb_of_cap (orc := o0) rest kn md hc0 hco hde hix hor). }
        (* Run 29: the last two alternatives are split with [orb_true_elim]
           (no occurrence search: a [destruct .. eqn] on the capture gate
           compares it with its copy at the other flag record, about 20 s). *)
        destruct (orb_true_elim _ _ hblk) as [hb|hX].
        { have hc1 : mvp_nested_cap_okb (orc := orc) rest kn md = true := hb.
          exact (mvp_nested_okb_of_cap_x _ rest kn md hc1 hco hde hix hor). }
        exact (mvp_nested_okb_of_cap_xx NestedMvpIContainer.mvp_hx_on NestedMvpIContainer.mvp_hx_off rest kn md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hX hco hde hix hor).
      * destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn.
        { exfalso. have h' := mvp_nested_okb_copy (orc := o0) rest kn md hn.
          have h'' := mvp_nested_okb_deps (orc := o0) rest kn md hn.
          have h3 := mvp_nested_okb_indexed (orc := o0) rest kn md hn.
          have h4 := mvp_nested_okb_order (orc := o0) rest kn md hn.
          rw h' h'' h3 h4 in hco. discriminate. }
        destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
        { exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _)
                   univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc0). }
        destruct (orb_true_elim _ _ hblk) as [hb|hX].
        { have hc1 : mvp_nested_cap_okb (orc := orc) rest kn md = true := hb.
          exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (hup := hup)
                 univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc1). }
        (* Run 38: move the goal to [mvp_hx_on] by rewriting (no conversion
           between the two flag records). *)
        rewrite (mvp_compile_kx NestedMvpIContainer.mvp_hx_off NestedMvpIContainer.mvp_hx_on _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
          (mvp_caps_fn_kx NestedMvpIContainer.mvp_hx_off NestedMvpIContainer.mvp_hx_on _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        exact (nested_tau_cons_checked (orc := orc) (hup := hup) (hxf := NestedMvpIContainer.mvp_hx_on)
                 univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hX).
Qed.

End Extended.

(** The decidable instance.  The lift oracle is the universe checker
    [leq0_universe_check] on the global constraints of the environment,
    run once on each of the candidate [pairs] ([mvp_orc_memo], sound
    without hypothesis by [mvp_up_memo_sound]); [tbl] is the external trace
    table.  Both [pairs] and [tbl] are untrusted: a pair that the checker
    refuses is dropped, a trace is checked where it is used.  With
    [pairs := []] and [tbl := []] this is the gate at [mvp_orc_none]. *)
Definition mvp_env_okb_u (Σ : global_env) (pairs : list (Sort.t × Sort.t))
  (tbl : list (term × term × NestedMvpInfer.mvp_ctrace)) : bool :=
  mvp_env_okb_x (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) Σ.(declarations).

(** Everything accepted by [mvp_env_okb] is accepted by [mvp_env_okb_u]. *)
Lemma mvp_env_okb_u_of Σ pairs tbl : mvp_env_okb Σ.(declarations) -> mvp_env_okb_u Σ pairs tbl.
Proof. exact (mvp_env_okb_x_of _). Qed.

(** ** The normalizing gate (item 3, option N-B)

    A block refused by every alternative of [mvp_env_okb_x] is accepted when
    the pass [mvp_norm_block] of [NestedMvpNormPass.v], replaying the
    certificates of the untrusted table [ncs] (keyed by field type) with the
    lookup of the declarations below the block and of its arities, produces
    a block [md'] that the capture gate accepts.  The model of [md'] is the
    one of the capture gate, obtained from its typing at the trivial
    positivity criterion ([mvp_norm_oi], [nested_tau_cons_checked_gen]); the
    model of the declared block [md] is the same [genv], by the semantic
    transport [nb_env_model_cons_tele]: the two blocks have the same
    parameters, sorts, indices and constructor names, and their fields have
    equal interpretations ([mvp_norm_fields], [tconv_tele_ceqv]).

    The checks of the arm, all decidable: the pass succeeds (every field is
    an assumption, every certificate replays, a changed field is not a
    recursive argument of the declared block, no projections, parameters
    are assumptions, the variance check holds on [md']); the block has a
    body; [md] is closed for universe levels; [md'] is closed for the
    declared names; the capture gate holds on [md'].  [mvp_env_okb_x] and
    [genv_checked] are untouched: a block accepted there keeps its
    interpretation ([genv_checked_n_x]). *)

Section AtNone3.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The step of [genv_checked] at a block, named. *)
Definition genv_block_step (g : genv) (rest : global_declarations) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  if plain_blockb kn mdecl then block_step g kn mdecl
  else let tg := mvp_target_name rest kn in
       let mt := mvp_compile rest kn tg mdecl in
       if mvp_copy_okb rest kn tg mdecl && mvp_deps_okb rest kn tg mdecl &&
          mvp_indexed_okb rest kn tg mdecl && mvp_order_okb false rest kn tg mdecl
       then nested_step g kn tg mt #|mdecl.(ind_bodies)|
       else nested_tau_step g kn tg mt (mvp_caps_fn rest kn tg mdecl) #|mdecl.(ind_bodies)|.

Lemma genv_checked_block rest kn md :
  genv_checked ((kn, InductiveDecl md) :: rest) = genv_block_step (genv_checked rest) rest kn md.
Proof. reflexivity. Qed.

End AtNone3.

Lemma nested_tau_step_agree (g : genv) kn tg mt caps nb :
  genv_agree (fun c => negb (kn == c)) (nested_tau_step g kn tg mt caps nb) g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  rw /nested_tau_step /nested_step. (split; [|split; [|split]]); cbn; try (intros; reflexivity);
    intros; now rw (fr _ H).
Qed.

Section Normalizing.
Context {orc : NestedMvpInfer.mvp_orc} (ncs : list (term × mvp_nc)).
Local Notation o0 := NestedMvpInfer.mvp_orc_none.

(** The interpretation of a block accepted by the normalizing arm: the
    capture model of the normalized block. *)
Definition genv_norm_step (g : genv) (rest : global_declarations) (kn : kername) (md' : mutual_inductive_body) : genv :=
  nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md')
    (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|.

(** The four alternatives of [mvp_env_okb_x_r18] at a block. *)
Definition mvp_block_okb_x (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  plain_blockb kn md || mvp_nested_okb (orc := o0) rest kn md ||
  mvp_nested_cap_okb (orc := o0) rest kn md || mvp_nested_cap_okb (orc := orc) rest kn md.

(* run 31: the run 30 text of [mvp_block_okb_x] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_block_okb_x_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  plain_blockb kn md || mvp_nested_okb (orc := o0) rest kn md ||
  mvp_nested_cap_okb_r30 (orc := o0) rest kn md || mvp_nested_cap_okb_r30 (orc := orc) rest kn md.

Lemma mvp_block_okb_x_r30_eq rest kn md : mvp_block_okb_x rest kn md = mvp_block_okb_x_r30 rest kn md.
Proof. rewrite /mvp_block_okb_x /mvp_block_okb_x_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

(** The normalizing arm at a block. *)
Definition mvp_nested_norm_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
  | Some md' =>
    negb (is_nil md.(ind_bodies)) && closedu_mindb md &&
    mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
    mvp_nested_cap_okb (orc := orc) rest kn md'
  | None => false
  end.

(* run 31: the run 30 text of [mvp_nested_norm_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_norm_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
  | Some md' =>
    negb (is_nil md.(ind_bodies)) && closedu_mindb md &&
    mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
    mvp_nested_cap_okb_r30 (orc := orc) rest kn md'
  | None => false
  end.

Lemma mvp_nested_norm_okb_r30_eq rest kn md : mvp_nested_norm_okb rest kn md = mvp_nested_norm_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_norm_okb /mvp_nested_norm_okb_r30 ?mvp_nested_cap_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_cap_okb_r30_eq; reflexivity. Qed.

(** The run 12 form of the normalizing gate, kept under its own name. *)
Fixpoint mvp_env_okb_n_r12 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r12 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_x rest kn md || mvp_nested_norm_okb rest kn md) && mvp_env_okb_n_r12 rest
  end.

(** The lift-dropping arm (run 13, (U)): the normalized block, with every
    field [tUp s s' X] whose [X] is a container occurrence mentioning the
    block replaced by [X] at the sort [s] (NestedMvpStripPass), then the
    capture gate on the result. *)
Definition mvp_nested_strip_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
  | Some md1 =>
    match mvp_strip_block kn md1 with
    | Some md2 =>
      negb (is_nil md.(ind_bodies)) && closedu_mindb md &&
      mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md2) :: rest) Retroknowledge.empty)) md2 &&
      mvp_nested_cap_okb (orc := orc) rest kn md2
    | None => false
    end
  | None => false
  end.

(* run 31: the run 30 text of [mvp_nested_strip_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_strip_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
  | Some md1 =>
    match mvp_strip_block kn md1 with
    | Some md2 =>
      negb (is_nil md.(ind_bodies)) && closedu_mindb md &&
      mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md2) :: rest) Retroknowledge.empty)) md2 &&
      mvp_nested_cap_okb_r30 (orc := orc) rest kn md2
    | None => false
    end
  | None => false
  end.

Lemma mvp_nested_strip_okb_r30_eq rest kn md : mvp_nested_strip_okb rest kn md = mvp_nested_strip_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_strip_okb /mvp_nested_strip_okb_r30 ?mvp_nested_cap_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_cap_okb_r30_eq; reflexivity. Qed.

Fixpoint mvp_env_okb_n_r15 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r15 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_x rest kn md || mvp_nested_norm_okb rest kn md || mvp_nested_strip_okb rest kn md) &&
    mvp_env_okb_n_r15 rest
  end.

Lemma mvp_env_okb_n_r15_of_r12 decls : mvp_env_okb_n_r12 decls -> mvp_env_okb_n_r15 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw h1 (IH h2). reflexivity.
Qed.

(** Everything accepted by [mvp_env_okb_x], at the same inputs, is accepted
    by the normalizing gate, whatever the certificates. *)
Lemma mvp_env_okb_n_r15_of_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n_r15 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_block_okb_x. move=> /andP [-> h]. now rw (IH h).
Qed.

Lemma mvp_env_okb_n_r12_of_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n_r12 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_block_okb_x. move=> /andP [-> h]. now rw (IH h).
Qed.

Lemma mvp_env_okb_n_r15_of decls : mvp_env_okb decls -> mvp_env_okb_n_r15 decls.
Proof. intros h. exact (mvp_env_okb_n_r15_of_x _ (mvp_env_okb_x_r18_of _ h)). Qed.

(** The interpretation: the one of [genv_checked] at a block the
    alternatives of [mvp_env_okb_x] accept, the capture model of the
    normalized block otherwise. *)
(** The run 12 interpretation, kept under its own name. *)
Fixpoint genv_checked_n_r12 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r12 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r12 rest in
    if mvp_block_okb_x rest kn md then genv_block_step g rest kn md
    else match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
         | Some md' => genv_norm_step g rest kn md'
         | None => genv_block_step g rest kn md
         end
  end.

(** The interpretation with the lift-dropping arm: at a block the
    normalizing arm refuses, the capture model of the stripped block. *)
Fixpoint genv_checked_n_r15 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r15 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r15 rest in
    if mvp_block_okb_x rest kn md then genv_block_step g rest kn md
    else match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
         | Some md' =>
           if mvp_nested_norm_okb rest kn md then genv_norm_step g rest kn md'
           else match mvp_strip_block kn md' with
                | Some md2 => genv_norm_step g rest kn md2
                | None => genv_norm_step g rest kn md'
                end
         | None => genv_block_step g rest kn md
         end
  end.

(** Previous targets unchanged: on an environment the run 12 gate accepts,
    the interpretation is the run 12 one. *)
Lemma genv_checked_n_r15_r12_eq decls : mvp_env_okb_n_r12 decls -> genv_checked_n_r15 decls = genv_checked_n_r12 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r12 genv_checked_n_r15 genv_checked_n_r12]. intros h. now rw (IH h).
  - cbn [mvp_env_okb_n_r12 genv_checked_n_r15 genv_checked_n_r12]. move=> /andP [hb h]. rw (IH h).
    destruct (mvp_block_okb_x rest kn md) eqn:hx; [reflexivity|]. cbn in hb.
    destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md'|]; [|reflexivity].
    now rw hb.
Qed.

(** On an environment accepted by [mvp_env_okb_x] the interpretation is
    [genv_checked]: the targets of the blocks accepted before are
    unchanged. *)
Lemma genv_checked_n_r15_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n_r15 decls = genv_checked decls.
Proof.
  intros h. rw (genv_checked_n_r15_r12_eq _ (mvp_env_okb_n_r12_of_x _ h)). move: h.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. intros h. now rw (IH h).
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. move=> /andP [hb h]. rw (IH h) genv_checked_block.
    rw /mvp_block_okb_x. now rw hb.
Qed.

Lemma genv_checked_n_r12_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n_r12 decls = genv_checked decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. intros h. now rw (IH h).
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. move=> /andP [hb h]. rw (IH h) genv_checked_block.
    rw /mvp_block_okb_x. now rw hb.
Qed.

(** The normalizing arm at a block. *)
Theorem nested_norm_cons_checked {cf : checker_flags} univs retro rest kn md md' (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md = Some md' ->
  negb (is_nil md.(ind_bodies)) -> closedu_mindb md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' ->
  mvp_nested_cap_okb (orc := orc) rest kn md' ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) (genv_norm_step g rest kn md').
Proof.
  intros hu hrest hfresh IH hud hon hn hne clu clo hck.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have ne : md.(ind_bodies) <> [] by (intros e; rw e in hne; discriminate).
  destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [[hfin hnp hnpr hpar] [huni hvar hbod hpa hvok]].
  have oi' := mvp_norm_oi (gcc := structural_guard_checker_correct) univs retro rest kn md md' ncs hu hrest hfresh hud hon hn.
  have hud' : on_udecl univs md'.(ind_universes) by rw huni.
  have modeled' : realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) (genv_norm_step g rest kn md').
  { apply (nested_tau_cons_checked_gen (hxf := NestedMvpIContainer.mvp_hx_off) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (orc := orc) (hup := hup)
             univs retro rest kn md' g eq_refl eq_refl wfr mvp_triv_accepts hfresh IH hud'); [|exact clo|exact (mvp_tbl_fok_nil _ _ _ _ eq_refl)|exact hck].
    rw huni. exact oi'. }
  have hck' := hck. move: hck'. rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_transfer_okb.
  move=> /andP [/andP [/andP [/andP [/andP [_ /andP [hmono _]] cls'] _] _] _].
  have mono : ind_universes md = Monomorphic_ctx by (rw -huni; apply/mvp_monomorphicb_spec).
  apply (nb_env_model_cons_tele univs retro rest kn md md' g _ wfr hfresh IH modeled'
           (nested_tau_step_agree _ _ _ _ _ _) hud mono (mvp_norm_nb_block _ _ _ _ _ hn)
           (eq_trans (eq_sym hvar) (mvp_nested_cap_okb_novar _ _ _ hck)) clu cls').
  - intros i b hi.
    eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
    intros c h. exact h.
  - apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) hpa d hd).
    rw /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
  - exact (mvp_norm_args_assumptions _ _ _ _ _ hn).
  - intros w i b b' k c c' hw hi hi' hk hk'.
    apply (tconv_tele_ceqv (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) _ md.(ind_universes) w).
    + exact (snd (realized_sound_in _ _ md.(ind_universes) (mk_global_env univs rest retro) modeled' wfr eq_refl)).
    + exact hw.
    + exact (mvp_norm_fields (gcc := structural_guard_checker_correct) univs retro rest kn md md' ncs
               hu hrest hfresh hud hon hn ne i b b' k c c' hi hi' hk hk').
Qed.

(** ** The zeta arm (run 20)

    A block whose constructors have let-in fields: the zeta'd block (the
    let-ins substituted away, [mvp_zeta_block]) is accepted by the capture
    arm, and the model of the declared block is the capture model of the
    zeta'd block with the branches of the declared block. *)
(** Run 27: without the run 26 hypothesis [mvp_cx = false] (the τ side reads C3). *)
Theorem nested_zeta_cons_checked_c {cf : checker_flags} (ft : NestedMvpCompile.mvp_ftab) (hxf : NestedMvpIContainer.mvp_hxf) univs retro rest kn md md' (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  mvp_s2_keys_okb (hxf := hxf) rest kn (mvp_target_name rest kn) md' = true ->
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_zeta_block kn md = Some md' -> mvp_nocase_block kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' ->
  mvp_tbl_fok (ft := ft) (hxf := hxf) rest (mvp_target_name rest kn) md' kn ->
  mvp_nested_cap_okb (orc := orc) (ft := ft) (hxf := hxf) rest kn md' ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (zeta_genv (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := ft) rest kn (mvp_target_name rest kn) md')
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|) kn md).
Proof.
  intros hs2 hu hrest hfresh IH hud hon hz hnc clo htbl hck.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have oi' := mvp_zeta_on_inductive (gcc := structural_guard_checker_correct) kn
                (mk_global_env univs rest retro, md.(ind_universes)) md md'
                (wf_arities_env hu hrest hfresh hud hon) hon hz.
  have huni := zt_univs _ _ _ hz.
  have hud' : on_udecl univs md'.(ind_universes) by rw huni.
  have modeled' : realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := ft) rest kn (mvp_target_name rest kn) md')
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|).
  { apply (nested_tau_cons_checked_gen_c (pc := mvp_triv_pc) (pst := mvp_triv_pst) (orc := orc) (ft := ft) (hxf := hxf) (hup := hup)
             univs retro rest kn md' g hs2 wfr mvp_triv_accepts hfresh IH hud'); [|exact clo|exact htbl|exact hck].
    rw huni. exact oi'. }
  have hnov : md.(ind_variance) = None.
  { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [e6 _]]]]]]. rw -e6.
    exact (mvp_nested_cap_okb_novar _ _ _ hck). }
  refine (zb_env_model_cons univs retro rest kn md md' g _ hfresh IH modeled'
            (nested_tau_step_agree _ _ _ _ _ _) hud hz hnc hnov _).
  intros i b hi.
  eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
  intros c h. exact h.
Qed.

(** The run 26 statement. *)
Theorem nested_zeta_cons_checked {cf : checker_flags} (ft : NestedMvpCompile.mvp_ftab) (hxf : NestedMvpIContainer.mvp_hxf) univs retro rest kn md md' (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  NestedMvpIContainer.mvp_cx = false -> NestedMvpIContainer.mvp_ssw = false ->
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_zeta_block kn md = Some md' -> mvp_nocase_block kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' ->
  mvp_tbl_fok (ft := ft) (hxf := hxf) rest (mvp_target_name rest kn) md' kn ->
  mvp_nested_cap_okb (orc := orc) (ft := ft) (hxf := hxf) rest kn md' ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (zeta_genv (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := ft) rest kn (mvp_target_name rest kn) md')
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|) kn md).
Proof.
  intros _ hsw. exact (nested_zeta_cons_checked_c (hup := hup) ft hxf univs retro rest kn md md' g (mvp_s2_keys_okb_off _ _ _ _ hsw)).
Qed.

(** ** The lift-dropping arm *)

Lemma nb_arg_trans kn d d1 d2 : nb_arg kn d d1 -> nb_arg kn d1 d2 -> nb_arg kn d d2.
Proof.
  intros [b1 h1] [b2 h2]. split; [now rw b1 b2|].
  destruct h1 as [->|h1]; [exact h2|right; exact h1].
Qed.

Lemma mvp_Forall2_trans {A B C} (R : A -> B -> Prop) (R' : B -> C -> Prop) (R'' : A -> C -> Prop) l l' l'' :
  (forall x y z, R x y -> R' y z -> R'' x z) -> Forall2 R l l' -> Forall2 R' l' l'' -> Forall2 R'' l l''.
Proof.
  intros h h1. induction h1 in l'' |- *; intros h2; inversion h2; subst; constructor; eauto.
Qed.

Lemma nb_block_trans kn md md1 md2 : nb_block kn md md1 -> nb_block kn md1 md2 -> nb_block kn md md2.
Proof.
  intros [p1 n1 u1 b1] [p2 n2 u2 b2]. split; [now rw p2 p1|now rw n2 n1|now rw u2 u1|].
  refine (mvp_Forall2_trans _ _ _ _ _ _ _ b1 b2).
  intros x y z [s1 i1 k1 r1 pr1 c1] [s2 i2 k2 r2 pr2 c2].
  split; [now rw s2 s1|now rw i2 i1|now rw k2 k1|now rw r2 r1|exact pr1|].
  refine (mvp_Forall2_trans _ _ _ _ _ _ _ c1 c2).
  intros c c' c'' [ci ca] [ci' ca']. split; [now rw ci' ci|].
  exact (mvp_Forall2_trans _ _ _ _ _ _ (nb_arg_trans kn) ca ca').
Qed.

Lemma mvp_strip_nb_arg kn d : nb_arg kn d (mvp_strip_decl kn d).
Proof.
  split; [rw mvp_strip_decl_body; reflexivity|].
  destruct (mvp_strip_decl_ind kn d) as [e|[s [s' [ind [u [args [et hk]]]]]]]; [now left|right].
  rw /nb_nonrec et. cbn. intros Δd ind' u' args' s0 e. injection e as _ <- _ _ _. exact hk.
Qed.

Lemma mvp_strip_nb_block kn md md' : mvp_strip_block kn md = Some md' -> nb_block kn md md'.
Proof.
  intros hs. destruct (mvp_strip_block_inv _ _ _ hs) as [[_ e2 _ e4] [e5 _ e7 _ _]].
  split; [exact e4|exact e2|exact e5|].
  eapply Forall2_impl; [exact (mvp_omapi_Forall2 _ _ _ _ e7)|].
  intros b b' [i hb]. move: hb. rw /mvp_strip_body.
  destruct (ind_projs b) eqn:hp; [|discriminate]. destruct (forallb _ _); [|discriminate]. intros [= <-].
  split; cbn; try reflexivity; [exact hp|].
  induction (ind_ctors b) as [|c cs IH]; constructor; [|exact IH].
  split; cbn; [reflexivity|].
  induction (cstr_args c) as [|d ds IHd]; constructor; [exact (mvp_strip_nb_arg kn d)|exact IHd].
Qed.

Lemma mvp_strip_interp g w γ kn d :
  interp g w γ (mvp_strip_decl kn d).(decl_type) = interp g w γ d.(decl_type).
Proof.
  destruct (mvp_strip_decl_cases kn d) as [->|[s [s' [X [e1 -> _ _]]]]]; [reflexivity|].
  rw e1. reflexivity.
Qed.

Lemma tele_ceqv_strip g w kn Γ T T1 : tele_ceqv g w Γ T T1 -> tele_ceqv g w Γ T (map (mvp_strip_decl kn) T1).
Proof.
  induction T as [|d T IH] in Γ, T1 |- *; destruct T1 as [|d1 T1]; cbn; try (intros; exact ttS).
  intros [h1 h2]. split; [|exact (IH _ _ h2)].
  intros γ hγ. rw (mvp_strip_interp g w γ kn d1). exact (h1 γ hγ).
Qed.

Theorem nested_strip_cons_checked {cf : checker_flags} univs retro rest kn md md1 md2 (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md = Some md1 ->
  mvp_strip_block kn md1 = Some md2 ->
  negb (is_nil md.(ind_bodies)) -> closedu_mindb md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md2) :: rest) Retroknowledge.empty)) md2 ->
  mvp_nested_cap_okb (orc := orc) rest kn md2 ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) (genv_norm_step g rest kn md2).
Proof.
  intros hu hrest hfresh IH hud hon hn hs hne clu clo hck.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have ne : md.(ind_bodies) <> [] by (intros e; rw e in hne; discriminate).
  destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [[hfin hnp hnpr hpar] [huni hvar hbod hpa hvok]].
  destruct (mvp_strip_block_inv _ _ _ hs) as [[hfin2 hnp2 hnpr2 hpar2] [huni2 hvar2 hbod2 hpa2 hvok2]].
  have oi' := mvp_ns_oi (gcc := structural_guard_checker_correct) univs retro rest kn md md1 md2 ncs hu hrest hfresh hud hon hn hs.
  have hud' : on_udecl univs md2.(ind_universes) by rw huni2 huni.
  have modeled' : realized_env_model (mk_global_env univs ((kn, InductiveDecl md2) :: rest) retro) (genv_norm_step g rest kn md2).
  { apply (nested_tau_cons_checked_gen (hxf := NestedMvpIContainer.mvp_hx_off) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (orc := orc) (hup := hup)
             univs retro rest kn md2 g eq_refl eq_refl wfr mvp_triv_accepts hfresh IH hud'); [|exact clo|exact (mvp_tbl_fok_nil _ _ _ _ eq_refl)|exact hck].
    rw huni2 huni. exact oi'. }
  have hck' := hck. move: hck'. rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_transfer_okb.
  move=> /andP [/andP [/andP [/andP [/andP [_ /andP [hmono _]] cls'] _] _] _].
  have mono : ind_universes md = Monomorphic_ctx by (rw -huni -huni2; apply/mvp_monomorphicb_spec).
  have nbb : nb_block kn md md2 := nb_block_trans _ _ _ _ (mvp_norm_nb_block _ _ _ _ _ hn) (mvp_strip_nb_block _ _ _ hs).
  apply (nb_env_model_cons_tele univs retro rest kn md md2 g _ wfr hfresh IH modeled'
           (nested_tau_step_agree _ _ _ _ _ _) hud mono nbb
           (eq_trans (eq_sym hvar) (eq_trans (eq_sym hvar2) (mvp_nested_cap_okb_novar _ _ _ hck))) clu cls').
  - intros i b hi.
    eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
    intros c h. exact h.
  - apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) hpa d hd).
    rw /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
  - exact (mvp_norm_args_assumptions _ _ _ _ _ hn).
  - intros w i b b2 k c c2 hw hi hi2 hk hk2.
    destruct (mvp_omapi_nth_rev _ _ _ _ hbod2 _ _ hi2) as [b1 [hi1 hbb]]. cbn in hbb.
    move: hbb. rw /mvp_strip_body. destruct (ind_projs b1); [|discriminate].
    destruct (forallb (fun c => forallb SupportedNestedSpec.is_assumption (cstr_args c)) (ind_ctors b1)); [|discriminate]. intros e; injection e as e; subst b2. cbn in hk2.
    rw nth_error_map in hk2. destruct (nth_error (ind_ctors b1) k) as [c1|] eqn:hk1; [|discriminate].
    cbn in hk2. injection hk2 as <-. rw /ctel. cbn. rw -map_rev.
    apply tele_ceqv_strip.
    apply (tconv_tele_ceqv (mk_global_env univs ((kn, InductiveDecl md2) :: rest) retro) _ md.(ind_universes) w).
    + exact (snd (realized_sound_in _ _ md.(ind_universes) (mk_global_env univs rest retro) modeled' wfr eq_refl)).
    + exact hw.
    + exact (mvp_ns_fields (gcc := structural_guard_checker_correct) univs retro rest kn md md1 md2 ncs
               hu hrest hfresh hud hon hn hs ne i b b1 k c c1 hi hi1 hk hk1).
Qed.

(** B4 for the normalizing gate. *)
Theorem nested_env_model_n_r15 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r15 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r15 decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn [mvp_env_okb_n_r15 genv_checked_n_r15 snoc] in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (mvp_block_okb_x rest kn md) eqn:hx.
    + clear hblk. move: hx. rw /mvp_block_okb_x /genv_block_step. intros hblk.
      destruct (plain_blockb kn md) eqn:hp.
      * destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
        exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
      * cbn in hblk.
        destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                  mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                  mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
        -- apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
                   univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon).
           destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn; [reflexivity|].
           rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor].
           destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
           { exact (mvp_nested_okb_of_cap (orc := o0) rest kn md hc0 hco hde hix hor). }
           exact (mvp_nested_okb_of_cap_x _ rest kn md hblk hco hde hix hor).
        -- destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn.
           { exfalso. have h' := mvp_nested_okb_copy (orc := o0) rest kn md hn.
             have h'' := mvp_nested_okb_deps (orc := o0) rest kn md hn.
             have h3 := mvp_nested_okb_indexed (orc := o0) rest kn md hn.
             have h4 := mvp_nested_okb_order (orc := o0) rest kn md hn.
             rw h' h'' h3 h4 in hco. discriminate. }
           destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
           { exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _)
                      univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc0). }
           exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (hup := hup)
                    univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
    + cbn in hblk. destruct (mvp_nested_norm_okb rest kn md) eqn:hno.
      * move: hno. rw /mvp_nested_norm_okb.
        destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md'|] eqn:hn; [|discriminate].
        move=> /andP [/andP [/andP [hne clu] clo] hck].
        exact (nested_norm_cons_checked univs Retroknowledge.empty rest kn md md' _ hu hrest hfresh IH hud hon hn hne clu clo hck).
      * move: hblk hno. rw /mvp_nested_strip_okb /mvp_nested_norm_okb.
        destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md1|] eqn:hn; [|discriminate].
        destruct (mvp_strip_block kn md1) as [md2|] eqn:hs; [|discriminate].
        move=> /andP [/andP [/andP [hne clu] clo] hck] _.
        exact (nested_strip_cons_checked univs Retroknowledge.empty rest kn md md1 md2 _ hu hrest hfresh IH hud hon hn hs hne clu clo hck).
Qed.


(** ** Run 16: the copy-field table arm.  The table [ncs] doubles as the
    explicit (key-specialised copy field, certificate) table of the
    compiler ([NestedMvpCompile.mvp_ftab]); the arm is the capture gate of
    the block compiled with it, plus the replay conjunct [mvp_tbl_okb].
    The run 15 gate and interpretation are kept as [mvp_env_okb_n_r15] and
    [genv_checked_n_r15]. *)
(* Run 23 (ruling 1b): the table's [nc_iirr] flag is the oracle's FAS flag
   [mvp_fasb], false in every oracle record before run 23 (so every arm
   keeps its replay), true only at [mvp_orc_fas], i.e. in the [_n] arm
   [mvp_nested_f_okb]. *)
Definition mvp_ft_of : NestedMvpCompile.mvp_ftab :=
  {| NestedMvpCompile.mvp_ftl := ncs ; NestedMvpCompile.mvp_ftx := @NestedMvpInfer.mvp_fasb orc |}.

(** Run 17 (M3a): the replay conjunct is the per-field [mvp_tbl_fok]
    (replay under the closed earlier-field domains); the run 16 arm is kept
    as [mvp_nested_tbl_okb_r16] and implies it. *)
Definition mvp_nested_tbl_okb_r16 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_okb (ft := mvp_ft_of) rest (mvp_target_name rest kn) md &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) rest kn md.

Definition mvp_nested_tbl_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) rest kn md.

(* run 31: the run 30 text of [mvp_nested_tbl_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_tbl_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_of) rest kn md.

Lemma mvp_nested_tbl_okb_r30_eq rest kn md : mvp_nested_tbl_okb rest kn md = mvp_nested_tbl_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_tbl_okb /mvp_nested_tbl_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Lemma mvp_nested_tbl_okb_of_r16 rest kn md : mvp_nested_tbl_okb_r16 rest kn md -> mvp_nested_tbl_okb rest kn md.
Proof.
  rewrite /mvp_nested_tbl_okb_r16 /mvp_nested_tbl_okb. move=> /andP [h1 h2].
  by rewrite (mvp_tbl_fok_of_okb _ _ _ _ h1) h2.
Qed.

Definition genv_tbl_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := mvp_ft_of) rest kn (mvp_target_name rest kn) md)
    (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|.

(** The run 15 alternatives at a block, and their interpretation. *)
Definition mvp_block_okb_n_r15 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_block_okb_x rest kn md || mvp_nested_norm_okb rest kn md || mvp_nested_strip_okb rest kn md.

(* run 31: the run 30 text of [mvp_block_okb_n_r15] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_block_okb_n_r15_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_block_okb_x_r30 rest kn md || mvp_nested_norm_okb_r30 rest kn md || mvp_nested_strip_okb_r30 rest kn md.

Lemma mvp_block_okb_n_r15_r30_eq rest kn md : mvp_block_okb_n_r15 rest kn md = mvp_block_okb_n_r15_r30 rest kn md.
Proof. rewrite /mvp_block_okb_n_r15 /mvp_block_okb_n_r15_r30 ?mvp_block_okb_x_r30_eq ?mvp_nested_norm_okb_r30_eq ?mvp_nested_strip_okb_r30_eq. reflexivity. Qed.

Definition genv_block_n_r15 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_block_okb_x rest kn md then genv_block_step g rest kn md
  else match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
       | Some md' =>
         if mvp_nested_norm_okb rest kn md then genv_norm_step g rest kn md'
         else match mvp_strip_block kn md' with
              | Some md2 => genv_norm_step g rest kn md2
              | None => genv_norm_step g rest kn md'
              end
       | None => genv_block_step g rest kn md
       end.

(* run 31: the run 30 text of [genv_block_n_r15] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_block_n_r15_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_block_okb_x_r30 rest kn md then genv_block_step g rest kn md
  else match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
       | Some md' =>
         if mvp_nested_norm_okb_r30 rest kn md then genv_norm_step g rest kn md'
         else match mvp_strip_block kn md' with
              | Some md2 => genv_norm_step g rest kn md2
              | None => genv_norm_step g rest kn md'
              end
       | None => genv_block_step g rest kn md
       end.

Lemma genv_block_n_r15_r30_eq g rest kn md : genv_block_n_r15 g rest kn md = genv_block_n_r15_r30 g rest kn md.
Proof. rewrite /genv_block_n_r15 /genv_block_n_r15_r30 ?mvp_block_okb_x_r30_eq ?mvp_nested_norm_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_block_okb_x_r30_eq ?mvp_nested_norm_okb_r30_eq; reflexivity. Qed.

(** Run 19: the run 18 gate and interpretation, kept by name (every
    alternative at the default [mvp_hx_off]). *)
Fixpoint mvp_env_okb_n_r18 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r18 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md) && mvp_env_okb_n_r18 rest
  end.

(** The run 16 gate (the interpretation did not change: the table arm reads
    [genv_tbl_step] in both runs). *)
Fixpoint mvp_env_okb_n_r16 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r16 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb_r16 rest kn md) && mvp_env_okb_n_r16 rest
  end.

Lemma mvp_env_okb_n_r18_of_r16 decls : mvp_env_okb_n_r16 decls -> mvp_env_okb_n_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [/orP [h1|h1] h2]; rewrite (IH h2) andb_true_r; [by rewrite h1|].
  by rewrite (mvp_nested_tbl_okb_of_r16 _ _ _ h1) orb_true_r.
Qed.

Fixpoint genv_checked_n_r18 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r18 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r18 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md else genv_tbl_step g rest kn md
  end.

(** Run 19: the two arms that reach the run 18 checks ([mvp_hx_on]): the
    capture gate at [orc] (the fifth alternative of [mvp_env_okb_x]) and the
    table arm. *)
Definition mvp_nested_cap_x_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_cap_x_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_cap_x_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb_r30 (orc := orc) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md.

Lemma mvp_nested_cap_x_okb_r30_eq rest kn md : mvp_nested_cap_x_okb rest kn md = mvp_nested_cap_x_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_cap_x_okb /mvp_nested_cap_x_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_tbl_x_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_tbl_x_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_tbl_x_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md.

Lemma mvp_nested_tbl_x_okb_r30_eq rest kn md : mvp_nested_tbl_x_okb rest kn md = mvp_nested_tbl_x_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_tbl_x_okb /mvp_nested_tbl_x_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

(** Run 20: the run 19 gate and interpretation, kept by name. *)
Fixpoint mvp_env_okb_n_r19 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r19 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
     mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md) && mvp_env_okb_n_r19 rest
  end.

(** The interpretation: the run 18 one at a block the run 18 arms accept
    (tested first, so these blocks keep their model), [genv_block_step] (the
    one of [genv_checked]) at a block of the new capture arm, the table
    model otherwise. *)
Fixpoint genv_checked_n_r19 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r19 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r19 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
    else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
    else genv_tbl_step g rest kn md
  end.

(** Run 20: the zeta arm.  A block with let-in constructor fields, no
    [tCase] on itself (restriction z6), whose zeta'd block (restrictions
    z2-z5 of [mvp_zeta_block]: assumption parameters, no projections, no
    SProp body, variance) is closed and accepted by the capture gate at
    [orc] with the run 18 arms on. *)
Definition mvp_nested_zeta_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_has_letb md && mvp_nocase_block kn md &&
  match mvp_zeta_block kn md with
  | Some md' =>
    mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
    (mvp_nested_cap_x_okb rest kn md' || mvp_nested_tbl_okb rest kn md' || mvp_nested_tbl_x_okb rest kn md')
  | None => false
  end.

(* run 31: the run 30 text of [mvp_nested_zeta_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_zeta_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_has_letb md && mvp_nocase_block kn md &&
  match mvp_zeta_block kn md with
  | Some md' =>
    mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
    (mvp_nested_cap_x_okb_r30 rest kn md' || mvp_nested_tbl_okb_r30 rest kn md' || mvp_nested_tbl_x_okb_r30 rest kn md')
  | None => false
  end.

Lemma mvp_nested_zeta_okb_r30_eq rest kn md : mvp_nested_zeta_okb rest kn md = mvp_nested_zeta_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_zeta_okb /mvp_nested_zeta_okb_r30 ?mvp_nested_tbl_okb_r30_eq ?mvp_nested_cap_x_okb_r30_eq ?mvp_nested_tbl_x_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_tbl_okb_r30_eq ?mvp_nested_cap_x_okb_r30_eq ?mvp_nested_tbl_x_okb_r30_eq; reflexivity. Qed.

(** Its interpretation: the capture model of the zeta'd block (without or
    with the certificate table), with the branches of the declared block. *)
Definition genv_zeta_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  match mvp_zeta_block kn md with
  | Some md' =>
    if mvp_nested_cap_x_okb rest kn md' then zeta_genv (genv_norm_step g rest kn md') kn md
    else zeta_genv (genv_tbl_step g rest kn md') kn md
  | None => g
  end.

(* run 31: the run 30 text of [genv_zeta_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_zeta_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  match mvp_zeta_block kn md with
  | Some md' =>
    if mvp_nested_cap_x_okb_r30 rest kn md' then zeta_genv (genv_norm_step g rest kn md') kn md
    else zeta_genv (genv_tbl_step g rest kn md') kn md
  | None => g
  end.

Lemma genv_zeta_step_r30_eq g rest kn md : genv_zeta_step g rest kn md = genv_zeta_step_r30 g rest kn md.
Proof. rewrite /genv_zeta_step /genv_zeta_step_r30 ?mvp_nested_cap_x_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_cap_x_okb_r30_eq; reflexivity. Qed.

(** Run 21 (ruling 3): the open key argument arm.  The flag record
    [mvp_hkx_on] turns the run 18 checks on and, in addition, lets the
    container key arguments of an occurrence be open terms without block
    occurrence ([mvp_key_args_ok]), checked by the cap arm
    [mvp_open_arg_mb].  The capture gate and the table arm at that record,
    on the declared block or on its zeta'd block. *)
Definition mvp_nested_cap_k_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_cap_k_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_cap_k_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn md.

Lemma mvp_nested_cap_k_okb_r30_eq rest kn md : mvp_nested_cap_k_okb rest kn md = mvp_nested_cap_k_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_cap_k_okb /mvp_nested_cap_k_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_tbl_k_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_tbl_k_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_tbl_k_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn md.

Lemma mvp_nested_tbl_k_okb_r30_eq rest kn md : mvp_nested_tbl_k_okb rest kn md = mvp_nested_tbl_k_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_tbl_k_okb /mvp_nested_tbl_k_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_k1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_k_okb rest kn md || mvp_nested_tbl_k_okb rest kn md.

(* run 31: the run 30 text of [mvp_nested_k1_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_k1_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_k_okb_r30 rest kn md || mvp_nested_tbl_k_okb_r30 rest kn md.

Lemma mvp_nested_k1_okb_r30_eq rest kn md : mvp_nested_k1_okb rest kn md = mvp_nested_k1_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_k1_okb /mvp_nested_k1_okb_r30 ?mvp_nested_cap_k_okb_r30_eq ?mvp_nested_tbl_k_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_k_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_k1_okb rest kn md ||
  (mvp_has_letb md && mvp_nocase_block kn md &&
   match mvp_zeta_block kn md with
   | Some md' =>
     mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
     mvp_nested_k1_okb rest kn md'
   | None => false
   end).

(* run 31: the run 30 text of [mvp_nested_k_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_k_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_k1_okb_r30 rest kn md ||
  (mvp_has_letb md && mvp_nocase_block kn md &&
   match mvp_zeta_block kn md with
   | Some md' =>
     mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
     mvp_nested_k1_okb_r30 rest kn md'
   | None => false
   end).

Lemma mvp_nested_k_okb_r30_eq rest kn md : mvp_nested_k_okb rest kn md = mvp_nested_k_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_k_okb /mvp_nested_k_okb_r30 ?mvp_nested_k1_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_k1_okb_r30_eq; reflexivity. Qed.

(** Its interpretation: the capture model of the compiled target at
    [mvp_hkx_on] (without or with the certificate table). *)
Definition genv_k1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_k_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md) #|md.(ind_bodies)|.

(* run 31: the run 30 text of [genv_k1_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_k1_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_k_okb_r30 rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md) #|md.(ind_bodies)|.

Lemma genv_k1_step_r30_eq g rest kn md : genv_k1_step g rest kn md = genv_k1_step_r30 g rest kn md.
Proof. rewrite /genv_k1_step /genv_k1_step_r30 ?mvp_nested_cap_k_okb_r30_eq. reflexivity. Qed.

Definition genv_k_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_k1_okb rest kn md then genv_k1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_k1_step g rest kn md') kn md
       | None => g
       end.

(* run 31: the run 30 text of [genv_k_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_k_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_k1_okb_r30 rest kn md then genv_k1_step_r30 g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_k1_step_r30 g rest kn md') kn md
       | None => g
       end.

Lemma genv_k_step_r30_eq g rest kn md : genv_k_step g rest kn md = genv_k_step_r30 g rest kn md.
Proof. rewrite /genv_k_step /genv_k_step_r30 ?mvp_nested_k1_okb_r30_eq ?genv_k1_step_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_k1_okb_r30_eq ?genv_k1_step_r30_eq; reflexivity. Qed.

(** Run 27 (C3): the run 21 arm at [mvp_hkcx_on]: the run 21 checks plus
    the C3 readings of [mvp_cx] (an inner occurrence under a lambda may
    capture the lambda variable, [mvp_lccap_typeb]; a β-reduct index may
    point at an earlier copy field of closed block-free type,
    [mvp_beta_lccopyb]).  Text otherwise that of run 21:
    the open key argument arm.  The flag record
    [mvp_hkcx_on] turns the run 18 checks on and, in addition, lets the
    container key arguments of an occurrence be open terms without block
    occurrence ([mvp_key_args_ok]), checked by the cap arm
    [mvp_open_arg_mb].  The capture gate and the table arm at that record,
    on the declared block or on its zeta'd block. *)
Definition mvp_nested_cap_c_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_cap_c_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_cap_c_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn md.

Lemma mvp_nested_cap_c_okb_r30_eq rest kn md : mvp_nested_cap_c_okb rest kn md = mvp_nested_cap_c_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_cap_c_okb /mvp_nested_cap_c_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_tbl_c_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_tbl_c_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_tbl_c_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn md.

Lemma mvp_nested_tbl_c_okb_r30_eq rest kn md : mvp_nested_tbl_c_okb rest kn md = mvp_nested_tbl_c_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_tbl_c_okb /mvp_nested_tbl_c_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_c1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_c_okb rest kn md || mvp_nested_tbl_c_okb rest kn md.

(* run 31: the run 30 text of [mvp_nested_c1_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_c1_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_c_okb_r30 rest kn md || mvp_nested_tbl_c_okb_r30 rest kn md.

Lemma mvp_nested_c1_okb_r30_eq rest kn md : mvp_nested_c1_okb rest kn md = mvp_nested_c1_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_c1_okb /mvp_nested_c1_okb_r30 ?mvp_nested_cap_c_okb_r30_eq ?mvp_nested_tbl_c_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_c_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_c1_okb rest kn md ||
  (mvp_has_letb md && mvp_nocase_block kn md &&
   match mvp_zeta_block kn md with
   | Some md' =>
     mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
     mvp_nested_c1_okb rest kn md'
   | None => false
   end).

(* run 31: the run 30 text of [mvp_nested_c_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_c_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_c1_okb_r30 rest kn md ||
  (mvp_has_letb md && mvp_nocase_block kn md &&
   match mvp_zeta_block kn md with
   | Some md' =>
     mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
     mvp_nested_c1_okb_r30 rest kn md'
   | None => false
   end).

Lemma mvp_nested_c_okb_r30_eq rest kn md : mvp_nested_c_okb rest kn md = mvp_nested_c_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_c_okb /mvp_nested_c_okb_r30 ?mvp_nested_c1_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_c1_okb_r30_eq; reflexivity. Qed.

(** Its interpretation: the capture model of the compiled target at
    [mvp_hkcx_on] (without or with the certificate table). *)
Definition genv_c1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_c_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md) #|md.(ind_bodies)|.

(* run 31: the run 30 text of [genv_c1_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_c1_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_c_okb_r30 rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcx_on) rest kn tg md) #|md.(ind_bodies)|.

Lemma genv_c1_step_r30_eq g rest kn md : genv_c1_step g rest kn md = genv_c1_step_r30 g rest kn md.
Proof. rewrite /genv_c1_step /genv_c1_step_r30 ?mvp_nested_cap_c_okb_r30_eq. reflexivity. Qed.

Definition genv_c_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_c1_okb rest kn md then genv_c1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_c1_step g rest kn md') kn md
       | None => g
       end.

(* run 31: the run 30 text of [genv_c_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_c_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_c1_okb_r30 rest kn md then genv_c1_step_r30 g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_c1_step_r30 g rest kn md') kn md
       | None => g
       end.

Lemma genv_c_step_r30_eq g rest kn md : genv_c_step g rest kn md = genv_c_step_r30 g rest kn md.
Proof. rewrite /genv_c_step /genv_c_step_r30 ?mvp_nested_c1_okb_r30_eq ?genv_c1_step_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_c1_okb_r30_eq ?genv_c1_step_r30_eq; reflexivity. Qed.

(** Run 29 (S2/S3): the run 27 arm at [mvp_hkcux_on], i.e. with the
    recogniser widening [mvp_ux] on: an inner container occurrence may take,
    besides the run 27 arguments, lifted direct occurrences ([mvp_up_direct])
    and block-free arguments ([no_ind_occ], possibly open), and the key
    arguments of a top-level occurrence may mix both ([mvp_keys_up]).
    Same text as the run 27 arm otherwise; the τ and typing theorems are the
    run 27 [_c] ones, which hold for any flag record. *)
Definition mvp_nested_cap_u_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_cap_u_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_cap_u_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn md.

Lemma mvp_nested_cap_u_okb_r30_eq rest kn md : mvp_nested_cap_u_okb rest kn md = mvp_nested_cap_u_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_cap_u_okb /mvp_nested_cap_u_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_tbl_u_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn md.

(* run 31: the run 30 text of [mvp_nested_tbl_u_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_tbl_u_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn md.

Lemma mvp_nested_tbl_u_okb_r30_eq rest kn md : mvp_nested_tbl_u_okb rest kn md = mvp_nested_tbl_u_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_tbl_u_okb /mvp_nested_tbl_u_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

(* The alternatives are sequenced by explicit [if]s, not [||] / [&&]: the
   verdict tests evaluate by [vm_compute], which is call-by-value, and a
   refused block would otherwise pay for the zeta'd variant even without
   any [tLetIn] (and an accepted one for the table variant). *)
(* With an empty table the table variant is not tried (a decidable
   restriction of this arm): the table's flag [mvp_ftx] is read only by
   [mvp_nred] calls made under a certificate found in the table
   ([mvp_ft_nfl]; read off its uses, not proved), so the table variant
   would redo the work of the table-free one, at the same cost, on every
   refused block. *)
Definition mvp_nested_u1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_u_okb rest kn md then true
  else if is_nil ncs then false else mvp_nested_tbl_u_okb rest kn md.

(* run 31: the run 30 text of [mvp_nested_u1_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_u1_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_u_okb_r30 rest kn md then true
  else if is_nil ncs then false else mvp_nested_tbl_u_okb_r30 rest kn md.

Lemma mvp_nested_u1_okb_r30_eq rest kn md : mvp_nested_u1_okb rest kn md = mvp_nested_u1_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_u1_okb /mvp_nested_u1_okb_r30 ?mvp_nested_cap_u_okb_r30_eq ?mvp_nested_tbl_u_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_u_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_u1_okb rest kn md then true
  else if mvp_has_letb md && mvp_nocase_block kn md then
    match mvp_zeta_block kn md with
    | Some md' =>
      if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md'
      then mvp_nested_u1_okb rest kn md' else false
    | None => false
    end
  else false.

(* run 31: the run 30 text of [mvp_nested_u_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_u_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_u1_okb_r30 rest kn md then true
  else if mvp_has_letb md && mvp_nocase_block kn md then
    match mvp_zeta_block kn md with
    | Some md' =>
      if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md'
      then mvp_nested_u1_okb_r30 rest kn md' else false
    | None => false
    end
  else false.

Lemma mvp_nested_u_okb_r30_eq rest kn md : mvp_nested_u_okb rest kn md = mvp_nested_u_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_u_okb /mvp_nested_u_okb_r30 ?mvp_nested_u1_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_u1_okb_r30_eq; reflexivity. Qed.

Definition genv_u1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_u_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md) #|md.(ind_bodies)|.

(* run 31: the run 30 text of [genv_u1_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_u1_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_u_okb_r30 rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcux_on) rest kn tg md) #|md.(ind_bodies)|.

Lemma genv_u1_step_r30_eq g rest kn md : genv_u1_step g rest kn md = genv_u1_step_r30 g rest kn md.
Proof. rewrite /genv_u1_step /genv_u1_step_r30 ?mvp_nested_cap_u_okb_r30_eq. reflexivity. Qed.

Definition genv_u_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_u1_okb rest kn md then genv_u1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_u1_step g rest kn md') kn md
       | None => g
       end.

(* run 31: the run 30 text of [genv_u_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_u_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_u1_okb_r30 rest kn md then genv_u1_step_r30 g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_u1_step_r30 g rest kn md') kn md
       | None => g
       end.

Lemma genv_u_step_r30_eq g rest kn md : genv_u_step g rest kn md = genv_u_step_r30 g rest kn md.
Proof. rewrite /genv_u_step /genv_u_step_r30 ?mvp_nested_u1_okb_r30_eq ?genv_u1_step_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_u1_okb_r30_eq ?genv_u1_step_r30_eq; reflexivity. Qed.

(** Run 30 (S2): the run 29 arm at [mvp_hkcusx_on], i.e. with the S2 switch
    [mvp_ssw] on: a key argument may be a lifted direct occurrence
    ([mvp_s2_arg_mb]) and the fixed field of a container copy whose
    key-specialised type is a lifted reference to the target is stored
    without its lifts ([mvp_fix_red_b]), under the key check
    [mvp_s2_keys_okb].  Same text as the run 29 arm otherwise, with the
    conjunctions sequenced by explicit [if]s. *)
Definition mvp_nested_cap_s_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md
  then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn (mvp_target_name rest kn) md else false.

(* run 31: the run 30 text of [mvp_nested_cap_s_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_cap_s_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md
  then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn (mvp_target_name rest kn) md else false.

Lemma mvp_nested_cap_s_okb_r30_eq rest kn md : mvp_nested_cap_s_okb rest kn md = mvp_nested_cap_s_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_cap_s_okb /mvp_nested_cap_s_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_tbl_s_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest (mvp_target_name rest kn) md kn
  then (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md
        then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn (mvp_target_name rest kn) md else false)
  else false.

(* run 31: the run 30 text of [mvp_nested_tbl_s_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_tbl_s_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest (mvp_target_name rest kn) md kn
  then (if mvp_nested_cap_okb_r30 (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md
        then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn (mvp_target_name rest kn) md else false)
  else false.

Lemma mvp_nested_tbl_s_okb_r30_eq rest kn md : mvp_nested_tbl_s_okb rest kn md = mvp_nested_tbl_s_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_tbl_s_okb /mvp_nested_tbl_s_okb_r30 ?mvp_nested_cap_okb_r30_eq. reflexivity. Qed.

Lemma mvp_nested_cap_s_okbP rest kn md : mvp_nested_cap_s_okb rest kn md = true ->
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite /mvp_nested_cap_s_okb.
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md); [|discriminate].
  intros h. split; [reflexivity|exact h].
Qed.

Lemma mvp_nested_tbl_s_okbP rest kn md : mvp_nested_tbl_s_okb rest kn md = true ->
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest (mvp_target_name rest kn) md kn = true /\
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite /mvp_nested_tbl_s_okb.
  destruct (mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest (mvp_target_name rest kn) md kn); [|discriminate].
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn md); [|discriminate].
  intros h. split; [reflexivity|split; [reflexivity|exact h]].
Qed.

Definition mvp_nested_s1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_s_okb rest kn md then true
  else if is_nil ncs then false else mvp_nested_tbl_s_okb rest kn md.

(* run 31: the run 30 text of [mvp_nested_s1_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_s1_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_s_okb_r30 rest kn md then true
  else if is_nil ncs then false else mvp_nested_tbl_s_okb_r30 rest kn md.

Lemma mvp_nested_s1_okb_r30_eq rest kn md : mvp_nested_s1_okb rest kn md = mvp_nested_s1_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_s1_okb /mvp_nested_s1_okb_r30 ?mvp_nested_cap_s_okb_r30_eq ?mvp_nested_tbl_s_okb_r30_eq. reflexivity. Qed.

Definition mvp_nested_s_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_s1_okb rest kn md then true
  else if mvp_has_letb md then
    (if mvp_nocase_block kn md then
       match mvp_zeta_block kn md with
       | Some md' =>
         if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md'
         then mvp_nested_s1_okb rest kn md' else false
       | None => false
       end
     else false)
  else false.

(* run 31: the run 30 text of [mvp_nested_s_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_s_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_s1_okb_r30 rest kn md then true
  else if mvp_has_letb md then
    (if mvp_nocase_block kn md then
       match mvp_zeta_block kn md with
       | Some md' =>
         if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md'
         then mvp_nested_s1_okb_r30 rest kn md' else false
       | None => false
       end
     else false)
  else false.

Lemma mvp_nested_s_okb_r30_eq rest kn md : mvp_nested_s_okb rest kn md = mvp_nested_s_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_s_okb /mvp_nested_s_okb_r30 ?mvp_nested_s1_okb_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_s1_okb_r30_eq; reflexivity. Qed.

Definition genv_s1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_s_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md) #|md.(ind_bodies)|.

(* run 31: the run 30 text of [genv_s1_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_s1_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_s_okb_r30 rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusx_on) rest kn tg md) #|md.(ind_bodies)|.

Lemma genv_s1_step_r30_eq g rest kn md : genv_s1_step g rest kn md = genv_s1_step_r30 g rest kn md.
Proof. rewrite /genv_s1_step /genv_s1_step_r30 ?mvp_nested_cap_s_okb_r30_eq. reflexivity. Qed.

Definition genv_s_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_s1_okb rest kn md then genv_s1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_s1_step g rest kn md') kn md
       | None => g
       end.

(* run 31: the run 30 text of [genv_s_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_s_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_s1_okb_r30 rest kn md then genv_s1_step_r30 g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_s1_step_r30 g rest kn md') kn md
       | None => g
       end.

Lemma genv_s_step_r30_eq g rest kn md : genv_s_step g rest kn md = genv_s_step_r30 g rest kn md.
Proof. rewrite /genv_s_step /genv_s_step_r30 ?mvp_nested_s1_okb_r30_eq ?genv_s1_step_r30_eq. repeat match goal with
  | |- context [mvp_norm_block ?a ?b ?c ?d] => destruct (mvp_norm_block a b c d) as [?md|]
  | |- context [mvp_strip_block ?a ?b] => destruct (mvp_strip_block a b) as [?md|]
  | |- context [mvp_zeta_block ?a ?b] => destruct (mvp_zeta_block a b) as [?md|]
  end; rewrite ?mvp_nested_s1_okb_r30_eq ?genv_s1_step_r30_eq; reflexivity. Qed.

(** Run 32 (D4, N4, N1): the run 32 arm.  The literal text of the run 30
    arm above at the flag instance [mvp_hkcusxw_on], whose sixth switch
    [mvp_wx] turns on the three widened checks (capture binders compared up
    to the binder name; the lift-aware level test and inference for capture
    binders and key indices; the level set reading the constructor
    arguments).  The compiler does not read [mvp_wx]. *)
Definition mvp_nested_cap_w_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn md
  then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn (mvp_target_name rest kn) md else false.

Definition mvp_nested_tbl_w_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest (mvp_target_name rest kn) md kn
  then (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn md
        then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn (mvp_target_name rest kn) md else false)
  else false.

Lemma mvp_nested_cap_w_okbP rest kn md : mvp_nested_cap_w_okb rest kn md = true ->
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite /mvp_nested_cap_w_okb.
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn md); [|discriminate].
  intros h. split; [reflexivity|exact h].
Qed.

Lemma mvp_nested_tbl_w_okbP rest kn md : mvp_nested_tbl_w_okb rest kn md = true ->
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest (mvp_target_name rest kn) md kn = true /\
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite /mvp_nested_tbl_w_okb.
  destruct (mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest (mvp_target_name rest kn) md kn); [|discriminate].
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn md); [|discriminate].
  intros h. split; [reflexivity|split; [reflexivity|exact h]].
Qed.

Definition mvp_nested_w1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_w_okb rest kn md then true
  else if is_nil ncs then false else mvp_nested_tbl_w_okb rest kn md.

Definition mvp_nested_w_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_w1_okb rest kn md then true
  else if mvp_has_letb md then
    (if mvp_nocase_block kn md then
       match mvp_zeta_block kn md with
       | Some md' =>
         if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md'
         then mvp_nested_w1_okb rest kn md' else false
       | None => false
       end
     else false)
  else false.

Definition genv_w1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_w_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusxw_on) rest kn tg md) #|md.(ind_bodies)|.

Definition genv_w_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_w1_okb rest kn md then genv_w1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_w1_step g rest kn md') kn md
       | None => g
       end.

(** Run 33 (N4 at the argument side): the run 33 arm.  The literal text of
    the run 32 arm above at the flag instance [mvp_hkcusxwn_on], whose
    seventh switch [mvp_nx] turns on the widened test of a dependent
    container parameter type ([mvp_dtype_wb]).  The compiler does not read
    [mvp_nx]. *)
Definition mvp_nested_cap_a_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn md
  then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn (mvp_target_name rest kn) md else false.

Definition mvp_nested_tbl_a_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest (mvp_target_name rest kn) md kn
  then (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn md
        then mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn (mvp_target_name rest kn) md else false)
  else false.

Lemma mvp_nested_cap_a_okbP rest kn md : mvp_nested_cap_a_okb rest kn md = true ->
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite /mvp_nested_cap_a_okb.
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn md); [|discriminate].
  intros h. split; [reflexivity|exact h].
Qed.

Lemma mvp_nested_tbl_a_okbP rest kn md : mvp_nested_tbl_a_okb rest kn md = true ->
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest (mvp_target_name rest kn) md kn = true /\
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite /mvp_nested_tbl_a_okb.
  destruct (mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest (mvp_target_name rest kn) md kn); [|discriminate].
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn md); [|discriminate].
  intros h. split; [reflexivity|split; [reflexivity|exact h]].
Qed.

Definition mvp_nested_a1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_a_okb rest kn md then true
  else if is_nil ncs then false else mvp_nested_tbl_a_okb rest kn md.

Definition mvp_nested_a_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_a1_okb rest kn md then true
  else if mvp_has_letb md then
    (if mvp_nocase_block kn md then
       match mvp_zeta_block kn md with
       | Some md' =>
         if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md'
         then mvp_nested_a1_okb rest kn md' else false
       | None => false
       end
     else false)
  else false.

Definition genv_a1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_a_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) rest kn tg md) #|md.(ind_bodies)|.

Definition genv_a_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_a1_okb rest kn md then genv_a1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_a1_step g rest kn md') kn md
       | None => g
       end.

(** Run 21: the run 20 gate and interpretation, kept by name. *)
Fixpoint mvp_env_okb_n_r20 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r20 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
     mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md ||
     mvp_nested_zeta_okb rest kn md) && mvp_env_okb_n_r20 rest
  end.

(** The interpretation: the run 18 one at a block the run 18 arms accept
    (tested first, so these blocks keep their model), [genv_block_step] (the
    one of [genv_checked]) at a block of the new capture arm, the table
    model otherwise. *)
Fixpoint genv_checked_n_r20 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r20 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r20 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
    else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
    else if mvp_nested_tbl_x_okb rest kn md then genv_tbl_step g rest kn md
    else genv_zeta_step g rest kn md
  end.

Fixpoint mvp_env_okb_n_r22 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r22 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
     mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md ||
     mvp_nested_zeta_okb rest kn md || mvp_nested_k_okb rest kn md) && mvp_env_okb_n_r22 rest
  end.

(** The interpretation: the run 18 one at a block the run 18 arms accept
    (tested first, so these blocks keep their model), [genv_block_step] (the
    one of [genv_checked]) at a block of the new capture arm, the table
    model otherwise. *)
Fixpoint genv_checked_n_r22 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r22 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r22 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
    else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
    else if mvp_nested_tbl_x_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_zeta_okb rest kn md then genv_zeta_step g rest kn md
    else genv_k_step g rest kn md
  end.

(** Run 21: old implies new, and previous targets keep their model. *)
Lemma mvp_env_okb_n_r22_of_r20 decls : mvp_env_okb_n_r20 decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r. by rewrite h1.
Qed.

Lemma genv_checked_n_r22_r20_eq decls : mvp_env_okb_n_r20 decls -> genv_checked_n_r22 decls = genv_checked_n_r20 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rewrite (IH h).
  - cbn. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r15 rest kn md); [reflexivity|].
    destruct (mvp_nested_tbl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_cap_x_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_tbl_x_okb rest kn md); [reflexivity|]. cbn in h1. now rewrite h1.
Qed.

(** Run 20: old implies new, and previous targets keep their model. *)
Lemma mvp_env_okb_n_r22_of_r19 decls : mvp_env_okb_n_r19 decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw (IH h2) andb_true_r. by rw h1.
Qed.

Lemma genv_checked_n_r22_r19_eq decls : mvp_env_okb_n_r19 decls -> genv_checked_n_r22 decls = genv_checked_n_r19 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rw (IH h).
  - cbn. move=> /andP [h1 h2]. rw (IH h2).
    destruct (mvp_block_okb_n_r15 rest kn md); [reflexivity|].
    destruct (mvp_nested_tbl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_cap_x_okb rest kn md); [reflexivity|]. cbn in h1. now rw h1.
Qed.

Lemma mvp_env_okb_n_r22_of_r18 decls : mvp_env_okb_n_r18 decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw (IH h2) andb_true_r. move/orP: h1 => [->|->]; [reflexivity|by rw orb_true_r].
Qed.

(** Previous targets unchanged: on an environment the run 18 gate accepts,
    the interpretation is the run 18 one. *)
Lemma genv_checked_n_r22_r18_eq decls : mvp_env_okb_n_r18 decls -> genv_checked_n_r22 decls = genv_checked_n_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rw (IH h).
  - cbn. move=> /andP [h1 h2]. rw (IH h2).
    destruct (mvp_block_okb_n_r15 rest kn md); [reflexivity|]. cbn in h1. now rw h1.
Qed.

Lemma mvp_env_okb_n_r22_of_r16 decls : mvp_env_okb_n_r16 decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r18 _ (mvp_env_okb_n_r18_of_r16 _ h)). Qed.

Lemma mvp_env_okb_n_r18_of_r15 decls : mvp_env_okb_n_r15 decls -> mvp_env_okb_n_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw /mvp_block_okb_n_r15 h1 (IH h2). reflexivity.
Qed.

Lemma mvp_env_okb_n_r22_of_r15 decls : mvp_env_okb_n_r15 decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r18 _ (mvp_env_okb_n_r18_of_r15 _ h)). Qed.

Lemma genv_checked_n_r18_r15_eq decls : mvp_env_okb_n_r15 decls -> genv_checked_n_r18 decls = genv_checked_n_r15 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rw (IH h).
  - cbn. move=> /andP [h1 h2]. rw (IH h2) /mvp_block_okb_n_r15 h1. reflexivity.
Qed.

Lemma genv_checked_n_r22_r15_eq decls : mvp_env_okb_n_r15 decls -> genv_checked_n_r22 decls = genv_checked_n_r15 decls.
Proof.
  intros h. rw (genv_checked_n_r22_r18_eq _ (mvp_env_okb_n_r18_of_r15 _ h)). exact (genv_checked_n_r18_r15_eq _ h).
Qed.

Lemma mvp_env_okb_n_r22_of_r12 decls : mvp_env_okb_n_r12 decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r15 _ (mvp_env_okb_n_r15_of_r12 _ h)). Qed.

Lemma mvp_env_okb_n_r22_of_x_r18 decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r15 _ (mvp_env_okb_n_r15_of_x _ h)). Qed.

(** Everything accepted by [mvp_env_okb_x], at the same inputs, is accepted
    by the normalizing gate: the four run 18 alternatives through
    [mvp_block_okb_x], the fifth through [mvp_nested_cap_x_okb]. *)
Lemma mvp_env_okb_n_r22_of_x decls : mvp_env_okb_x (orc := orc) decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_block_okb_n_r15 /mvp_block_okb_x /mvp_nested_cap_x_okb.
  move=> /andP [h1 h2]. rw (IH h2) andb_true_r.
  (* Run 29: explicit navigation to the disjunct instead of [rw h1] (whose
     occurrence search compares the capture gate at two flag records,
     about 20 s). *)
  move/orP: h1 => [h1|h1].
  - do 7 (apply/orP; left). exact h1.
  - do 3 (apply/orP; left). apply/orP; right. exact h1.
Qed.

Lemma mvp_env_okb_n_r22_of decls : mvp_env_okb decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r15 _ (mvp_env_okb_n_r15_of _ h)). Qed.

Lemma genv_checked_n_r22_r12_eq decls : mvp_env_okb_n_r12 decls -> genv_checked_n_r22 decls = genv_checked_n_r12 decls.
Proof.
  intros h. rw (genv_checked_n_r22_r15_eq _ (mvp_env_okb_n_r15_of_r12 _ h)). exact (genv_checked_n_r15_r12_eq _ h).
Qed.

(** Run 19: restated at the run 18 extended gate (deviation: a block that
    only the fifth alternative of [mvp_env_okb_x] accepts and that the run
    18 table arm also accepts keeps its run 18 model [genv_tbl_step]). *)
Lemma genv_checked_n_r22_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n_r22 decls = genv_checked decls.
Proof.
  intros h. rw (genv_checked_n_r22_r15_eq _ (mvp_env_okb_n_r15_of_x _ h)). exact (genv_checked_n_r15_x _ h).
Qed.

(** Run 19: the capture gate at [orc], at any setting of the run 18 arms,
    gives the step of [genv_checked]. *)
Lemma nested_block_step_cap {cf : checker_flags} (hxf : NestedMvpIContainer.mvp_hxf) univs rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  @NestedMvpIContainer.mvp_kx hxf = false -> @NestedMvpIContainer.mvp_cx hxf = false -> @NestedMvpIContainer.mvp_ux hxf = false ->
  @NestedMvpIContainer.mvp_sx hxf = false ->
  @NestedMvpIContainer.mvp_wx hxf = false ->
  @NestedMvpIContainer.mvp_nx hxf = false ->
  @NestedMvpIContainer.mvp_ox hxf = false -> @NestedMvpIContainer.mvp_px hxf = false ->
  @NestedMvpIContainer.mvp_lx hxf = false -> @NestedMvpIContainer.mvp_lc hxf = false -> @NestedMvpIContainer.mvp_li hxf = false ->
  wf (mk_global_env univs rest Retroknowledge.empty) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_cap_okb (orc := orc) (hxf := hxf) rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_block_step g rest kn md).
Proof.
  intros hkx hcx hux hsx hwx hnx hox hpx hlx hlc hli wfr hfresh IH hud hon hblk. destruct hxf as [hx kx cx ux sx wx nx ox px lx lc li tx bx dx ex rx gx yx ax fx]. cbn in hkx, hcx, hux, hsx, hwx, hnx, hox, hpx, hlx, hlc, hli. subst kx cx ux sx wx nx ox px lx lc li. rw /genv_block_step.
  destruct (plain_blockb kn md) eqn:hp.
  - destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
    exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
  - cbn.
    destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
              mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
              mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
    + apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
               univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon).
      move/andP: hco => [/andP [/andP [hco hde] hix] hor].
      exact (mvp_nested_okb_of_cap_xx {| NestedMvpIContainer.mvp_hx := hx; NestedMvpIContainer.mvp_kx := false; NestedMvpIContainer.mvp_cx := false; NestedMvpIContainer.mvp_ux := false; NestedMvpIContainer.mvp_sx := false; NestedMvpIContainer.mvp_wx := false; NestedMvpIContainer.mvp_nx := false; NestedMvpIContainer.mvp_ox := false; NestedMvpIContainer.mvp_px := false; NestedMvpIContainer.mvp_lx := false; NestedMvpIContainer.mvp_lc := false; NestedMvpIContainer.mvp_li := false; NestedMvpIContainer.mvp_tx := tx; NestedMvpIContainer.mvp_bx := bx; NestedMvpIContainer.mvp_dx := dx; NestedMvpIContainer.mvp_ex := ex; NestedMvpIContainer.mvp_rx := rx; NestedMvpIContainer.mvp_gx := gx; NestedMvpIContainer.mvp_yx := yx; NestedMvpIContainer.mvp_ax := ax; NestedMvpIContainer.mvp_fx := fx |} NestedMvpIContainer.mvp_hx_off rest kn md eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hblk hco hde hix hor).
    + rewrite (mvp_compile_kx NestedMvpIContainer.mvp_hx_off {| NestedMvpIContainer.mvp_hx := hx; NestedMvpIContainer.mvp_kx := false; NestedMvpIContainer.mvp_cx := false; NestedMvpIContainer.mvp_ux := false; NestedMvpIContainer.mvp_sx := false; NestedMvpIContainer.mvp_wx := false; NestedMvpIContainer.mvp_nx := false; NestedMvpIContainer.mvp_ox := false; NestedMvpIContainer.mvp_px := false; NestedMvpIContainer.mvp_lx := false; NestedMvpIContainer.mvp_lc := false; NestedMvpIContainer.mvp_li := false; NestedMvpIContainer.mvp_tx := tx; NestedMvpIContainer.mvp_bx := bx; NestedMvpIContainer.mvp_dx := dx; NestedMvpIContainer.mvp_ex := ex; NestedMvpIContainer.mvp_rx := rx; NestedMvpIContainer.mvp_gx := gx; NestedMvpIContainer.mvp_yx := yx; NestedMvpIContainer.mvp_ax := ax; NestedMvpIContainer.mvp_fx := fx |})
        ?(mvp_caps_fn_kx NestedMvpIContainer.mvp_hx_off {| NestedMvpIContainer.mvp_hx := hx; NestedMvpIContainer.mvp_kx := false; NestedMvpIContainer.mvp_cx := false; NestedMvpIContainer.mvp_ux := false; NestedMvpIContainer.mvp_sx := false; NestedMvpIContainer.mvp_wx := false; NestedMvpIContainer.mvp_nx := false; NestedMvpIContainer.mvp_ox := false; NestedMvpIContainer.mvp_px := false; NestedMvpIContainer.mvp_lx := false; NestedMvpIContainer.mvp_lc := false; NestedMvpIContainer.mvp_li := false; NestedMvpIContainer.mvp_tx := tx; NestedMvpIContainer.mvp_bx := bx; NestedMvpIContainer.mvp_dx := dx; NestedMvpIContainer.mvp_ex := ex; NestedMvpIContainer.mvp_rx := rx; NestedMvpIContainer.mvp_gx := gx; NestedMvpIContainer.mvp_yx := yx; NestedMvpIContainer.mvp_ax := ax; NestedMvpIContainer.mvp_fx := fx |}) //.
      exact (nested_tau_cons_checked (orc := orc) (hup := hup) (hxf := {| NestedMvpIContainer.mvp_hx := hx; NestedMvpIContainer.mvp_kx := false; NestedMvpIContainer.mvp_cx := false; NestedMvpIContainer.mvp_ux := false; NestedMvpIContainer.mvp_sx := false; NestedMvpIContainer.mvp_wx := false; NestedMvpIContainer.mvp_nx := false; NestedMvpIContainer.mvp_ox := false; NestedMvpIContainer.mvp_px := false; NestedMvpIContainer.mvp_lx := false; NestedMvpIContainer.mvp_lc := false; NestedMvpIContainer.mvp_li := false; NestedMvpIContainer.mvp_tx := tx; NestedMvpIContainer.mvp_bx := bx; NestedMvpIContainer.mvp_dx := dx; NestedMvpIContainer.mvp_ex := ex; NestedMvpIContainer.mvp_rx := rx; NestedMvpIContainer.mvp_gx := gx; NestedMvpIContainer.mvp_yx := yx; NestedMvpIContainer.mvp_ax := ax; NestedMvpIContainer.mvp_fx := fx |})
               univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
Qed.

(** One run 15 block step, for an arbitrary model of the prefix. *)
Lemma nested_block_n_r15 {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  wf (mk_global_env univs rest Retroknowledge.empty) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_block_okb_n_r15 rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_block_n_r15 g rest kn md).
Proof.
  intros hu hrest wfr hfresh IH hud hon hblk. rw /genv_block_n_r15. rw /mvp_block_okb_n_r15 in hblk.
  destruct (mvp_block_okb_x rest kn md) eqn:hx.
  + clear hblk. move: hx. rw /mvp_block_okb_x /genv_block_step. intros hblk.
    destruct (plain_blockb kn md) eqn:hp.
    * destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
      exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
    * cbn in hblk.
      destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
      -- apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
                 univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon).
         destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn; [reflexivity|].
         rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor].
         destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
         { exact (mvp_nested_okb_of_cap (orc := o0) rest kn md hc0 hco hde hix hor). }
         exact (mvp_nested_okb_of_cap_x _ rest kn md hblk hco hde hix hor).
      -- destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn.
         { exfalso. have h' := mvp_nested_okb_copy (orc := o0) rest kn md hn.
           have h'' := mvp_nested_okb_deps (orc := o0) rest kn md hn.
           have h3 := mvp_nested_okb_indexed (orc := o0) rest kn md hn.
           have h4 := mvp_nested_okb_order (orc := o0) rest kn md hn.
           rw h' h'' h3 h4 in hco. discriminate. }
         destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
         { exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _)
                    univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc0). }
         exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (hup := hup)
                  univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
  + cbn in hblk. destruct (mvp_nested_norm_okb rest kn md) eqn:hno.
    * move: hno. rw /mvp_nested_norm_okb.
      destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md'|] eqn:hn; [|discriminate].
      move=> /andP [/andP [/andP [hne clu] clo] hck].
      exact (nested_norm_cons_checked univs Retroknowledge.empty rest kn md md' _ hu hrest hfresh IH hud hon hn hne clu clo hck).
    * move: hblk hno. rw /mvp_nested_strip_okb /mvp_nested_norm_okb.
      destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md1|] eqn:hn; [|discriminate].
      destruct (mvp_strip_block kn md1) as [md2|] eqn:hs; [|discriminate].
      move=> /andP [/andP [/andP [hne clu] clo] hck] _.
      exact (nested_strip_cons_checked univs Retroknowledge.empty rest kn md md1 md2 _ hu hrest hfresh IH hud hon hn hs hne clu clo hck).
Qed.

(** Run 21: one step of the open key argument arm. *)
Lemma nested_k_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_k_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_k_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_k_step. destruct (mvp_nested_k1_okb rest kn md) eqn:h1.
  - rewrite /genv_k1_step. destruct (mvp_nested_cap_k_okb rest kn md) eqn:hc.
    + exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkx_on)
               univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) _ _ _ _ eq_refl) hc).
    + move: h1. rewrite /mvp_nested_k1_okb hc /= /mvp_nested_tbl_k_okb. move=> /andP [htbl hck].
      exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkx_on)
               univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_k_okb h1 /=. move=> /andP [/andP [_ hnc] hz'].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    move/andP: hz' => [clo hk1]. rewrite /genv_k1_step.
    destruct (mvp_nested_cap_k_okb rest kn md') eqn:hc.
    + exact (nested_zeta_cons_checked mvp_ft_nil NestedMvpIContainer.mvp_hkx_on univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) _ _ _ _ eq_refl) hc).
    + move: hk1. rewrite /mvp_nested_k1_okb hc /= /mvp_nested_tbl_k_okb. move=> /andP [htbl hck].
      exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hkx_on univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.
(** Run 27: one step of the C3 arm (the τ and typing sides without
    [mvp_cx = false]). *)
Lemma nested_c_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_c_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_c_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_c_step. destruct (mvp_nested_c1_okb rest kn md) eqn:h1.
  - rewrite /genv_c1_step. destruct (mvp_nested_cap_c_okb rest kn md) eqn:hc.
    + exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcx_on)
               univs Retroknowledge.empty rest kn md _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcx_on) _ _ _ _ eq_refl) wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcx_on) _ _ _ _ eq_refl) hc).
    + move: h1. rewrite /mvp_nested_c1_okb hc /= /mvp_nested_tbl_c_okb. move=> /andP [htbl hck].
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcx_on)
               univs Retroknowledge.empty rest kn md _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcx_on) _ _ _ _ eq_refl) wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_c_okb h1 /=. move=> /andP [/andP [_ hnc] hz'].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    move/andP: hz' => [clo hk1]. rewrite /genv_c1_step.
    destruct (mvp_nested_cap_c_okb rest kn md') eqn:hc.
    + exact (nested_zeta_cons_checked_c mvp_ft_nil NestedMvpIContainer.mvp_hkcx_on univs Retroknowledge.empty rest kn md md' _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcx_on) _ _ _ _ eq_refl)
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcx_on) _ _ _ _ eq_refl) hc).
    + move: hk1. rewrite /mvp_nested_c1_okb hc /= /mvp_nested_tbl_c_okb. move=> /andP [htbl hck].
      exact (nested_zeta_cons_checked_c mvp_ft_of NestedMvpIContainer.mvp_hkcx_on univs Retroknowledge.empty rest kn md md' _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcx_on) _ _ _ _ eq_refl)
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.

(** Run 29: one step of the S2/S3 arm (the run 27 [_c] theorems at
    [mvp_hkcux_on]; no hypothesis on [mvp_ux]). *)
Lemma nested_u_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_u_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_u_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_u_step. destruct (mvp_nested_u1_okb rest kn md) eqn:h1.
  - rewrite /genv_u1_step. destruct (mvp_nested_cap_u_okb rest kn md) eqn:hc.
    + exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcux_on)
               univs Retroknowledge.empty rest kn md _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcux_on) _ _ _ _ eq_refl) wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcux_on) _ _ _ _ eq_refl) hc).
    + move: h1. rewrite /mvp_nested_u1_okb hc /mvp_nested_tbl_u_okb. destruct (is_nil ncs); [discriminate|]. move=> /andP [htbl hck].
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcux_on)
               univs Retroknowledge.empty rest kn md _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcux_on) _ _ _ _ eq_refl) wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_u_okb h1.
    destruct (mvp_has_letb md && mvp_nocase_block kn md) eqn:hl; [|discriminate].
    move/andP: hl => [_ hnc].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    destruct (mvp_closedb _ md') eqn:clo; [|discriminate]. move=> hk1. rewrite /genv_u1_step.
    destruct (mvp_nested_cap_u_okb rest kn md') eqn:hc.
    + exact (nested_zeta_cons_checked_c mvp_ft_nil NestedMvpIContainer.mvp_hkcux_on univs Retroknowledge.empty rest kn md md' _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcux_on) _ _ _ _ eq_refl)
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcux_on) _ _ _ _ eq_refl) hc).
    + move: hk1. rewrite /mvp_nested_u1_okb hc /mvp_nested_tbl_u_okb. destruct (is_nil ncs); [discriminate|]. move=> /andP [htbl hck].
      exact (nested_zeta_cons_checked_c mvp_ft_of NestedMvpIContainer.mvp_hkcux_on univs Retroknowledge.empty rest kn md md' _ (mvp_s2_keys_okb_off (hxf := NestedMvpIContainer.mvp_hkcux_on) _ _ _ _ eq_refl)
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.

(** Run 30 (S2): the step of the run 30 arm; the key check of the gate is
    the S2 hypothesis of the run 27 [_c] theorems. *)
Lemma nested_s_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_s_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_s_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_s_step. destruct (mvp_nested_s1_okb rest kn md) eqn:h1.
  - rewrite /genv_s1_step. destruct (mvp_nested_cap_s_okb rest kn md) eqn:hc.
    + have [hck hs2] := mvp_nested_cap_s_okbP rest kn md hc.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcusx_on)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) _ _ _ _ eq_refl) hck).
    + move: h1. rewrite /mvp_nested_s1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_s_okbP rest kn md ht.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcusx_on)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_s_okb h1.
    destruct (mvp_has_letb md); [|discriminate].
    destruct (mvp_nocase_block kn md) eqn:hnc; [|discriminate].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    destruct (mvp_closedb _ md') eqn:clo; [|discriminate]. move=> hk1. rewrite /genv_s1_step.
    destruct (mvp_nested_cap_s_okb rest kn md') eqn:hc.
    + have [hck hs2] := mvp_nested_cap_s_okbP rest kn md' hc.
      exact (nested_zeta_cons_checked_c mvp_ft_nil NestedMvpIContainer.mvp_hkcusx_on univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusx_on) _ _ _ _ eq_refl) hck).
    + move: hk1. rewrite /mvp_nested_s1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_s_okbP rest kn md' ht.
      exact (nested_zeta_cons_checked_c mvp_ft_of NestedMvpIContainer.mvp_hkcusx_on univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.

(** Run 32: the step of the run 32 arm (same proof at [mvp_hkcusxw_on]). *)
Lemma nested_w_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_w_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_w_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_w_step. destruct (mvp_nested_w1_okb rest kn md) eqn:h1.
  - rewrite /genv_w1_step. destruct (mvp_nested_cap_w_okb rest kn md) eqn:hc.
    + have [hck hs2] := mvp_nested_cap_w_okbP rest kn md hc.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcusxw_on)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) _ _ _ _ eq_refl) hck).
    + move: h1. rewrite /mvp_nested_w1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_w_okbP rest kn md ht.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcusxw_on)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_w_okb h1.
    destruct (mvp_has_letb md); [|discriminate].
    destruct (mvp_nocase_block kn md) eqn:hnc; [|discriminate].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    destruct (mvp_closedb _ md') eqn:clo; [|discriminate]. move=> hk1. rewrite /genv_w1_step.
    destruct (mvp_nested_cap_w_okb rest kn md') eqn:hc.
    + have [hck hs2] := mvp_nested_cap_w_okbP rest kn md' hc.
      exact (nested_zeta_cons_checked_c mvp_ft_nil NestedMvpIContainer.mvp_hkcusxw_on univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxw_on) _ _ _ _ eq_refl) hck).
    + move: hk1. rewrite /mvp_nested_w1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_w_okbP rest kn md' ht.
      exact (nested_zeta_cons_checked_c mvp_ft_of NestedMvpIContainer.mvp_hkcusxw_on univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.

(** Run 33: the step of the run 33 arm (same proof at [mvp_hkcusxwn_on]). *)
Lemma nested_a_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_a_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_a_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_a_step. destruct (mvp_nested_a1_okb rest kn md) eqn:h1.
  - rewrite /genv_a1_step. destruct (mvp_nested_cap_a_okb rest kn md) eqn:hc.
    + have [hck hs2] := mvp_nested_cap_a_okbP rest kn md hc.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) _ _ _ _ eq_refl) hck).
    + move: h1. rewrite /mvp_nested_a1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_a_okbP rest kn md ht.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_a_okb h1.
    destruct (mvp_has_letb md); [|discriminate].
    destruct (mvp_nocase_block kn md) eqn:hnc; [|discriminate].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    destruct (mvp_closedb _ md') eqn:clo; [|discriminate]. move=> hk1. rewrite /genv_a1_step.
    destruct (mvp_nested_cap_a_okb rest kn md') eqn:hc.
    + have [hck hs2] := mvp_nested_cap_a_okbP rest kn md' hc.
      exact (nested_zeta_cons_checked_c mvp_ft_nil NestedMvpIContainer.mvp_hkcusxwn_on univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) _ _ _ _ eq_refl) hck).
    + move: hk1. rewrite /mvp_nested_a1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_a_okbP rest kn md' ht.
      exact (nested_zeta_cons_checked_c mvp_ft_of NestedMvpIContainer.mvp_hkcusxwn_on univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.

(** ** Run 34 (decision E): the normalised block as a gate input

    The block is first normalised by the certified pass replayed at
    [mvp_nfl_on] ([mvp_norm_block_g mvp_nfl_on], NestedMvpNormPassOn.v) with
    the supplied certificates [ncs], after the certified zeta pass
    ([mvp_zeta_block]) when a constructor has a let-in field; the resulting
    block is checked by the run 33 capture alternatives ([mvp_nested_a1_okb],
    at [mvp_hkcusxwn_on]).  The model is the capture model of the normalised
    block, transported back along the pass ([nb_env_model_cons_tele]) and,
    for let-ins, along the zeta pass ([zb_env_model_cons]). *)

(** The model step of a block normalised at [mvp_nfl_on]: the input block may
    be well formed at any stable positivity criterion (the declared block at
    the default one, a zeta'd block at [mvp_triv_pc]). *)
Theorem nested_normg_cons_checked_c {cf : checker_flags} {pc0 : PositivityCriterion} {pst0 : PositivityStable}
  (ft : NestedMvpCompile.mvp_ftab) (hxf : NestedMvpIContainer.mvp_hxf) univs retro rest kn md md' (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  mvp_s2_keys_okb (hxf := hxf) rest kn (mvp_target_name rest kn) md' = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro) ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  wf (positivity_criterion := pc0) (arities_env (mk_global_env univs rest retro, md.(ind_universes)) kn md).1 ->
  on_inductive (pc := pc0) (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md = Some md' ->
  md.(ind_bodies) <> [] -> closedu_mindb md ->
  (forall i b, nth_error md.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)) md b) ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' ->
  mvp_tbl_fok (ft := ft) (hxf := hxf) rest (mvp_target_name rest kn) md' kn ->
  mvp_nested_cap_okb (orc := orc) (ft := ft) (hxf := hxf) rest kn md' ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := ft) rest kn (mvp_target_name rest kn) md')
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|).
Proof.
  intros hs2 wfr hfresh IH hud wfa hon hn ne clu cli clo htbl hck.
  have wft : wf (positivity_criterion := mvp_triv_pc) (mk_global_env univs rest retro)
    := wf_production_transfer mvp_triv_accepts _ wfr.
  destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [[hfin hnp hnpr hpar] [huni hvar hbod hpa hvok]].
  have oi' := mvp_norm_g_oi (gcc := structural_guard_checker_correct) (pc0 := pc0) (pst0 := pst0) mvp_nfl_on univs retro rest kn md md' ncs wfa hon hn.
  have hud' : on_udecl univs md'.(ind_universes) by rw huni.
  have modeled' : realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := ft) rest kn (mvp_target_name rest kn) md')
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|).
  { apply (nested_tau_cons_checked_gen_c (pc := mvp_triv_pc) (pst := mvp_triv_pst) (orc := orc) (ft := ft) (hxf := hxf) (hup := hup)
             univs retro rest kn md' g hs2 wfr mvp_triv_accepts hfresh IH hud'); [|exact clo|exact htbl|exact hck].
    rw huni. exact oi'. }
  have hmc := hck. move: hmc. rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_transfer_okb.
  move=> /andP [/andP [/andP [/andP [/andP [_ /andP [hmono _]] cls'] _] _] _].
  have mono : md.(ind_universes) = Monomorphic_ctx.
  { rw -huni. apply/mvp_monomorphicb_spec. exact hmono. }
  apply (nb_env_model_cons_tele univs retro rest kn md md' g _ wfr hfresh IH modeled' (nested_tau_step_agree _ _ _ _ _ _) hud mono
           (mvp_norm_nb_block_g _ _ _ _ _ _ hn) (eq_trans (eq_sym hvar) (mvp_nested_cap_okb_novar _ _ _ hck)) clu cls').
  - exact cli.
  - apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) hpa d hd).
    rw /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
  - exact (mvp_norm_args_assumptions_g _ _ _ _ _ _ hn).
  - intros w i b b' k c c' hw hi hi' hk hk'.
    apply (tconv_tele_ceqv (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) _ md.(ind_universes) w).
    + exact (snd (realized_sound_in _ _ md.(ind_universes) (mk_global_env univs rest retro) modeled' wfr eq_refl)).
    + exact hw.
    + exact (mvp_norm_g_fields (gcc := structural_guard_checker_correct) (pc0 := pc0) (pst0 := pst0) mvp_nfl_on univs retro rest kn md md' ncs
               wft hfresh hud wfa hon hn ne i b b' k c c' hi hi' hk hk').
Qed.

(** The gate of a block without let-in field: the pass at [mvp_nfl_on]
    returns a block [mn], and [mn] is accepted by the run 33 capture
    alternatives.  When the pass changes nothing (same bodies; the pass
    only rewrites bodies) the arm refuses at once: the run 33 arm has
    already decided that block.  The comparison is on [ind_bodies] and
    not on the whole block: equality of [universes_decl] goes through
    proof irrelevance, which the public theorems must not depend on. *)
Definition mvp_nested_e1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md with
  | Some mn =>
    if mn.(ind_bodies) == md.(ind_bodies) then false
    else if is_nil md.(ind_bodies) then false
    else if closedu_mindb md then
      (if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl mn) :: rest) Retroknowledge.empty)) mn
       then mvp_nested_a1_okb rest kn mn else false)
    else false
  | None => false
  end.

(** The run 34 arm: refused at once without certificates; a block with a
    let-in field is zeta'd first (under the conditions of the zeta arm). *)
Definition mvp_nested_e_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if is_nil ncs then false
  else if mvp_has_letb md then
    (if mvp_nocase_block kn md then
       match mvp_zeta_block kn md with
       | Some mz =>
         if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl mz) :: rest) Retroknowledge.empty)) mz
         then mvp_nested_e1_okb rest kn mz else false
       | None => false
       end
     else false)
  else mvp_nested_e1_okb rest kn md.

Definition genv_e1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  match mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md with
  | Some mn => genv_a1_step g rest kn mn
  | None => g
  end.

Definition genv_e_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_has_letb md then
    match mvp_zeta_block kn md with
    | Some mz => zeta_genv (genv_e1_step g rest kn mz) kn md
    | None => g
    end
  else genv_e1_step g rest kn md.

Lemma mvp_nested_a1_okb_novar rest kn md : mvp_nested_a1_okb rest kn md = true -> md.(ind_variance) = None.
Proof.
  rewrite /mvp_nested_a1_okb. destruct (mvp_nested_cap_a_okb rest kn md) eqn:hc.
  - intros _. have [hck _] := mvp_nested_cap_a_okbP rest kn md hc. exact (mvp_nested_cap_okb_novar _ _ _ hck).
  - destruct (is_nil ncs); [discriminate|].
    move=> ht. have [_ [hck _]] := mvp_nested_tbl_a_okbP rest kn md ht. exact (mvp_nested_cap_okb_novar _ _ _ hck).
Qed.

Lemma mvp_nested_e1_okb_novar rest kn md : mvp_nested_e1_okb rest kn md = true -> md.(ind_variance) = None.
Proof.
  rewrite /mvp_nested_e1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|] eqn:hn; [|discriminate].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [discriminate|].
  destruct (is_nil md.(ind_bodies)); [discriminate|].
  destruct (closedu_mindb md); [|discriminate].
  destruct (mvp_closedb _ mn); [|discriminate]. move=> h1.
  destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [_ [_ hvar _ _ _]].
  exact (eq_trans (eq_sym hvar) (mvp_nested_a1_okb_novar _ _ _ h1)).
Qed.

Lemma genv_e1_step_agree g rest kn md : mvp_nested_e1_okb rest kn md = true ->
  genv_agree (fun c => negb (kn == c)) (genv_e1_step g rest kn md) g.
Proof.
  rewrite /mvp_nested_e1_okb /genv_e1_step.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|discriminate].
  intros _. rewrite /genv_a1_step. destruct (mvp_nested_cap_a_okb rest kn mn); exact (nested_tau_step_agree _ _ _ _ _ _).
Qed.

Lemma nested_e1_step {cf : checker_flags} {pc0 : PositivityCriterion} {pst0 : PositivityStable}
  univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest Retroknowledge.empty) ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  wf (positivity_criterion := pc0) (arities_env (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md).1 ->
  on_inductive (pc := pc0) (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  (forall i b, nth_error md.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md b) ->
  mvp_nested_e1_okb rest kn md = true ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_e1_step g rest kn md).
Proof.
  intros wfr hfresh IH hud wfa hon cli. rewrite /mvp_nested_e1_okb /genv_e1_step.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|] eqn:hn; [|discriminate].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [discriminate|].
  destruct (is_nil md.(ind_bodies)) eqn:hne; [discriminate|].
  destruct (closedu_mindb md) eqn:clu; [|discriminate].
  destruct (mvp_closedb _ mn) eqn:clo; [|discriminate]. move=> h1.
  have ne : md.(ind_bodies) <> [].
  { intros e. rewrite e in hne. discriminate hne. }
  rewrite /genv_a1_step. destruct (mvp_nested_cap_a_okb rest kn mn) eqn:hc.
  - have [hck hs2] := mvp_nested_cap_a_okbP rest kn mn hc.
    exact (nested_normg_cons_checked_c (pc0 := pc0) (pst0 := pst0) mvp_ft_nil NestedMvpIContainer.mvp_hkcusxwn_on
             univs Retroknowledge.empty rest kn md mn _ hs2 wfr hfresh IH hud wfa hon hn ne clu cli clo
             (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkcusxwn_on) _ _ _ _ eq_refl) hck).
  - move: h1. rewrite /mvp_nested_a1_okb hc. destruct (is_nil ncs); [discriminate|].
    move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_a_okbP rest kn mn ht.
    exact (nested_normg_cons_checked_c (pc0 := pc0) (pst0 := pst0) mvp_ft_of NestedMvpIContainer.mvp_hkcusxwn_on
             univs Retroknowledge.empty rest kn md mn _ hs2 wfr hfresh IH hud wfa hon hn ne clu cli clo htbl hck).
Qed.

(** Run 34: the step of the run 34 arm. *)
Lemma nested_e_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_e_okb rest kn md = true ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_e_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have clm : forall i b, nth_error md.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md b.
  { intros i b hi.
    eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs Retroknowledge.empty kn md rest wfr hfresh IH hud hon i b hi)].
    intros c h. exact h. }
  rewrite /mvp_nested_e_okb /genv_e_step. destruct (is_nil ncs); [discriminate|].
  destruct (mvp_has_letb md).
  - destruct (mvp_nocase_block kn md) eqn:hnc; [|discriminate].
    destruct (mvp_zeta_block kn md) as [mz|] eqn:hz; [|discriminate].
    destruct (mvp_closedb _ mz) eqn:clz; [|discriminate]. move=> he.
    have huni := zt_univs _ _ _ hz.
    have oiz := mvp_zeta_on_inductive (gcc := structural_guard_checker_correct) kn
                  (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) md mz
                  (wf_arities_env hu hrest hfresh hud hon) hon hz.
    have hudz : on_udecl univs mz.(ind_universes) by rw huni.
    have wfaz : wf (positivity_criterion := mvp_triv_pc)
                  (arities_env (mk_global_env univs rest Retroknowledge.empty, mz.(ind_universes)) kn mz).1.
    { rewrite /arities_env (mvp_zeta_arities _ _ _ hz).
      exact (wf_production_transfer mvp_triv_accepts _ (wf_arities_env hu hrest hfresh hud hon)). }
    have modz : realized_env_model (mk_global_env univs ((kn, InductiveDecl mz) :: rest) Retroknowledge.empty) (genv_e1_step g rest kn mz).
    { apply (nested_e1_step (pc0 := mvp_triv_pc) (pst0 := mvp_triv_pst) (hup := hup) univs rest kn mz g wfr hfresh IH hudz wfaz);
        [rw huni; exact oiz| |exact he].
      intros i b hi. exact (mvp_closedb_spec _ mz i b clz hi). }
    have hnov : md.(ind_variance) = None.
    { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [e6 _]]]]]]. rw -e6.
      exact (mvp_nested_e1_okb_novar _ _ _ he). }
    exact (zb_env_model_cons univs Retroknowledge.empty rest kn md mz _ _ hfresh IH modz
             (genv_e1_step_agree _ _ _ _ he) hud hz hnc hnov clm).
  - move=> he.
    exact (nested_e1_step (pc0 := pcuic_positivity_criterion)
             (pst0 := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct)) (hup := hup) univs rest kn md g wfr hfresh IH hud
             (wf_arities_env hu hrest hfresh hud hon) hon clm he).
Qed.

(** Run 47: the result-index check is equal at two flag records that agree
    on the fields it reads (the nine of [Section GateKXR], [mvp_ex] and
    [mvp_rx]), in the form the hypothesis [hidx] of [HxMonoEnv] expects. *)
Lemma mvp_indexed_capb_hx_eq (h0 h1 : NestedMvpIContainer.mvp_hxf)
  (e1 : @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h0)
  (e2 : @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h0)
  (e3 : @NestedMvpIContainer.mvp_ux h1 = @NestedMvpIContainer.mvp_ux h0)
  (e4 : @NestedMvpIContainer.mvp_sx h1 = @NestedMvpIContainer.mvp_sx h0)
  (e5 : @NestedMvpIContainer.mvp_wx h1 = @NestedMvpIContainer.mvp_wx h0)
  (e6 : @NestedMvpIContainer.mvp_nx h1 = @NestedMvpIContainer.mvp_nx h0)
  (e7 : @NestedMvpIContainer.mvp_lx h1 = @NestedMvpIContainer.mvp_lx h0)
  (e8 : @NestedMvpIContainer.mvp_lc h1 = @NestedMvpIContainer.mvp_lc h0)
  (e9 : @NestedMvpIContainer.mvp_li h1 = @NestedMvpIContainer.mvp_li h0)
  (e10 : @NestedMvpIContainer.mvp_gsw h1 = @NestedMvpIContainer.mvp_gsw h0)
  (eex : @NestedMvpIContainer.mvp_ex h1 = @NestedMvpIContainer.mvp_ex h0)
  (erx : @NestedMvpIContainer.mvp_rx h1 = @NestedMvpIContainer.mvp_rx h0) rest kn tg md :
  mvp_indexed_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_indexed_capb (orc := orc) (hxf := h1) rest kn tg md = true.
Proof. rewrite (mvp_indexed_capb_kxr h1 h0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 eex erx). exact id. Qed.

(** Run 44 (item 1): monotonicity of the capture gate between two flag
    records that agree on the nine fields read outside the checker, given
    the monotonicity of [mvp_copy_capb].  Every other conjunct is moved from
    [h1] to [h0] by rewriting with the [_kxr] equations ([Section GateKXR]),
    never by conversion; the sections [OxMonoEnv], [PxMonoEnv], [TxMonoEnv]
    below are its instances. *)
Section HxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h0 h1 : NestedMvpIContainer.mvp_hxf).
Hypotheses (e1 : @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h0)
  (e2 : @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h0)
  (e3 : @NestedMvpIContainer.mvp_ux h1 = @NestedMvpIContainer.mvp_ux h0)
  (e4 : @NestedMvpIContainer.mvp_sx h1 = @NestedMvpIContainer.mvp_sx h0)
  (e5 : @NestedMvpIContainer.mvp_wx h1 = @NestedMvpIContainer.mvp_wx h0)
  (e6 : @NestedMvpIContainer.mvp_nx h1 = @NestedMvpIContainer.mvp_nx h0)
  (e7 : @NestedMvpIContainer.mvp_lx h1 = @NestedMvpIContainer.mvp_lx h0)
  (e8 : @NestedMvpIContainer.mvp_lc h1 = @NestedMvpIContainer.mvp_lc h0)
  (e9 : @NestedMvpIContainer.mvp_li h1 = @NestedMvpIContainer.mvp_li h0)
  (e10 : @NestedMvpIContainer.mvp_gsw h1 = @NestedMvpIContainer.mvp_gsw h0).
Hypothesis hcopy : forall rest kn tg md,
  mvp_copy_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_copy_capb (orc := orc) (hxf := h1) rest kn tg md = true.
(* Run 45 (D2): the order check reads the fifteenth switch [mvp_dx] (the
   conversion-aware late arm), so it is a monotonicity hypothesis too. *)
Hypothesis hord : forall rest kn tg md,
  mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = true.
(* Run 47: the result-index check reads the seventeenth switch [mvp_rx]
   (and [mvp_ex], through the late oracle), so it is a monotonicity
   hypothesis too. *)
Hypothesis hidx : forall rest kn tg md,
  mvp_indexed_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_indexed_capb (orc := orc) (hxf := h1) rest kn tg md = true.

Lemma mvp_copies_validb_hx rest kn tg md :
  mvp_copies_validb (hxf := h1) rest kn tg md = mvp_copies_validb (hxf := h0) rest kn tg md.
Proof using e1 e2 e3 e4 e5 e6 e7 e8 e9 e10.
  rewrite /mvp_copies_validb.
  rewrite (mvp_compile_kx h1 h0 _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_originals_kx h1 h0 _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10)
    (mvp_copies_kx h1 h0 _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) (mvp_caps_okb_kx h1 h0 _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10).
  reflexivity.
Qed.

Lemma mvp_nested_cap_checksb_hx rest kn md :
  mvp_nested_cap_checksb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_checksb (orc := orc) (hxf := h1) rest kn md = true.
Proof using e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hcopy hord hidx.
  rewrite /mvp_nested_cap_checksb. cbv zeta.
  rewrite ?(mvp_fields_okb_kxr h1 h0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) mvp_copies_validb_hx
    ?(mvp_copy_sorts_okb_kxr h1 h0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10)
    ?(mvp_deps_gokb_kxr h1 h0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10).
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [c0 c1] c2] c3] c4] c5] c6] c7] c8] c9] c10].
  have c7' := hcopy _ _ _ _ c7. have c5' := hord _ _ _ _ c5. have c9' := hidx _ _ _ _ c9.
  apply/andP; split; [|exact c10]. apply/andP; split; [|exact c9']. apply/andP; split; [|exact c8].
  apply/andP; split; [|exact c7'].
  apply/andP; split; [|exact c6].
  apply/andP; split; [|exact c5'].
  apply/andP; split; [|exact c4]. apply/andP; split; [|exact c3]. apply/andP; split; [|exact c2].
  apply/andP; split; [exact c0|exact c1].
Qed.

Lemma mvp_nested_cap_okb_hx rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof using e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hcopy hord hidx.
  rewrite !mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30. cbv zeta.
  rewrite /mvp_nested_transfer_okb ?(mvp_counts_okb_kxr h1 h0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10) ?(mvp_compile_kxr h1 h0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10).
  move=> /andP [/andP [/andP [/andP [/andP [c0 c1] c2] c3] c4] c5].
  have c0' := mvp_nested_cap_checksb_hx _ _ _ c0.
  apply/andP; split; [|exact c5]. apply/andP; split; [|exact c4]. apply/andP; split; [|exact c3].
  apply/andP; split; [|exact c2]. apply/andP; split; [exact c0'|exact c1].
Qed.
End HxMonoEnv.

(** ** Run 35: the run 33 and run 34 arms at any flag instance

    The literal texts of the run 33 arm ([mvp_nested_a_okb], [genv_a_step],
    [nested_a_step]) and of the run 34 arm ([mvp_nested_e_okb],
    [genv_e_step], [nested_e_step]) with the flag instance [h] as a
    parameter instead of [mvp_hkcusxwn_on]; at [mvp_hkcusxwn_on] they are
    the run 33 and run 34 arms by conversion.  The run 35 gate runs them at
    [mvp_hkcusxwno_on], whose eighth switch [mvp_ox] widens the leaf of a
    lifted direct occurrence to index arguments ([mvp_clam0_ib],
    NestedMvpTarget.v).  The checks are monotone in that switch
    ([mvp_nested_cap_okb_ox]), so each arm at [mvp_hkcusxwno_on] accepts
    every block its run 33 / run 34 counterpart accepts
    ([mvp_nested_h_okb_ox], [mvp_nested_g_okb_ox]). *)
Section OxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_ox_set false h).
Notation h1 := (NestedMvpIContainer.mvp_ox_set true h).

Lemma mvp_order_capb_ox rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_copies_validb_ox rest kn tg md :
  mvp_copies_validb (hxf := h1) rest kn tg md = mvp_copies_validb (hxf := h0) rest kn tg md.
Proof.
  rewrite /mvp_copies_validb.
  rewrite (mvp_compile_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_originals_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_copies_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_caps_okb_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_nested_cap_checksb_ox rest kn md :
  mvp_nested_cap_checksb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_checksb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_checksb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_ox h) (fun r k t m e => eq_trans (mvp_order_capb_ox r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.

Lemma mvp_nested_cap_okb_ox rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_ox h) (fun r k t m e => eq_trans (mvp_order_capb_ox r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End OxMonoEnv.

(** Run 36 (P): the same in the ninth switch [mvp_px]. *)
Section PxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_px_set false h).
Notation h1 := (NestedMvpIContainer.mvp_px_set true h).

Lemma mvp_order_capb_px rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_copies_validb_px rest kn tg md :
  mvp_copies_validb (hxf := h1) rest kn tg md = mvp_copies_validb (hxf := h0) rest kn tg md.
Proof.
  rewrite /mvp_copies_validb.
  rewrite (mvp_compile_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_originals_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_copies_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_caps_okb_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_nested_cap_checksb_px rest kn md :
  mvp_nested_cap_checksb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_checksb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_checksb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_px h) (fun r k t m e => eq_trans (mvp_order_capb_px r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.

Lemma mvp_nested_cap_okb_px rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_px h) (fun r k t m e => eq_trans (mvp_order_capb_px r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End PxMonoEnv.

(** Run 44 (item 1): the same in the thirteenth switch [mvp_tx]. *)
Section TxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_tx_set false h).
Notation h1 := (NestedMvpIContainer.mvp_tx_set true h).

Lemma mvp_order_capb_tx rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_copies_validb_tx rest kn tg md :
  mvp_copies_validb (hxf := h1) rest kn tg md = mvp_copies_validb (hxf := h0) rest kn tg md.
Proof.
  rewrite /mvp_copies_validb.
  rewrite (mvp_compile_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_originals_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_copies_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (mvp_caps_okb_kx h1 h0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  reflexivity.
Qed.

Lemma mvp_nested_cap_checksb_tx rest kn md :
  mvp_nested_cap_checksb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_checksb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_checksb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_tx h) (fun r k t m e => eq_trans (mvp_order_capb_tx r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.

Lemma mvp_nested_cap_okb_tx rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_tx h) (fun r k t m e => eq_trans (mvp_order_capb_tx r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End TxMonoEnv.

(** Run 44 (item 2, B'): the same for the fourteenth switch [mvp_bx] (the
    β-field check with open arguments; Section [BxMono] of
    NestedMvpBxMono.v). *)
Section BxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_bx_set false h).
Notation h1 := (NestedMvpIContainer.mvp_bx_set true h).

Lemma mvp_order_capb_bx rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_nested_cap_okb_bx rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_bx h) (fun r k t m e => eq_trans (mvp_order_capb_bx r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End BxMonoEnv.

(** Run 53 (fix 1): the same for the nineteenth switch [mvp_yx] (the
    δβ oracle of the lead and β index checks; Section [YxMono] of
    NestedMvpYxMono.v). *)
Section YxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_yx_set false h).
Notation h1 := (NestedMvpIContainer.mvp_yx_set true h).

Lemma mvp_order_capb_yx rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_nested_cap_okb_yx rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_yx h) (fun r k t m e => eq_trans (mvp_order_capb_yx r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End YxMonoEnv.

(** Run 55: the same for the twentieth switch [mvp_ax] (Section [AxMono]
    of NestedMvpAxMono.v). *)
Section AxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_ax_set false h).
Notation h1 := (NestedMvpIContainer.mvp_ax_set true h).

Lemma mvp_order_capb_ax rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_nested_cap_okb_ax rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_ax h) (fun r k t m e => eq_trans (mvp_order_capb_ax r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End AxMonoEnv.

(** Run 58: the same for the twenty-first switch [mvp_fx] (Section [FxMono]
    of NestedMvpFxMono.v). *)
Section FxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_fx_set false h).
Notation h1 := (NestedMvpIContainer.mvp_fx_set true h).

Lemma mvp_order_capb_fx rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_nested_cap_okb_fx rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_fx h) (fun r k t m e => eq_trans (mvp_order_capb_fx r k t m) e) (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End FxMonoEnv.

(** Run 45 (D2): the same for the fifteenth switch [mvp_dx] (the
    conversion-aware late check, [mvp_late_fieldb_d] of NestedMvpTarget.v).
    Here the copy-side checks are equal at both values (Section [DxMono] of
    NestedMvpDxMono.v) and the order check is the monotone one: at
    [mvp_dx = false] it is the run 44 text ([mvp_order_dvb_off]), and the
    switch only adds an alternative ([mvp_order_dvb_on]). *)
Section DxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_dx_set false h).
Notation h1 := (NestedMvpIContainer.mvp_dx_set true h).

Lemma mvp_order_capb_dx rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = true.
Proof.
  rewrite /mvp_order_capb.
  rewrite (mvp_order_dvb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  change (@NestedMvpIContainer.mvp_dx h0) with false. change (@NestedMvpIContainer.mvp_dx h1) with true.
  exact (mvp_order_dvb_on _ _ (mvp_gate_cv_late_e _ _ _ _) _ _ _ _).
Qed.

Lemma mvp_nested_cap_okb_dx rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_dx h) mvp_order_capb_dx (mvp_indexed_capb_hx_eq h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) rest kn md). Qed.
End DxMonoEnv.

(** Run 46: the same for the sixteenth switch [mvp_ex] (the entry
    [mvp_cv_d2u] of the late oracle, [mvp_late_cve] of NestedMvpTarget.v).
    The copy-side checks do not read it (NestedMvpExMono.v) and the order
    check is the monotone one: at [mvp_ex = false] it is the run 45 text
    ([mvp_order_capb_r45_eq]), and the switch only adds an oracle entry
    ([mvp_order_dvb_cve_on]). *)
Section ExMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_ex_set false h).
Notation h1 := (NestedMvpIContainer.mvp_ex_set true h).

Lemma mvp_order_capb_ex rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = true.
Proof.
  rewrite /mvp_order_capb.
  rewrite (mvp_order_dvb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  change (@NestedMvpIContainer.mvp_ex h0) with false. change (@NestedMvpIContainer.mvp_ex h1) with true.
  change (@NestedMvpIContainer.mvp_dx h1) with (@NestedMvpIContainer.mvp_dx h0).
  exact (mvp_order_dvb_cve_on _ _ _ _ _ _).
Qed.

(* Run 47: the result-index check reads [mvp_ex] through the late oracle
   (at [mvp_rx]); the switch only adds an oracle entry. *)
Lemma mvp_indexed_capb_ex rest kn tg md :
  mvp_indexed_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_indexed_capb (orc := orc) (hxf := h1) rest kn tg md = true.
Proof.
  rewrite /mvp_indexed_capb.
  rewrite (mvp_indexed_dvb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  change (@NestedMvpIContainer.mvp_ex h0) with false. change (@NestedMvpIContainer.mvp_ex h1) with true.
  change (@NestedMvpIContainer.mvp_rx h1) with (@NestedMvpIContainer.mvp_rx h0).
  exact (mvp_indexed_dvb_mono _ _ _ _ (mvp_late_cve_on _ _ _) _ _ _ _).
Qed.

Lemma mvp_nested_cap_okb_ex rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_ex h) mvp_order_capb_ex mvp_indexed_capb_ex rest kn md). Qed.
End ExMonoEnv.

(** Run 47: the same for the seventeenth switch [mvp_rx] (the result-index
    check reads the late oracle, [mvp_indexed_dvb] of NestedMvpTarget.v).
    The copy-side checks do not read it (NestedMvpRxMono.v), the order
    check does not either, and the result-index check is the monotone one:
    at [mvp_rx = false] it is the run 46 text ([mvp_indexed_capb_r46_eq]),
    and the switch replaces the gate oracle by the late oracle, which
    extends it ([mvp_indexed_dvb_on]). *)
Section RxMonoEnv.
Context {ft : NestedMvpCompile.mvp_ftab} (h : NestedMvpIContainer.mvp_hxf).
Notation h0 := (NestedMvpIContainer.mvp_rx_set false h).
Notation h1 := (NestedMvpIContainer.mvp_rx_set true h).

Lemma mvp_order_capb_rx rest kn tg md :
  mvp_order_capb (orc := orc) (hxf := h1) rest kn tg md = mvp_order_capb (orc := orc) (hxf := h0) rest kn tg md.
Proof. rewrite (mvp_order_capb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). reflexivity. Qed.

Lemma mvp_indexed_capb_rx rest kn tg md :
  mvp_indexed_capb (orc := orc) (hxf := h0) rest kn tg md = true -> mvp_indexed_capb (orc := orc) (hxf := h1) rest kn tg md = true.
Proof.
  rewrite /mvp_indexed_capb.
  rewrite (mvp_indexed_dvb_kxr h1 h0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  change (@NestedMvpIContainer.mvp_rx h0) with false. change (@NestedMvpIContainer.mvp_rx h1) with true.
  change (@NestedMvpIContainer.mvp_ex h1) with (@NestedMvpIContainer.mvp_ex h0).
  exact (mvp_indexed_dvb_on _ _ (mvp_gate_cv_late_e _ _ _ _) _ _ _ _).
Qed.

Lemma mvp_nested_cap_okb_rx rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := h0) rest kn md = true -> mvp_nested_cap_okb (orc := orc) (hxf := h1) rest kn md = true.
Proof. exact (mvp_nested_cap_okb_hx h0 h1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (mvp_copy_capb_rx h) (fun r k t m e => eq_trans (mvp_order_capb_rx r k t m) e) mvp_indexed_capb_rx rest kn md). Qed.
End RxMonoEnv.

Section ArmsAt.
Context (hf : NestedMvpIContainer.mvp_hxf).

(** Run 50: the two pieces of the arm compute the shared record ONCE and
    hand it to the capture gate and to their per-key checks
    ([mvp_s2_keys_okb_sh], [mvp_tbl_fok_sh]: until run 49 these called
    [mvp_keys] and, for every key, [mvp_key_caps] again).  The texts are
    equal to the previous ones: [mvp_nested_cap_h_okb_eq],
    [mvp_nested_tbl_h_okb_eq]. *)
Definition mvp_nested_cap_h_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let sh := NestedMvpShare.mvp_share (hxf := hf) (ft := mvp_ft_nil) rest kn tg md in
  if mvp_nested_cap_okb_sh (orc := orc) (hxf := hf) rest kn md sh
  then mvp_s2_keys_okb_sh (orc := orc) (hxf := hf) rest tg sh else false.

Definition mvp_nested_tbl_h_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let sh := NestedMvpShare.mvp_share (hxf := hf) (ft := mvp_ft_of) rest kn tg md in
  if mvp_tbl_fok_sh (ft := mvp_ft_of) (hxf := hf) rest kn tg md sh
  then (if mvp_nested_cap_okb_sh (orc := orc) (hxf := hf) rest kn md sh
        then mvp_s2_keys_okb_sh (orc := orc) (hxf := hf) rest tg sh else false)
  else false.

Lemma mvp_nested_cap_h_okb_eq rest kn md : mvp_nested_cap_h_okb rest kn md =
  if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := hf) rest kn md
  then mvp_s2_keys_okb (orc := orc) (hxf := hf) rest kn (mvp_target_name rest kn) md else false.
Proof.
  rewrite /mvp_nested_cap_h_okb. cbv zeta.
  rewrite (mvp_s2_keys_okb_sh_eq (ft := mvp_ft_nil) (hxf := hf)). reflexivity.
Qed.

Lemma mvp_nested_tbl_h_okb_eq rest kn md : mvp_nested_tbl_h_okb rest kn md =
  if mvp_tbl_fok (ft := mvp_ft_of) (hxf := hf) rest (mvp_target_name rest kn) md kn
  then (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := hf) rest kn md
        then mvp_s2_keys_okb (orc := orc) (hxf := hf) rest kn (mvp_target_name rest kn) md else false)
  else false.
Proof.
  rewrite /mvp_nested_tbl_h_okb. cbv zeta.
  rewrite (mvp_s2_keys_okb_sh_eq (ft := mvp_ft_of) (hxf := hf)) (mvp_tbl_fok_sh_eq (ft := mvp_ft_of) (hxf := hf)).
  reflexivity.
Qed.

Lemma mvp_nested_cap_h_okbP rest kn md : mvp_nested_cap_h_okb rest kn md = true ->
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := hf) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := hf) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite mvp_nested_cap_h_okb_eq.
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := hf) rest kn md); [|discriminate].
  intros h. split; [reflexivity|exact h].
Qed.

Lemma mvp_nested_tbl_h_okbP rest kn md : mvp_nested_tbl_h_okb rest kn md = true ->
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := hf) rest (mvp_target_name rest kn) md kn = true /\
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := hf) rest kn md = true /\
  mvp_s2_keys_okb (orc := orc) (hxf := hf) rest kn (mvp_target_name rest kn) md = true.
Proof.
  rewrite mvp_nested_tbl_h_okb_eq.
  destruct (mvp_tbl_fok (ft := mvp_ft_of) (hxf := hf) rest (mvp_target_name rest kn) md kn); [|discriminate].
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := hf) rest kn md); [|discriminate].
  intros h. split; [reflexivity|split; [reflexivity|exact h]].
Qed.

Definition mvp_nested_h1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_cap_h_okb rest kn md then true
  else if is_nil ncs then false else mvp_nested_tbl_h_okb rest kn md.

Definition mvp_nested_h_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_nested_h1_okb rest kn md then true
  else if mvp_has_letb md then
    (if mvp_nocase_block kn md then
       match mvp_zeta_block kn md with
       | Some md' =>
         if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md'
         then mvp_nested_h1_okb rest kn md' else false
       | None => false
       end
     else false)
  else false.

Definition genv_h1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_h_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := hf) rest kn tg md)
      (mvp_caps_fn (hxf := hf) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := hf) rest kn tg md)
      (mvp_caps_fn (hxf := hf) rest kn tg md) #|md.(ind_bodies)|.

Definition genv_h_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_h1_okb rest kn md then genv_h1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_h1_step g rest kn md') kn md
       | None => g
       end.

Lemma nested_h_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hf} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_h_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_h_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_h_step. destruct (mvp_nested_h1_okb rest kn md) eqn:h1.
  - rewrite /genv_h1_step. destruct (mvp_nested_cap_h_okb rest kn md) eqn:hc.
    + have [hck hs2] := mvp_nested_cap_h_okbP rest kn md hc.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := hf)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := hf) _ _ _ _ eq_refl) hck).
    + move: h1. rewrite /mvp_nested_h1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_h_okbP rest kn md ht.
      exact (nested_tau_cons_checked_c (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := hf)
               univs Retroknowledge.empty rest kn md _ hs2 wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_h_okb h1.
    destruct (mvp_has_letb md); [|discriminate].
    destruct (mvp_nocase_block kn md) eqn:hnc; [|discriminate].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    destruct (mvp_closedb _ md') eqn:clo; [|discriminate]. move=> hk1. rewrite /genv_h1_step.
    destruct (mvp_nested_cap_h_okb rest kn md') eqn:hc.
    + have [hck hs2] := mvp_nested_cap_h_okbP rest kn md' hc.
      exact (nested_zeta_cons_checked_c mvp_ft_nil hf univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := hf) _ _ _ _ eq_refl) hck).
    + move: hk1. rewrite /mvp_nested_h1_okb hc. destruct (is_nil ncs); [discriminate|].
      move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_h_okbP rest kn md' ht.
      exact (nested_zeta_cons_checked_c mvp_ft_of hf univs Retroknowledge.empty rest kn md md' _ hs2
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.

Definition mvp_nested_g1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md with
  | Some mn =>
    if mn.(ind_bodies) == md.(ind_bodies) then false
    else if is_nil md.(ind_bodies) then false
    else if closedu_mindb md then
      (if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl mn) :: rest) Retroknowledge.empty)) mn
       then mvp_nested_h1_okb rest kn mn else false)
    else false
  | None => false
  end.

Definition mvp_nested_g_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if is_nil ncs then false
  else if mvp_has_letb md then
    (if mvp_nocase_block kn md then
       match mvp_zeta_block kn md with
       | Some mz =>
         if mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl mz) :: rest) Retroknowledge.empty)) mz
         then mvp_nested_g1_okb rest kn mz else false
       | None => false
       end
     else false)
  else mvp_nested_g1_okb rest kn md.

Definition genv_g1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  match mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md with
  | Some mn => genv_h1_step g rest kn mn
  | None => g
  end.

Definition genv_g_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_has_letb md then
    match mvp_zeta_block kn md with
    | Some mz => zeta_genv (genv_g1_step g rest kn mz) kn md
    | None => g
    end
  else genv_g1_step g rest kn md.

Lemma mvp_nested_h1_okb_novar rest kn md : mvp_nested_h1_okb rest kn md = true -> md.(ind_variance) = None.
Proof.
  rewrite /mvp_nested_h1_okb. destruct (mvp_nested_cap_h_okb rest kn md) eqn:hc.
  - intros _. have [hck _] := mvp_nested_cap_h_okbP rest kn md hc. exact (mvp_nested_cap_okb_novar _ _ _ hck).
  - destruct (is_nil ncs); [discriminate|].
    move=> ht. have [_ [hck _]] := mvp_nested_tbl_h_okbP rest kn md ht. exact (mvp_nested_cap_okb_novar _ _ _ hck).
Qed.

Lemma mvp_nested_g1_okb_novar rest kn md : mvp_nested_g1_okb rest kn md = true -> md.(ind_variance) = None.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|] eqn:hn; [|discriminate].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [discriminate|].
  destruct (is_nil md.(ind_bodies)); [discriminate|].
  destruct (closedu_mindb md); [|discriminate].
  destruct (mvp_closedb _ mn); [|discriminate]. move=> h1.
  destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [_ [_ hvar _ _ _]].
  exact (eq_trans (eq_sym hvar) (mvp_nested_h1_okb_novar _ _ _ h1)).
Qed.

Lemma genv_g1_step_agree g rest kn md : mvp_nested_g1_okb rest kn md = true ->
  genv_agree (fun c => negb (kn == c)) (genv_g1_step g rest kn md) g.
Proof.
  rewrite /mvp_nested_g1_okb /genv_g1_step.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|discriminate].
  intros _. rewrite /genv_h1_step. destruct (mvp_nested_cap_h_okb rest kn mn); exact (nested_tau_step_agree _ _ _ _ _ _).
Qed.

Lemma nested_g1_step {cf : checker_flags} {pc0 : PositivityCriterion} {pst0 : PositivityStable}
  univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hf} :
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest Retroknowledge.empty) ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  wf (positivity_criterion := pc0) (arities_env (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md).1 ->
  on_inductive (pc := pc0) (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  (forall i b, nth_error md.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md b) ->
  mvp_nested_g1_okb rest kn md = true ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_g1_step g rest kn md).
Proof.
  intros wfr hfresh IH hud wfa hon cli. rewrite /mvp_nested_g1_okb /genv_g1_step.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|] eqn:hn; [|discriminate].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [discriminate|].
  destruct (is_nil md.(ind_bodies)) eqn:hne; [discriminate|].
  destruct (closedu_mindb md) eqn:clu; [|discriminate].
  destruct (mvp_closedb _ mn) eqn:clo; [|discriminate]. move=> h1.
  have ne : md.(ind_bodies) <> [].
  { intros e. rewrite e in hne. discriminate hne. }
  rewrite /genv_h1_step. destruct (mvp_nested_cap_h_okb rest kn mn) eqn:hc.
  - have [hck hs2] := mvp_nested_cap_h_okbP rest kn mn hc.
    exact (nested_normg_cons_checked_c (pc0 := pc0) (pst0 := pst0) mvp_ft_nil hf
             univs Retroknowledge.empty rest kn md mn _ hs2 wfr hfresh IH hud wfa hon hn ne clu cli clo
             (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := hf) _ _ _ _ eq_refl) hck).
  - move: h1. rewrite /mvp_nested_h1_okb hc. destruct (is_nil ncs); [discriminate|].
    move=> ht. have [htbl [hck hs2]] := mvp_nested_tbl_h_okbP rest kn mn ht.
    exact (nested_normg_cons_checked_c (pc0 := pc0) (pst0 := pst0) mvp_ft_of hf
             univs Retroknowledge.empty rest kn md mn _ hs2 wfr hfresh IH hud wfa hon hn ne clu cli clo htbl hck).
Qed.

Lemma nested_g_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hf} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_g_okb rest kn md = true ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_g_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have clm : forall i b, nth_error md.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md b.
  { intros i b hi.
    eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs Retroknowledge.empty kn md rest wfr hfresh IH hud hon i b hi)].
    intros c h. exact h. }
  rewrite /mvp_nested_g_okb /genv_g_step. destruct (is_nil ncs); [discriminate|].
  destruct (mvp_has_letb md).
  - destruct (mvp_nocase_block kn md) eqn:hnc; [|discriminate].
    destruct (mvp_zeta_block kn md) as [mz|] eqn:hz; [|discriminate].
    destruct (mvp_closedb _ mz) eqn:clz; [|discriminate]. move=> he.
    have huni := zt_univs _ _ _ hz.
    have oiz := mvp_zeta_on_inductive (gcc := structural_guard_checker_correct) kn
                  (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) md mz
                  (wf_arities_env hu hrest hfresh hud hon) hon hz.
    have hudz : on_udecl univs mz.(ind_universes) by rw huni.
    have wfaz : wf (positivity_criterion := mvp_triv_pc)
                  (arities_env (mk_global_env univs rest Retroknowledge.empty, mz.(ind_universes)) kn mz).1.
    { rewrite /arities_env (mvp_zeta_arities _ _ _ hz).
      exact (wf_production_transfer mvp_triv_accepts _ (wf_arities_env hu hrest hfresh hud hon)). }
    have modz : realized_env_model (mk_global_env univs ((kn, InductiveDecl mz) :: rest) Retroknowledge.empty) (genv_g1_step g rest kn mz).
    { apply (nested_g1_step (pc0 := mvp_triv_pc) (pst0 := mvp_triv_pst) (hup := hup) univs rest kn mz g wfr hfresh IH hudz wfaz);
        [rw huni; exact oiz| |exact he].
      intros i b hi. exact (mvp_closedb_spec _ mz i b clz hi). }
    have hnov : md.(ind_variance) = None.
    { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [e6 _]]]]]]. rw -e6.
      exact (mvp_nested_g1_okb_novar _ _ _ he). }
    exact (zb_env_model_cons univs Retroknowledge.empty rest kn md mz _ _ hfresh IH modz
             (genv_g1_step_agree _ _ _ _ he) hud hz hnc hnov clm).
  - move=> he.
    exact (nested_g1_step (pc0 := pcuic_positivity_criterion)
             (pst0 := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct)) (hup := hup) univs rest kn md g wfr hfresh IH hud
             (wf_arities_env hu hrest hfresh hud hon) hon clm he).
Qed.

End ArmsAt.

(** At [mvp_hkcusxwn_on] the generic arms are the run 33 and run 34 arms. *)
Lemma mvp_nested_h1_okb_a1 rest kn md :
  mvp_nested_h1_okb NestedMvpIContainer.mvp_hkcusxwn_on rest kn md = mvp_nested_a1_okb rest kn md.
Proof. rewrite /mvp_nested_h1_okb mvp_nested_cap_h_okb_eq mvp_nested_tbl_h_okb_eq. reflexivity. Qed.

Lemma mvp_nested_h_okb_a rest kn md :
  mvp_nested_h_okb NestedMvpIContainer.mvp_hkcusxwn_on rest kn md = mvp_nested_a_okb rest kn md.
Proof.
  rewrite /mvp_nested_h_okb /mvp_nested_a_okb mvp_nested_h1_okb_a1.
  destruct (mvp_nested_a1_okb rest kn md); [reflexivity|].
  destruct (mvp_has_letb md); [|reflexivity]. destruct (mvp_nocase_block kn md); [|reflexivity].
  destruct (mvp_zeta_block kn md) as [md'|]; [|reflexivity]. rewrite mvp_nested_h1_okb_a1. reflexivity.
Qed.

Lemma mvp_nested_g1_okb_e1 rest kn md :
  mvp_nested_g1_okb NestedMvpIContainer.mvp_hkcusxwn_on rest kn md = mvp_nested_e1_okb rest kn md.
Proof.
  rewrite /mvp_nested_g1_okb /mvp_nested_e1_okb.
  destruct (mvp_norm_block_g _ _ _ _ _) as [mn|]; [|reflexivity]. rewrite mvp_nested_h1_okb_a1. reflexivity.
Qed.

Lemma mvp_nested_g_okb_e rest kn md :
  mvp_nested_g_okb NestedMvpIContainer.mvp_hkcusxwn_on rest kn md = mvp_nested_e_okb rest kn md.
Proof.
  rewrite /mvp_nested_g_okb /mvp_nested_e_okb.
  destruct (is_nil ncs); [reflexivity|]. rewrite mvp_nested_g1_okb_e1.
  destruct (mvp_has_letb md); [|reflexivity]. destruct (mvp_nocase_block kn md); [|reflexivity].
  destruct (mvp_zeta_block kn md) as [mz|]; [|reflexivity]. rewrite mvp_nested_g1_okb_e1. reflexivity.
Qed.

(** Monotonicity of the arms in the eighth switch. *)
Lemma mvp_nested_h1_okb_ox h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_ox_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_ox_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_ox h) !(mvp_tbl_fok_ox h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_ox_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_ox h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_ox_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_ox h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_ox_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_ox h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_ox_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_ox h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_ox_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_ox_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_ox_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_ox h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_ox_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_ox h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_ox h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_ox_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_ox_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_ox h _ _ _).
Qed.

Lemma mvp_nested_g_okb_ox h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_ox_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_ox_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_ox h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_ox h _ _ _).
Qed.

(** The run 33 and run 34 arms imply the arms at [mvp_hkcusxwno_on]. *)
Lemma mvp_nested_h_okb_of_a rest kn md : mvp_nested_a_okb rest kn md = true ->
  mvp_nested_h_okb NestedMvpIContainer.mvp_hkcusxwno_on rest kn md = true.
Proof. rewrite -mvp_nested_h_okb_a. exact (mvp_nested_h_okb_ox NestedMvpIContainer.mvp_hkcusxwn_on rest kn md). Qed.

Lemma mvp_nested_g_okb_of_e rest kn md : mvp_nested_e_okb rest kn md = true ->
  mvp_nested_g_okb NestedMvpIContainer.mvp_hkcusxwno_on rest kn md = true.
Proof. rewrite -mvp_nested_g_okb_e. exact (mvp_nested_g_okb_ox NestedMvpIContainer.mvp_hkcusxwn_on rest kn md). Qed.

(** Monotonicity of the arms in the ninth switch (run 36). *)
Lemma mvp_nested_h1_okb_px h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_px_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_px_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_px h) !(mvp_tbl_fok_px h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_px_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_px h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_px_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_px h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_px_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_px h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_px_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_px h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_px_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_px_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_px_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_px h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_px_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_px h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_px h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_px_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_px_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_px h _ _ _).
Qed.

Lemma mvp_nested_g_okb_px h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_px_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_px_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_px h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_px h _ _ _).
Qed.

(** Run 36: the arms at [mvp_hkcusxwno_on] imply the arms at
    [mvp_hkcusxwnop_on] (whatever the value of [use_sprop]). *)
Lemma mvp_nested_h_okb_of_o {cf : checker_flags} rest kn md :
  mvp_nested_h_okb NestedMvpIContainer.mvp_hkcusxwno_on rest kn md = true ->
  mvp_nested_h_okb NestedMvpIContainer.mvp_hkcusxwnop_on rest kn md = true.
Proof.
  rewrite /NestedMvpIContainer.mvp_hkcusxwnop_on. destruct (negb use_sprop).
  - exact (mvp_nested_h_okb_px NestedMvpIContainer.mvp_hkcusxwno_on rest kn md).
  - exact id.
Qed.

Lemma mvp_nested_g_okb_of_q {cf : checker_flags} rest kn md :
  mvp_nested_g_okb NestedMvpIContainer.mvp_hkcusxwno_on rest kn md = true ->
  mvp_nested_g_okb NestedMvpIContainer.mvp_hkcusxwnop_on rest kn md = true.
Proof.
  rewrite /NestedMvpIContainer.mvp_hkcusxwnop_on. destruct (negb use_sprop).
  - exact (mvp_nested_g_okb_px NestedMvpIContainer.mvp_hkcusxwno_on rest kn md).
  - exact id.
Qed.

(** Monotonicity of the arms in the thirteenth switch [mvp_tx] (run 44, item 1). *)
Lemma mvp_nested_h1_okb_tx h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_tx_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_tx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_tx h) !(mvp_tbl_fok_tx h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_tx_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_tx h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_tx_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_tx h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_tx_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_tx h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_tx_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_tx h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_tx_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_tx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_tx_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_tx h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_tx_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_tx h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_tx h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_tx_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_tx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_tx h _ _ _).
Qed.

Lemma mvp_nested_g_okb_tx h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_tx_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_tx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_tx h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_tx h _ _ _).
Qed.

(** Monotonicity of the arms in the fourteenth switch [mvp_bx] (run 44, item 2). *)
Lemma mvp_nested_h1_okb_bx h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_bx_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_bx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_bx h) !(mvp_tbl_fok_bx h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_bx_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_bx h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_bx_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_bx h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_bx_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_bx h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_bx_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_bx h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_bx_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_bx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_bx_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_bx h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_bx_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_bx h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_bx h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_bx_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_bx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_bx h _ _ _).
Qed.

Lemma mvp_nested_g_okb_bx h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_bx_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_bx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_bx h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_bx h _ _ _).
Qed.

(** Monotonicity of the arms in the nineteenth switch [mvp_yx] (run 53, fix 1). *)
Lemma mvp_nested_h1_okb_yx h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_yx_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_yx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_yx h) !(mvp_tbl_fok_yx h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_yx_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_yx h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_yx_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_yx h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_yx_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_yx h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_yx_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_yx h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_yx_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_yx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_yx_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_yx h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_yx_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_yx h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_yx h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_yx_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_yx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_yx h _ _ _).
Qed.

Lemma mvp_nested_g_okb_yx h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_yx_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_yx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_yx h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_yx h _ _ _).
Qed.

(** Monotonicity of the arms in the twentieth switch [mvp_ax] (run 55). *)
Lemma mvp_nested_h1_okb_ax h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_ax_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_ax_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_ax h) !(mvp_tbl_fok_ax h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_ax_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_ax h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_ax_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_ax h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_ax_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_ax h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_ax_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_ax h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_ax_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_ax_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_ax_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_ax h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_ax_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_ax h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_ax h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_ax_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_ax_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_ax h _ _ _).
Qed.

Lemma mvp_nested_g_okb_ax h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_ax_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_ax_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_ax h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_ax h _ _ _).
Qed.

(** Monotonicity of the arms in the twenty-first switch [mvp_fx] (run 58). *)
Lemma mvp_nested_h1_okb_fx h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_fx_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_fx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_fx h) !(mvp_tbl_fok_fx h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_fx_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_fx h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_fx_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_fx h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_fx_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_fx h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_fx_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_fx h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_fx_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_fx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_fx_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_fx h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_fx_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_fx h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_fx h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_fx_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_fx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_fx h _ _ _).
Qed.

Lemma mvp_nested_g_okb_fx h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_fx_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_fx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_fx h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_fx h _ _ _).
Qed.

(** Monotonicity of the arms in the fifteenth switch [mvp_dx] (run 45, D2). *)
Lemma mvp_nested_h1_okb_dx h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_dx_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_dx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_dx h) !(mvp_tbl_fok_dx h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_dx_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_dx h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_dx_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_dx h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_dx_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_dx h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_dx_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_dx h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_dx_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_dx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_dx_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_dx h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_dx_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_dx h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_dx h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_dx_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_dx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_dx h _ _ _).
Qed.

Lemma mvp_nested_g_okb_dx h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_dx_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_dx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_dx h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_dx h _ _ _).
Qed.

(** Monotonicity of the arms in the sixteenth switch [mvp_ex] (run 46). *)
Lemma mvp_nested_h1_okb_ex h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_ex_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_ex_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_ex h) !(mvp_tbl_fok_ex h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_ex_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_ex h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_ex_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_ex h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_ex_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_ex h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_ex_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_ex h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_ex_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_ex_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_ex_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_ex h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_ex_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_ex h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_ex h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_ex_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_ex_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_ex h _ _ _).
Qed.

Lemma mvp_nested_g_okb_ex h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_ex_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_ex_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_ex h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_ex h _ _ _).
Qed.

(** Monotonicity of the arms in the sixteenth switch [mvp_rx] (run 46). *)
Lemma mvp_nested_h1_okb_rx h rest kn md :
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_rx_set false h) rest kn md = true ->
  mvp_nested_h1_okb (NestedMvpIContainer.mvp_rx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h1_okb !mvp_nested_cap_h_okb_eq !mvp_nested_tbl_h_okb_eq.
  rewrite !(mvp_s2_keys_okb_rx h) !(mvp_tbl_fok_rx h).
  destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_rx_set false h) rest kn md) eqn:c0.
  - rewrite (mvp_nested_cap_okb_rx h _ _ _ c0).
    destruct (mvp_s2_keys_okb _ _ _ _); [reflexivity|].
    destruct (is_nil ncs); [exact id|].
    destruct (mvp_tbl_fok _ _ _ _); [|exact id].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_rx_set false h) rest kn md) eqn:c1; [|discriminate].
    rewrite (mvp_nested_cap_okb_rx h _ _ _ c1). exact id.
  - destruct (is_nil ncs) eqn:en; [discriminate|].
    destruct (mvp_tbl_fok _ _ _ _) eqn:et; [|discriminate].
    destruct (mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_rx_set false h) rest kn md) eqn:c1; [|discriminate].
    intros hs. rewrite (mvp_nested_cap_okb_rx h _ _ _ c1) hs.
    destruct (if mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_rx_set true h) rest kn md then _ else _); reflexivity.
Qed.

Lemma mvp_nested_h_okb_rx h rest kn md :
  mvp_nested_h_okb (NestedMvpIContainer.mvp_rx_set false h) rest kn md = true ->
  mvp_nested_h_okb (NestedMvpIContainer.mvp_rx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_h_okb.
  destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_rx_set false h) rest kn md) eqn:h1.
  - rewrite (mvp_nested_h1_okb_rx h _ _ _ h1). reflexivity.
  - destruct (mvp_nested_h1_okb (NestedMvpIContainer.mvp_rx_set true h) rest kn md); [reflexivity|].
    destruct (mvp_has_letb md); [|exact id].
    destruct (mvp_nocase_block kn md); [|exact id].
    destruct (mvp_zeta_block kn md) as [md'|]; [|exact id].
    destruct (mvp_closedb _ md'); [|exact id]. exact (mvp_nested_h1_okb_rx h _ _ _).
Qed.

Lemma mvp_nested_g1_okb_rx h rest kn md :
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_rx_set false h) rest kn md = true ->
  mvp_nested_g1_okb (NestedMvpIContainer.mvp_rx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g1_okb.
  destruct (mvp_norm_block_g mvp_nfl_on (mvp_norm_lk rest kn md) ncs kn md) as [mn|]; [|exact id].
  destruct (mn.(ind_bodies) == md.(ind_bodies)); [exact id|].
  destruct (is_nil md.(ind_bodies)); [exact id|].
  destruct (closedu_mindb md); [|exact id].
  destruct (mvp_closedb _ mn); [|exact id]. exact (mvp_nested_h1_okb_rx h _ _ _).
Qed.

Lemma mvp_nested_g_okb_rx h rest kn md :
  mvp_nested_g_okb (NestedMvpIContainer.mvp_rx_set false h) rest kn md = true ->
  mvp_nested_g_okb (NestedMvpIContainer.mvp_rx_set true h) rest kn md = true.
Proof.
  rewrite /mvp_nested_g_okb. destruct (is_nil ncs); [exact id|].
  destruct (mvp_has_letb md); [|exact (mvp_nested_g1_okb_rx h _ _ _)].
  destruct (mvp_nocase_block kn md); [|exact id].
  destruct (mvp_zeta_block kn md) as [mz|]; [|exact id].
  destruct (mvp_closedb _ mz); [|exact id]. exact (mvp_nested_g1_okb_rx h _ _ _).
Qed.

(** Run 23: the six run 22 alternatives at a block, and their
    interpretation (the block case of [genv_checked_n_r22]). *)
Definition mvp_block_okb_n_r22 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
  mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md ||
  mvp_nested_zeta_okb rest kn md || mvp_nested_k_okb rest kn md.

(* run 31: the run 30 text of [mvp_block_okb_n_r22] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_block_okb_n_r22_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_block_okb_n_r15_r30 rest kn md || mvp_nested_tbl_okb_r30 rest kn md ||
  mvp_nested_cap_x_okb_r30 rest kn md || mvp_nested_tbl_x_okb_r30 rest kn md ||
  mvp_nested_zeta_okb_r30 rest kn md || mvp_nested_k_okb_r30 rest kn md.

Lemma mvp_block_okb_n_r22_r30_eq rest kn md : mvp_block_okb_n_r22 rest kn md = mvp_block_okb_n_r22_r30 rest kn md.
Proof. rewrite /mvp_block_okb_n_r22 /mvp_block_okb_n_r22_r30 ?mvp_nested_tbl_okb_r30_eq ?mvp_block_okb_n_r15_r30_eq ?mvp_nested_cap_x_okb_r30_eq ?mvp_nested_tbl_x_okb_r30_eq ?mvp_nested_zeta_okb_r30_eq ?mvp_nested_k_okb_r30_eq. reflexivity. Qed.

Definition genv_block_n_r22 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
  else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
  else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
  else if mvp_nested_tbl_x_okb rest kn md then genv_tbl_step g rest kn md
  else if mvp_nested_zeta_okb rest kn md then genv_zeta_step g rest kn md
  else genv_k_step g rest kn md.

(* run 31: the run 30 text of [genv_block_n_r22] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_block_n_r22_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_block_okb_n_r15_r30 rest kn md then genv_block_n_r15_r30 g rest kn md
  else if mvp_nested_tbl_okb_r30 rest kn md then genv_tbl_step g rest kn md
  else if mvp_nested_cap_x_okb_r30 rest kn md then genv_block_step g rest kn md
  else if mvp_nested_tbl_x_okb_r30 rest kn md then genv_tbl_step g rest kn md
  else if mvp_nested_zeta_okb_r30 rest kn md then genv_zeta_step_r30 g rest kn md
  else genv_k_step_r30 g rest kn md.

Lemma genv_block_n_r22_r30_eq g rest kn md : genv_block_n_r22 g rest kn md = genv_block_n_r22_r30 g rest kn md.
Proof. rewrite /genv_block_n_r22 /genv_block_n_r22_r30 ?mvp_nested_tbl_okb_r30_eq ?mvp_block_okb_n_r15_r30_eq ?genv_block_n_r15_r30_eq ?mvp_nested_cap_x_okb_r30_eq ?mvp_nested_tbl_x_okb_r30_eq ?mvp_nested_zeta_okb_r30_eq ?genv_zeta_step_r30_eq ?genv_k_step_r30_eq. reflexivity. Qed.

(** Run 38: move a step goal from [mvp_hx_off] to [mvp_hx_on] by rewriting
    ([mvp_compile_kx], [mvp_caps_fn_kx]) instead of by conversion between the
    two flag records. *)
Ltac mvp_goal_hx_on :=
  try rewrite /genv_tbl_step; try rewrite /genv_norm_step;
  rewrite ?(mvp_compile_kx NestedMvpIContainer.mvp_hx_off NestedMvpIContainer.mvp_hx_on _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    ?(mvp_caps_fn_kx NestedMvpIContainer.mvp_hx_off NestedMvpIContainer.mvp_hx_on _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).

(** Run 23: the block case of [nested_env_model_n_r22], as a lemma. *)
Lemma nested_block_n_r22 {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_block_okb_n_r22 rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_block_n_r22 g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hblk. rewrite /genv_block_n_r22. rewrite /mvp_block_okb_n_r22 in hblk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  destruct (mvp_block_okb_n_r15 rest kn md) eqn:hr.
  + exact (nested_block_n_r15 univs rest kn md _ hu hrest wfr hfresh IH hud hon hr).
  + cbn in hblk. destruct (mvp_nested_tbl_okb rest kn md) eqn:ht.
    * move: ht. rw /mvp_nested_tbl_okb. move=> /andP [htbl hck].
      exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (ft := mvp_ft_of) (hup := hup)
               univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon htbl hck).
    * cbn in hblk. destruct (mvp_nested_cap_x_okb rest kn md) eqn:hc.
      { exact (nested_block_step_cap NestedMvpIContainer.mvp_hx_on univs rest kn md _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl wfr hfresh IH hud hon hc). }
      cbn in hblk. destruct (mvp_nested_tbl_x_okb rest kn md) eqn:htx.
      { move: htx. rw /mvp_nested_tbl_x_okb. move=> /andP [htbl hck].
        mvp_goal_hx_on.
        exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hx_on)
                 univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon htbl hck). }
      cbn in hblk. destruct (mvp_nested_zeta_okb rest kn md) eqn:hze; cycle 1.
      { cbn in hblk. exact (nested_k_step univs rest kn md _ hu hrest hfresh IH hud hon hblk). }
      move: hze. rw /mvp_nested_zeta_okb /genv_zeta_step.
      move=> /andP [/andP [_ hnc] hz'].
      destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
      move/andP: hz' => [clo hck].
      destruct (mvp_nested_cap_x_okb rest kn md') eqn:hcx.
      { mvp_goal_hx_on.
        exact (nested_zeta_cons_checked mvp_ft_nil NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
                 hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hx_on) _ _ _ _ eq_refl) hcx). }
      cbn in hck. destruct (mvp_nested_tbl_okb rest kn md') eqn:ht'.
      { move/andP: ht' => [htbl hc2].
        exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_off univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
                 hu hrest hfresh IH hud hon hz hnc clo htbl hc2). }
      cbn in hck. move/andP: hck => [htbl hc2].
      mvp_goal_hx_on.
      exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
               hu hrest hfresh IH hud hon hz hnc clo htbl hc2).
Qed.

Theorem nested_env_model_n_r22 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r22 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r22 decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn [mvp_env_okb_n_r22 genv_checked_n_r22 snoc] in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (mvp_block_okb_n_r15 rest kn md) eqn:hr.
    + exact (nested_block_n_r15 univs rest kn md _ hu hrest wfr hfresh IH hud hon hr).
    + cbn in hblk. destruct (mvp_nested_tbl_okb rest kn md) eqn:ht.
      * move: ht. rw /mvp_nested_tbl_okb. move=> /andP [htbl hck].
        exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (ft := mvp_ft_of) (hup := hup)
                 univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon htbl hck).
      * cbn in hblk. destruct (mvp_nested_cap_x_okb rest kn md) eqn:hc.
        { exact (nested_block_step_cap NestedMvpIContainer.mvp_hx_on univs rest kn md _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl wfr hfresh IH hud hon hc). }
        cbn in hblk. destruct (mvp_nested_tbl_x_okb rest kn md) eqn:htx.
        { move: htx. rw /mvp_nested_tbl_x_okb. move=> /andP [htbl hck].
          mvp_goal_hx_on.
          exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hx_on)
                   univs Retroknowledge.empty rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon htbl hck). }
        cbn in hblk. destruct (mvp_nested_zeta_okb rest kn md) eqn:hze; cycle 1.
        { cbn in hblk. exact (nested_k_step univs rest kn md _ hu hrest hfresh IH hud hon hblk). }
        move: hze. rw /mvp_nested_zeta_okb /genv_zeta_step.
        move=> /andP [/andP [_ hnc] hz'].
        destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
        move/andP: hz' => [clo hck].
        destruct (mvp_nested_cap_x_okb rest kn md') eqn:hcx.
        { mvp_goal_hx_on.
          exact (nested_zeta_cons_checked mvp_ft_nil NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
                   hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hx_on) _ _ _ _ eq_refl) hcx). }
        cbn in hck. destruct (mvp_nested_tbl_okb rest kn md') eqn:ht'.
        { move/andP: ht' => [htbl hc2].
          exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_off univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
                   hu hrest hfresh IH hud hon hz hnc clo htbl hc2). }
        cbn in hck. move/andP: hck => [htbl hc2].
        mvp_goal_hx_on.
        exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl eq_refl
                 hu hrest hfresh IH hud hon hz hnc clo htbl hc2).
Qed.

(** Run 17: the run 16 statement, kept by name (same interpretation). *)
Theorem nested_env_model_n_r22_r16 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r16 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r22 decls).
Proof.
  intros e hu hd haf hok. exact (nested_env_model_n_r22 (hup := hup) univs retro decls e hu hd haf (mvp_env_okb_n_r22_of_r16 _ hok)).
Qed.

End Normalizing.

(** * Run 23: the [conv_up_Ind] arm

    The open key argument arm of run 21 ([mvp_nested_k_okb]) run at the
    oracle [mvp_orc_fas orc]: the same lift oracle and table, with the
    conversion case [mvp_cv_upind] (FAS rule [conv_up_Ind]) on.  Added last:
    a block any run 22 alternative accepts keeps its run 22 model. *)
Section NormalizingR23.
Context {orc : NestedMvpInfer.mvp_orc} (ncs : list (term × mvp_nc)).

Definition mvp_nested_f_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_k_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

(* run 31: the run 30 text of [mvp_nested_f_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_f_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_k_okb_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

Lemma mvp_nested_f_okb_r30_eq rest kn md : mvp_nested_f_okb rest kn md = mvp_nested_f_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_f_okb /mvp_nested_f_okb_r30 ?mvp_nested_k_okb_r30_eq. reflexivity. Qed.

Definition genv_f_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_k_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

(* run 31: the run 30 text of [genv_f_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_f_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_k_step_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

Lemma genv_f_step_r30_eq g rest kn md : genv_f_step g rest kn md = genv_f_step_r30 g rest kn md.
Proof. rewrite /genv_f_step /genv_f_step_r30 ?genv_k_step_r30_eq. reflexivity. Qed.

(** Run 27 (C3): the run 27 arm at the same oracle, added last. *)
Definition mvp_nested_fc_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_c_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

(* run 31: the run 30 text of [mvp_nested_fc_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_fc_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_c_okb_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

Lemma mvp_nested_fc_okb_r30_eq rest kn md : mvp_nested_fc_okb rest kn md = mvp_nested_fc_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_fc_okb /mvp_nested_fc_okb_r30 ?mvp_nested_c_okb_r30_eq. reflexivity. Qed.

Definition genv_fc_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_c_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

(* run 31: the run 30 text of [genv_fc_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_fc_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_c_step_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

Lemma genv_fc_step_r30_eq g rest kn md : genv_fc_step g rest kn md = genv_fc_step_r30 g rest kn md.
Proof. rewrite /genv_fc_step /genv_fc_step_r30 ?genv_c_step_r30_eq. reflexivity. Qed.

(** Run 29 (S2/S3): the run 29 arm at the same oracle, added last. *)
Definition mvp_nested_fu_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_u_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

(* run 31: the run 30 text of [mvp_nested_fu_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_fu_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_u_okb_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

Lemma mvp_nested_fu_okb_r30_eq rest kn md : mvp_nested_fu_okb rest kn md = mvp_nested_fu_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_fu_okb /mvp_nested_fu_okb_r30 ?mvp_nested_u_okb_r30_eq. reflexivity. Qed.

Definition genv_fu_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_u_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

(* run 31: the run 30 text of [genv_fu_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_fu_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_u_step_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

Lemma genv_fu_step_r30_eq g rest kn md : genv_fu_step g rest kn md = genv_fu_step_r30 g rest kn md.
Proof. rewrite /genv_fu_step /genv_fu_step_r30 ?genv_u_step_r30_eq. reflexivity. Qed.

(** Run 30 (S2): the run 30 arm at the same oracle, added last, behind the
    syntactic pretest [mvp_s2_preb] (with a non-empty table the arm is always
    tried: the certificates may unfold constants). *)
Definition mvp_nested_fs_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_s_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md else false.

(* run 31: the run 30 text of [mvp_nested_fs_okb] (over [mvp_nested_cap_okb_r30]) *)
Definition mvp_nested_fs_okb_r30 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_s_okb_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md else false.

Lemma mvp_nested_fs_okb_r30_eq rest kn md : mvp_nested_fs_okb rest kn md = mvp_nested_fs_okb_r30 rest kn md.
Proof. rewrite /mvp_nested_fs_okb /mvp_nested_fs_okb_r30 ?mvp_nested_s_okb_r30_eq. reflexivity. Qed.

Lemma mvp_nested_fs_okb_s rest kn md : mvp_nested_fs_okb rest kn md = true ->
  mvp_nested_s_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md = true.
Proof. rewrite /mvp_nested_fs_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fs_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_s_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

(* run 31: the run 30 text of [genv_fs_step] (over [mvp_nested_cap_okb_r30]) *)
Definition genv_fs_step_r30 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_s_step_r30 (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

Lemma genv_fs_step_r30_eq g rest kn md : genv_fs_step g rest kn md = genv_fs_step_r30 g rest kn md.
Proof. rewrite /genv_fs_step /genv_fs_step_r30 ?genv_s_step_r30_eq. reflexivity. Qed.

(** Run 32 (D4, N4, N1): the run 32 arm at the same oracle, added last,
    behind the same syntactic pretest as the run 30 arm. *)
Definition mvp_nested_fw_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_w_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md else false.

Lemma mvp_nested_fw_okb_w rest kn md : mvp_nested_fw_okb rest kn md = true ->
  mvp_nested_w_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md = true.
Proof. rewrite /mvp_nested_fw_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fw_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_w_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

(** Run 33: the run 33 arm at the same oracle, added last, behind the same
    syntactic pretest as the run 30 and run 32 arms. *)
Definition mvp_nested_fa_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_a_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md else false.

Lemma mvp_nested_fa_okb_a rest kn md : mvp_nested_fa_okb rest kn md = true ->
  mvp_nested_a_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md = true.
Proof. rewrite /mvp_nested_fa_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fa_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_a_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

(** Run 34: the run 34 arm at the same oracle, added last.  It refuses at
    once on an empty certificate table (its own first test). *)
Definition mvp_nested_fe_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_e_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

Definition genv_fe_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_e_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

(** Run 35: the run 33 and run 34 arms at [mvp_hkcusxwno_on] (S2 leaf with
    index arguments), at the same oracle; the first behind the syntactic
    pretest of the run 30/32/33 arms.  They accept every block the run 33
    and run 34 arms accept ([mvp_nested_fo_okb_of_fa],
    [mvp_nested_fq_okb_of_fe]), so the gate evaluates them instead. *)
Definition mvp_nested_fo_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwno_on rest kn md else false.

Lemma mvp_nested_fo_okb_h rest kn md : mvp_nested_fo_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwno_on rest kn md = true.
Proof. rewrite /mvp_nested_fo_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Lemma mvp_nested_fo_okb_of_fa rest kn md : mvp_nested_fa_okb rest kn md = true -> mvp_nested_fo_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fa_okb /mvp_nested_fo_okb. destruct (if is_nil ncs then _ else _); [|discriminate].
  exact (mvp_nested_h_okb_of_a (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md).
Qed.

Definition genv_fo_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwno_on g rest kn md.

Definition mvp_nested_fq_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwno_on rest kn md.

Lemma mvp_nested_fq_okb_of_fe rest kn md : mvp_nested_fe_okb rest kn md = true -> mvp_nested_fq_okb rest kn md = true.
Proof. exact (mvp_nested_g_okb_of_e (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md). Qed.

Definition genv_fq_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwno_on g rest kn md.

(** The run 25 gate and interpretation (two alternatives), frozen by name. *)
Fixpoint mvp_env_okb_n_r25 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r25 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md) && mvp_env_okb_n_r25 rest
  end.

Fixpoint genv_checked_n_r25 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r25 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r25 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else genv_f_step g rest kn md
  end.

(** The run 27 gate and interpretation (three alternatives), frozen by name
    (run 29). *)
Fixpoint mvp_env_okb_n_r27 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r27 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md) && mvp_env_okb_n_r27 rest
  end.

Fixpoint genv_checked_n_r27 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r27 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r27 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else genv_fc_step g rest kn md
  end.

(** The run 29 gate and interpretation (four alternatives), frozen by name
    (run 30): a third alternative, the run 27 C3 arm, and (run 29) a
    fourth, the S2/S3 arm at [mvp_hkcux_on] (each tested after the previous
    ones, so a block of an earlier gate keeps its earlier model).  The
    fourth alternative sits under an explicit [if] (not [orb]) so that the
    call-by-value [vm_compute] evaluates it only when the first three
    refuse: gate-evaluation times of earlier blocks are unchanged. *)
Fixpoint mvp_env_okb_n_r29 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r29 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else mvp_nested_fu_okb rest kn md) && mvp_env_okb_n_r29 rest
  end.

Fixpoint genv_checked_n_r29 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r29 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r29 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else genv_fu_step g rest kn md
  end.

(** The run 31 gate and interpretation (five alternatives), frozen by name
    (run 32).  The run 30 gate: the run 29 gate with a fifth alternative, the S2 arm
    at [mvp_hkcusx_on], tested after the four previous ones under explicit
    [if]s (call-by-value [vm_compute]: it is evaluated only when they all
    refuse), so a block of an earlier gate keeps its earlier model and its
    gate-evaluation time. *)
Fixpoint mvp_env_okb_n_r31 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r31 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true else mvp_nested_fs_okb rest kn md) && mvp_env_okb_n_r31 rest
  end.

(** Run 31 (D3): the run 30 gate, frozen.  [mvp_env_okb_n_r30] is the text
    of [mvp_env_okb_n_r31] over the capture gate of run 30
    ([mvp_nested_cap_okb_r30], which compiles the block at every textual
    call); every [_r30] definition above is the literal text of the
    definition it follows, with the gate constants replaced by their [_r30]
    twins.  The run 31 gate is the same boolean on every input:
    [mvp_env_okb_n_r31_r30_eq]. *)
Fixpoint mvp_env_okb_n_r30 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r30 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22_r30 (orc := orc) ncs rest kn md || mvp_nested_f_okb_r30 rest kn md || mvp_nested_fc_okb_r30 rest kn md
     then true else if mvp_nested_fu_okb_r30 rest kn md then true else mvp_nested_fs_okb_r30 rest kn md) && mvp_env_okb_n_r30 rest
  end.

Lemma mvp_env_okb_n_r31_r30_eq decls : mvp_env_okb_n_r31 decls = mvp_env_okb_n_r30 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r31 mvp_env_okb_n_r30]; [reflexivity|exact IH|].
  rewrite IH ?mvp_block_okb_n_r22_r30_eq ?mvp_nested_f_okb_r30_eq ?mvp_nested_fc_okb_r30_eq ?mvp_nested_fu_okb_r30_eq ?mvp_nested_fs_okb_r30_eq. reflexivity.
Qed.

Fixpoint genv_checked_n_r31 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r31 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r31 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else genv_fs_step g rest kn md
  end.

(** Run 31: the generated environment of the run 30 gate, frozen, and the
    same value unconditionally ([genv_checked_n_r31_r30_eq]). *)
Fixpoint genv_checked_n_r30 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r30 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r30 rest in
    if mvp_block_okb_n_r22_r30 (orc := orc) ncs rest kn md then genv_block_n_r22_r30 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb_r30 rest kn md then genv_f_step_r30 g rest kn md
    else if mvp_nested_fc_okb_r30 rest kn md then genv_fc_step_r30 g rest kn md
    else if mvp_nested_fu_okb_r30 rest kn md then genv_fu_step_r30 g rest kn md
    else genv_fs_step_r30 g rest kn md
  end.

Lemma genv_checked_n_r31_r30_eq decls : genv_checked_n_r31 decls = genv_checked_n_r30 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [genv_checked_n_r31 genv_checked_n_r30]; [reflexivity|rewrite IH; reflexivity|].
  rewrite IH ?mvp_block_okb_n_r22_r30_eq ?genv_block_n_r22_r30_eq ?mvp_nested_f_okb_r30_eq ?genv_f_step_r30_eq ?mvp_nested_fc_okb_r30_eq ?genv_fc_step_r30_eq ?mvp_nested_fu_okb_r30_eq ?genv_fu_step_r30_eq ?genv_fs_step_r30_eq. reflexivity.
Qed.

(** The run 32 gate and interpretation (six alternatives), frozen by name
    (run 33): the run 31 gate with a sixth alternative, the run 32
    arm at [mvp_hkcusxw_on] (D4, N4, N1), tested after the five previous
    ones under explicit [if]s (call-by-value [vm_compute]: it is evaluated
    only when they all refuse), so a block of an earlier gate keeps its
    earlier model and its gate-evaluation time. *)
Fixpoint mvp_env_okb_n_r32 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r32 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true else mvp_nested_fw_okb rest kn md) && mvp_env_okb_n_r32 rest
  end.

Fixpoint genv_checked_n_r32 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r32 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r32 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else genv_fw_step g rest kn md
  end.

(** The run 33 gate and interpretation (seven alternatives), frozen by name
    (run 34): the run 32 gate with a seventh alternative, the run
    33 arm at [mvp_hkcusxwn_on] (N4 at the argument side), tested after the
    six previous ones under explicit [if]s (call-by-value [vm_compute]: it
    is evaluated only when they all refuse), so a block of an earlier gate
    keeps its earlier model and its gate-evaluation time. *)
Fixpoint mvp_env_okb_n_r33 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r33 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true else mvp_nested_fa_okb rest kn md) && mvp_env_okb_n_r33 rest
  end.

Fixpoint genv_checked_n_r33 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r33 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r33 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else genv_fa_step g rest kn md
  end.

(** The run 34 gate and interpretation (eight alternatives), frozen by name
    (run 35): the run 33 gate with an eighth alternative, the run
    34 arm (decision E: the block normalised at [mvp_nfl_on] with the
    supplied certificates, after zeta for let-in fields, checked at
    [mvp_hkcusxwn_on]), tested after the seven previous ones under explicit
    [if]s (call-by-value [vm_compute]: it is evaluated only when they all
    refuse), so a block of an earlier gate keeps its earlier model and its
    gate-evaluation time. *)
Fixpoint mvp_env_okb_n_r34 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r34 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fa_okb rest kn md then true else mvp_nested_fe_okb rest kn md) && mvp_env_okb_n_r34 rest
  end.

Fixpoint genv_checked_n_r34 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r34 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r34 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else genv_fe_step g rest kn md
  end.

(** The run 35 gate and interpretation, frozen by name (run 36).  Text:
    the gate (run 35): the run 34 gate with its last two alternatives
    evaluated at [mvp_hkcusxwno_on] instead of [mvp_hkcusxwn_on]: the run 33
    arm ([mvp_nested_fo_okb] for [mvp_nested_fa_okb]) and the run 34 arm
    ([mvp_nested_fq_okb] for [mvp_nested_fe_okb]).  The new instance only
    adds, behind [mvp_ox], a leaf of the lifted direct occurrence with
    index arguments ([mvp_clam0_ib]), tried after the run 30 leaf; each new
    arm accepts every block its predecessor accepts
    ([mvp_nested_fo_okb_of_fa], [mvp_nested_fq_okb_of_fe]), so the gate does
    not evaluate the predecessors, and a block the run 34 gate accepts is
    accepted with the same model ([mvp_env_okb_n_r35_of_r34],
    [genv_checked_n_r35_r34_eq]: the interpretation still tests the run 33 and
    run 34 arms first; it is never computed).  All alternatives stay under
    explicit [if]s (call-by-value [vm_compute]). *)
Fixpoint mvp_env_okb_n_r35 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r35 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fo_okb rest kn md then true else mvp_nested_fq_okb rest kn md) && mvp_env_okb_n_r35 rest
  end.

Fixpoint genv_checked_n_r35 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r35 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r35 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else genv_fq_step g rest kn md
  end.

(** Run 35: old implies new, and run 34 targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r34 decls : mvp_env_okb_n_r34 decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r35 mvp_env_okb_n_r34]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fa_okb rest kn md) eqn:ha.
  { rewrite (mvp_nested_fo_okb_of_fa _ _ _ ha). reflexivity. }
  rewrite (mvp_nested_fq_okb_of_fe _ _ _ h1). destruct (mvp_nested_fo_okb rest kn md); reflexivity.
Qed.

Lemma genv_checked_n_r35_r34_eq decls : mvp_env_okb_n_r34 decls -> genv_checked_n_r35 decls = genv_checked_n_r34 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r34 genv_checked_n_r35 genv_checked_n_r34]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r34 genv_checked_n_r35 genv_checked_n_r34]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    have he : mvp_nested_fe_okb rest kn md = true := h1. rewrite he. reflexivity.
Qed.

(** Run 34: old implies new, and run 33 targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r33 decls : mvp_env_okb_n_r33 decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r35 mvp_env_okb_n_r33]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  rewrite (mvp_nested_fo_okb_of_fa _ _ _ h1). reflexivity.
Qed.

Lemma genv_checked_n_r35_r33_eq decls : mvp_env_okb_n_r33 decls -> genv_checked_n_r35 decls = genv_checked_n_r33 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r33 genv_checked_n_r35 genv_checked_n_r33]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r33 genv_checked_n_r35 genv_checked_n_r33]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    exfalso. exact (diff_false_true h1).
Qed.

(** Run 33: old implies new, and run 32 targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r32 decls : mvp_env_okb_n_r32 decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r35 mvp_env_okb_n_r32]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  exfalso. exact (diff_false_true h1).
Qed.

Lemma genv_checked_n_r35_r32_eq decls : mvp_env_okb_n_r32 decls -> genv_checked_n_r35 decls = genv_checked_n_r32 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r32 genv_checked_n_r35 genv_checked_n_r32]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r32 genv_checked_n_r35 genv_checked_n_r32]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    exfalso. exact (diff_false_true h1).
Qed.

(** Run 32: old implies new, and run 31 targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r31 decls : mvp_env_okb_n_r31 decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r35 mvp_env_okb_n_r31]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  exfalso. exact (diff_false_true h1).
Qed.

Lemma genv_checked_n_r35_r31_eq decls : mvp_env_okb_n_r31 decls -> genv_checked_n_r35 decls = genv_checked_n_r31 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r31 genv_checked_n_r35 genv_checked_n_r31]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r31 genv_checked_n_r35 genv_checked_n_r31]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    exfalso. exact (diff_false_true h1).
Qed.

(** Run 32: the same two links from the run 30 text (the run 31 gate is the
    run 30 gate on every input). *)
Lemma mvp_env_okb_n_r35_of_r30 decls : mvp_env_okb_n_r30 decls -> mvp_env_okb_n_r35 decls.
Proof. rewrite -mvp_env_okb_n_r31_r30_eq. exact (mvp_env_okb_n_r35_of_r31 decls). Qed.

Lemma genv_checked_n_r35_r30_eq decls : mvp_env_okb_n_r30 decls -> genv_checked_n_r35 decls = genv_checked_n_r30 decls.
Proof. rewrite -mvp_env_okb_n_r31_r30_eq -genv_checked_n_r31_r30_eq. exact (genv_checked_n_r35_r31_eq decls). Qed.

(** Run 30: old implies new, and run 29 targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r29 decls : mvp_env_okb_n_r29 decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r35 mvp_env_okb_n_r29]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  exfalso. exact (diff_false_true h1).
Qed.

Lemma genv_checked_n_r35_r29_eq decls : mvp_env_okb_n_r29 decls -> genv_checked_n_r35 decls = genv_checked_n_r29 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r29 genv_checked_n_r35 genv_checked_n_r29]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r29 genv_checked_n_r35 genv_checked_n_r29]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    exfalso. exact (diff_false_true h1).
Qed.

(** Run 29: old implies new, and run 27 targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r27 decls : mvp_env_okb_n_r27 decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r35 mvp_env_okb_n_r27]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
  exfalso. exact (diff_false_true h1).
Qed.

Lemma genv_checked_n_r35_r27_eq decls : mvp_env_okb_n_r27 decls -> genv_checked_n_r35 decls = genv_checked_n_r27 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r27 genv_checked_n_r35 genv_checked_n_r27]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r27 genv_checked_n_r35 genv_checked_n_r27]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
    exfalso. exact (diff_false_true h1).
Qed.

(** Run 27: old implies new, and previous targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r25 decls : mvp_env_okb_n_r25 decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r35 mvp_env_okb_n_r25]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  exfalso. exact (diff_false_true h1).
Qed.

Lemma genv_checked_n_r35_r25_eq decls : mvp_env_okb_n_r25 decls -> genv_checked_n_r35 decls = genv_checked_n_r25 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r25 genv_checked_n_r35 genv_checked_n_r25]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r25 genv_checked_n_r35 genv_checked_n_r25]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    exfalso. exact (diff_false_true h1).
Qed.

(** Old implies new, and previous targets keep their model. *)
Lemma mvp_env_okb_n_r35_of_r22 decls : mvp_env_okb_n_r22 (orc := orc) ncs decls -> mvp_env_okb_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  have e : mvp_block_okb_n_r22 (orc := orc) ncs rest kn md = true := h1.
  rewrite e. reflexivity.
Qed.

Lemma genv_checked_n_r35_r22_eq decls : mvp_env_okb_n_r22 (orc := orc) ncs decls ->
  genv_checked_n_r35 decls = genv_checked_n_r22 (orc := orc) ncs decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rewrite (IH h).
  - cbn. move=> /andP [h1 h2]. rewrite (IH h2).
    have e : mvp_block_okb_n_r22 (orc := orc) ncs rest kn md = true by exact h1.
    rewrite e. reflexivity.
Qed.

(** Run 36 (decision P): the run 33 and run 34 arms at
    [mvp_hkcusxwnop_on] ([mvp_hkcusxwno_on] with [mvp_px] set to
    [negb use_sprop]: the open class of a container argument also accepts
    the sort [Prop] when the checker flags make it well formed).  They
    accept every block the run 35 arms accept ([mvp_nested_fp_okb_of_fo],
    [mvp_nested_fr_okb_of_fq]). *)
Definition mvp_nested_fp_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnop_on rest kn md else false.

Lemma mvp_nested_fp_okb_h {cf : checker_flags} rest kn md : mvp_nested_fp_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnop_on rest kn md = true.
Proof. rewrite /mvp_nested_fp_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Lemma mvp_nested_fp_okb_of_fo {cf : checker_flags} rest kn md : mvp_nested_fo_okb rest kn md = true -> mvp_nested_fp_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fo_okb /mvp_nested_fp_okb. destruct (if is_nil ncs then _ else _); [|discriminate].
  exact (mvp_nested_h_okb_of_o (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md).
Qed.

Definition genv_fp_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnop_on g rest kn md.

Definition mvp_nested_fr_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnop_on rest kn md.

Lemma mvp_nested_fr_okb_of_fq {cf : checker_flags} rest kn md : mvp_nested_fq_okb rest kn md = true -> mvp_nested_fr_okb rest kn md = true.
Proof. exact (mvp_nested_g_okb_of_q (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md). Qed.

Definition genv_fr_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnop_on g rest kn md.

(** * Run 39: the run 36 gate, frozen as [mvp_env_okb_n_r36] /
    [genv_checked_n_r36] (text unchanged).  The live gate below adds two
    alternatives after it. *)
(** The gate (run 36): the run 35 gate with its last two alternatives
    evaluated at [mvp_hkcusxwnop_on] instead of [mvp_hkcusxwno_on]
    ([mvp_nested_fp_okb] for [mvp_nested_fo_okb], [mvp_nested_fr_okb] for
    [mvp_nested_fq_okb]).  The gate now reads the checker flags (the
    implicit argument [cf]) only through [mvp_px].  A block the run 35
    gate accepts is accepted with the same model ([mvp_env_okb_n_of_r35],
    [genv_checked_n_r35_eq]: the interpretation tests the run 33, 34 and
    35 arms first; it is never computed).  All alternatives stay under
    explicit [if]s (call-by-value [vm_compute]). *)
Fixpoint mvp_env_okb_n_r36 {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r36 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true else mvp_nested_fr_okb rest kn md) && mvp_env_okb_n_r36 rest
  end.

Fixpoint genv_checked_n_r36 {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r36 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r36 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else genv_fr_step g rest kn md
  end.

(** Run 36: old implies new, and run 35 targets keep their model (on the frozen run 36 text). *)
Lemma mvp_env_okb_n_r36_of_r35 {cf : checker_flags} decls : mvp_env_okb_n_r35 decls -> mvp_env_okb_n_r36 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r36 mvp_env_okb_n_r35]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
  destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fo_okb rest kn md) eqn:ho.
  { rewrite (mvp_nested_fp_okb_of_fo _ _ _ ho). reflexivity. }
  have hq : mvp_nested_fq_okb rest kn md = true := h1.
  rewrite (mvp_nested_fr_okb_of_fq _ _ _ hq). destruct (mvp_nested_fp_okb rest kn md); reflexivity.
Qed.

Lemma genv_checked_n_r36_r35_eq {cf : checker_flags} decls : mvp_env_okb_n_r35 decls -> genv_checked_n_r36 decls = genv_checked_n_r35 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r35 genv_checked_n_r36 genv_checked_n_r35]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r35 genv_checked_n_r36 genv_checked_n_r35]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    have hq : mvp_nested_fq_okb rest kn md = true := h1. rewrite hq. reflexivity.
Qed.

(** Run 39 (D1): the run 36 arms at [mvp_hkcusxwnopl_on] ([mvp_lx] on: a
    container argument may also be a lifted copy reference [tUp^m (I_c ..)],
    the gate class [mvp_upcopy_arg_mb]). *)
Definition mvp_nested_fpl_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnopl_on rest kn md else false.

Lemma mvp_nested_fpl_okb_h {cf : checker_flags} rest kn md : mvp_nested_fpl_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnopl_on rest kn md = true.
Proof. rewrite /mvp_nested_fpl_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fpl_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnopl_on g rest kn md.

Definition mvp_nested_frl_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnopl_on rest kn md.

Definition genv_frl_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnopl_on g rest kn md.

(** Run 41 (a2): the run 39 arms at [mvp_hkcusxwnoplc_on] ([mvp_lc] on: a
    lifted copy reference [tUp^m (I_c ..)] takes as innermost lift source
    the sort of the copy computed from the captures of the occurrence,
    [mvp_lcs]). *)
Definition mvp_nested_fplc_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplc_on rest kn md else false.

Lemma mvp_nested_fplc_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplc_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplc_on rest kn md = true.
Proof. rewrite /mvp_nested_fplc_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fplc_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplc_on g rest kn md.

Definition mvp_nested_frlc_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplc_on rest kn md.

Definition genv_frlc_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplc_on g rest kn md.

(** Run 42: the run 41 arms at [mvp_hkcusxwnoplci_on] ([mvp_li] on: the
    captures of a key are also searched below a lifted inner occurrence of
    another key, [mvp_inner_caps]). *)
Definition mvp_nested_fpli_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on rest kn md else false.

Lemma mvp_nested_fpli_okb_h {cf : checker_flags} rest kn md : mvp_nested_fpli_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on rest kn md = true.
Proof. rewrite /mvp_nested_fpli_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fpli_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on g rest kn md.

Definition mvp_nested_frli_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on rest kn md.

Definition genv_frli_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on g rest kn md.

(** Run 43: the run 42 arms at [mvp_hkcusxwnoplcit_on] ([mvp_tx] on: a
    lambda telescope argument may have its remaining telescopes accepted by
    the conversion-aware inference, [mvp_clamn_arg_ib]). *)
Definition mvp_nested_fplit_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on rest kn md else false.

Lemma mvp_nested_fplit_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplit_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on rest kn md = true.
Proof. rewrite /mvp_nested_fplit_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fplit_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on g rest kn md.

Definition mvp_nested_frlit_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on rest kn md.

Definition genv_frlit_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on g rest kn md.

(** Run 44 (item 1): the arms at [mvp_hkcusxwnoplcit_on] accept every block
    the arms at [mvp_hkcusxwnoplci_on] accept ([mvp_tx] is read by the
    checker only, in the last arm of [mvp_arg_capb]; Section [TxMono] of
    NestedMvpOxMono.v).  So the evaluated gate drops the pair
    [mvp_nested_fpli_okb] / [mvp_nested_frli_okb]. *)
Lemma mvp_nested_fplit_okb_of_fpli {cf : checker_flags} rest kn md :
  mvp_nested_fpli_okb rest kn md = true -> mvp_nested_fplit_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fpli_okb /mvp_nested_fplit_okb. destruct (if is_nil ncs then _ else _); [|discriminate].
  exact (mvp_nested_h_okb_tx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on rest kn md).
Qed.

Lemma mvp_nested_frlit_okb_of_frli {cf : checker_flags} rest kn md :
  mvp_nested_frli_okb rest kn md = true -> mvp_nested_frlit_okb rest kn md = true.
Proof. exact (mvp_nested_g_okb_tx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on rest kn md). Qed.

(** Run 44 (item 2, B'): the run 43 arms at [mvp_hkcusxwnoplcitb_on]
    ([mvp_bx] on: a β-field whose redex arguments are not closed is
    accepted when the open-argument oracle types them,
    [mvp_beta_key_okb_w]).  They accept every block the arms at
    [mvp_hkcusxwnoplcit_on] accept. *)
Definition mvp_nested_fplitb_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on rest kn md else false.

Lemma mvp_nested_fplitb_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitb_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitb_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fplitb_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on g rest kn md.

Definition mvp_nested_frlitb_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on rest kn md.

Definition genv_frlitb_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on g rest kn md.

(* The two flag records are convertible, but the conversion walks the
   whole chain of setters at every field (exponential in the number of
   flags); the equation is checked once, by computation, and rewritten. *)
Lemma mvp_hkcusxwnoplcit_bx_off {cf : checker_flags} :
  NestedMvpIContainer.mvp_hkcusxwnoplcit_on =
  NestedMvpIContainer.mvp_bx_set false NestedMvpIContainer.mvp_hkcusxwnoplcit_on.
Proof. vm_compute. reflexivity. Qed.

Lemma mvp_nested_fplitb_okb_of_fplit {cf : checker_flags} rest kn md :
  mvp_nested_fplit_okb rest kn md = true -> mvp_nested_fplitb_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fplit_okb /mvp_nested_fplitb_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitb_on.
  destruct (if is_nil ncs then _ else _); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcit_bx_off in hh.
  exact (mvp_nested_h_okb_bx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on rest kn md hh).
Qed.

Lemma mvp_nested_frlitb_okb_of_frlit {cf : checker_flags} rest kn md :
  mvp_nested_frlit_okb rest kn md = true -> mvp_nested_frlitb_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_frlit_okb /mvp_nested_frlitb_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitb_on.
  intros hh. rewrite mvp_hkcusxwnoplcit_bx_off in hh.
  exact (mvp_nested_g_okb_bx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on rest kn md hh).
Qed.

(** Run 45 (D2, step (a)): the run 44 arms at [mvp_hkcusxwnoplcitbd_on]
    ([mvp_dx] on: a late field whose type the literal checker
    [mvp_check_app] refuses is accepted when the conversion-aware inference
    [mvp_infer_cv] at the late oracle [mvp_late_cv] gives its sort,
    [mvp_late_fieldb_d]).  They accept every block the arms at
    [mvp_hkcusxwnoplcitb_on] accept. *)
Definition mvp_nested_fplitbd_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on rest kn md else false.

Lemma mvp_nested_fplitbd_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitbd_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitbd_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fplitbd_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on g rest kn md.

Definition mvp_nested_frlitbd_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on rest kn md.

Definition genv_frlitbd_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on g rest kn md.

Lemma mvp_hkcusxwnoplcitb_dx_off {cf : checker_flags} :
  NestedMvpIContainer.mvp_hkcusxwnoplcitb_on =
  NestedMvpIContainer.mvp_dx_set false NestedMvpIContainer.mvp_hkcusxwnoplcitb_on.
Proof. vm_compute. reflexivity. Qed.

Lemma mvp_nested_fplitbd_okb_of_fplitb {cf : checker_flags} rest kn md :
  mvp_nested_fplitb_okb rest kn md = true -> mvp_nested_fplitbd_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fplitb_okb /mvp_nested_fplitbd_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on.
  destruct (if is_nil ncs then _ else _); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitb_dx_off in hh.
  exact (mvp_nested_h_okb_dx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on rest kn md hh).
Qed.

Lemma mvp_nested_frlitbd_okb_of_frlitb {cf : checker_flags} rest kn md :
  mvp_nested_frlitb_okb rest kn md = true -> mvp_nested_frlitbd_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_frlitb_okb /mvp_nested_frlitbd_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on.
  intros hh. rewrite mvp_hkcusxwnoplcitb_dx_off in hh.
  exact (mvp_nested_g_okb_dx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on rest kn md hh).
Qed.

(** Run 46: the run 45 arms at [mvp_hkcusxwnoplcitbde_on] ([mvp_ex] on:
    the oracle of the late and lead checks also accepts an inferred type
    under lifts when the extended oracle accepts the type inside,
    [mvp_cv_d2u] / [mvp_late_cve]).  They accept every block the arms at
    [mvp_hkcusxwnoplcitbd_on] accept. *)
Definition mvp_nested_fplitbde_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on rest kn md else false.

Lemma mvp_nested_fplitbde_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitbde_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitbde_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fplitbde_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on g rest kn md.

Definition mvp_nested_frlitbde_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on rest kn md.

Definition genv_frlitbde_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on g rest kn md.

Lemma mvp_hkcusxwnoplcitbd_ex_off {cf : checker_flags} :
  NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on =
  NestedMvpIContainer.mvp_ex_set false NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on.
Proof. vm_compute. reflexivity. Qed.

Lemma mvp_nested_fplitbde_okb_of_fplitbd {cf : checker_flags} rest kn md :
  mvp_nested_fplitbd_okb rest kn md = true -> mvp_nested_fplitbde_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fplitbd_okb /mvp_nested_fplitbde_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on.
  destruct (if is_nil ncs then _ else _); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbd_ex_off in hh.
  exact (mvp_nested_h_okb_ex (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on rest kn md hh).
Qed.

Lemma mvp_nested_frlitbde_okb_of_frlitbd {cf : checker_flags} rest kn md :
  mvp_nested_frlitbd_okb rest kn md = true -> mvp_nested_frlitbde_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_frlitbd_okb /mvp_nested_frlitbde_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on.
  intros hh. rewrite mvp_hkcusxwnoplcitbd_ex_off in hh.
  exact (mvp_nested_g_okb_ex (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on rest kn md hh).
Qed.

(** Run 47: the run 46 arms at [mvp_hkcusxwnoplcitbder_on] ([mvp_rx] on:
    the instance check of the result indices reads the late oracle
    [mvp_late_cve] instead of the gate oracle, [mvp_indexed_dvb]).  They
    accept every block the arms at [mvp_hkcusxwnoplcitbde_on] accept. *)
Definition mvp_nested_fplitbder_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if (if is_nil ncs then mvp_s2_preb rest md else true)
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on rest kn md else false.

Lemma mvp_nested_fplitbder_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitbder_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitbder_okb. destruct (if is_nil ncs then _ else _); [exact id|discriminate]. Qed.

Definition genv_fplitbder_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on g rest kn md.

Definition mvp_nested_frlitbder_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on rest kn md.

Definition genv_frlitbder_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on g rest kn md.

Lemma mvp_hkcusxwnoplcitbde_rx_off {cf : checker_flags} :
  NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on =
  NestedMvpIContainer.mvp_rx_set false NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on.
Proof. vm_compute. reflexivity. Qed.

Lemma mvp_nested_fplitbder_okb_of_fplitbde {cf : checker_flags} rest kn md :
  mvp_nested_fplitbde_okb rest kn md = true -> mvp_nested_fplitbder_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fplitbde_okb /mvp_nested_fplitbder_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on.
  destruct (if is_nil ncs then _ else _); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbde_rx_off in hh.
  exact (mvp_nested_h_okb_rx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on rest kn md hh).
Qed.

Lemma mvp_nested_frlitbder_okb_of_frlitbde {cf : checker_flags} rest kn md :
  mvp_nested_frlitbde_okb rest kn md = true -> mvp_nested_frlitbder_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_frlitbde_okb /mvp_nested_frlitbder_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on.
  intros hh. rewrite mvp_hkcusxwnoplcitbde_rx_off in hh.
  exact (mvp_nested_g_okb_rx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on rest kn md hh).
Qed.

(** Run 49 (route G): the run 47 arms at [mvp_hkcusxwnoplcitbderg_on]
    ([mvp_gx] on: a key argument that is a lambda over a lifted inner
    occurrence is read as that occurrence and compiled to the lambda over
    the lifted reference to its copy, [mvp_lamupc_arg_mb]; the beta field of
    such an argument is [mvp_beta_lcupb]).  The switch changes the compiled
    text of the blocks that have such an argument, so, unlike the pairs of
    runs 42-47, this pair does NOT replace the pair at
    [mvp_hkcusxwnoplcitbder_on] (no superset lemma: as for [mvp_lx], a
    block accepted with the switch off may read such an argument as an
    opaque one): it is tried last, after every other arm, behind the
    pretest [mvp_gx_preb]. *)
(** Run 50: the run 49 pretest, kept by name ([_r50a]) for the frozen gate.
    Measured in run 50: the arms at [mvp_hkcusxwnoplcitbderg_on] accept
    blocks on which this pretest is false (any block without a lambda over
    a lift that the arms at [mvp_hkcusxwnoplcitbder_on] accept), so
    "accepted by the arm implies the pretest" is false; and it cannot be
    made true: the block of [r11_C4_refused] (no lift anywhere) is accepted
    by the unguarded arm at both records and refused by the gate through
    the run 30 guard of the run 47 pair.  The live pretest [mvp_gx_preb] is
    therefore that guard itself, literally: the run 49 pair is tried
    exactly when the first arm of the run 47 pair is, and it adds no
    restriction of its own ([mvp_gx_preb_of_r50a]: it only accepts more). *)
Definition mvp_gx_preb_r50a (rest : global_declarations) (md : mutual_inductive_body) : bool :=
  if is_nil ncs then mvp_has_lamup_ind md else mvp_s2_preb rest md.

Definition mvp_gx_preb (rest : global_declarations) (md : mutual_inductive_body) : bool :=
  if is_nil ncs then mvp_s2_preb rest md else true.

Lemma mvp_gx_preb_of_r50a rest md : mvp_gx_preb_r50a rest md = true -> mvp_gx_preb rest md = true.
Proof.
  rewrite /mvp_gx_preb_r50a /mvp_gx_preb. destruct (is_nil ncs); [|intros _; reflexivity].
  intros h. rewrite /mvp_s2_preb (mvp_has_lamup_ind_up _ h). reflexivity.
Qed.

(** Run 50: a block accepted by an arm of the run 47 pair passes the pretest
    of the run 49 pair.  So the superset lemma of the pair (run 47 pair
    accepted implies run 49 pair accepted) is exactly the arm-level one:
    [mvp_nested_h_okb] / [mvp_nested_g_okb] at [mvp_hkcusxwnoplcitbder_on]
    implies the same at [mvp_hkcusxwnoplcitbderg_on] (not proved). *)
Lemma mvp_gx_preb_of_fplitbder {cf : checker_flags} rest kn md :
  mvp_nested_fplitbder_okb rest kn md = true -> mvp_gx_preb rest md = true.
Proof.
  rewrite /mvp_nested_fplitbder_okb /mvp_gx_preb.
  destruct (if is_nil ncs then mvp_s2_preb rest md else true); [reflexivity|discriminate].
Qed.

Lemma mvp_gx_preb_of_frlitbder {cf : checker_flags} rest kn md :
  mvp_nested_frlitbder_okb rest kn md = true -> mvp_gx_preb rest md = true.
Proof.
  rewrite /mvp_nested_frlitbder_okb /mvp_nested_g_okb /mvp_gx_preb.
  destruct (is_nil ncs); [discriminate|reflexivity].
Qed.

Definition mvp_nested_fplitbderg_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md else false.

Lemma mvp_nested_fplitbderg_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitbderg_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitbderg_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_fplitbderg_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on g rest kn md.

Definition mvp_nested_frlitbderg_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md else false.

Lemma mvp_nested_frlitbderg_okb_g {cf : checker_flags} rest kn md : mvp_nested_frlitbderg_okb rest kn md = true ->
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md = true.
Proof. rewrite /mvp_nested_frlitbderg_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_frlitbderg_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on g rest kn md.

(** Run 50: the run 49 arms (behind [mvp_gx_preb_r50a]), kept by name for
    the frozen gate; where they are tried they are the live arms. *)
Definition mvp_nested_fplitbderg_okb_r50a {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb_r50a rest md
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md else false.

Definition mvp_nested_frlitbderg_okb_r50a {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb_r50a rest md
  then mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md else false.

Lemma mvp_nested_fplitbderg_okb_r50a_eq {cf : checker_flags} rest kn md : mvp_gx_preb_r50a rest md = true ->
  mvp_nested_fplitbderg_okb rest kn md = mvp_nested_fplitbderg_okb_r50a rest kn md.
Proof. intros h. rewrite /mvp_nested_fplitbderg_okb /mvp_nested_fplitbderg_okb_r50a h (mvp_gx_preb_of_r50a _ _ h). reflexivity. Qed.

Lemma mvp_nested_frlitbderg_okb_r50a_eq {cf : checker_flags} rest kn md : mvp_gx_preb_r50a rest md = true ->
  mvp_nested_frlitbderg_okb rest kn md = mvp_nested_frlitbderg_okb_r50a rest kn md.
Proof. intros h. rewrite /mvp_nested_frlitbderg_okb /mvp_nested_frlitbderg_okb_r50a h (mvp_gx_preb_of_r50a _ _ h). reflexivity. Qed.

Lemma mvp_nested_r50a_pre {cf : checker_flags} rest kn md :
  (if mvp_nested_fplitbderg_okb_r50a rest kn md then true else mvp_nested_frlitbderg_okb_r50a rest kn md) = true ->
  mvp_gx_preb_r50a rest md = true.
Proof. rewrite /mvp_nested_fplitbderg_okb_r50a /mvp_nested_frlitbderg_okb_r50a. by destruct (mvp_gx_preb_r50a rest md). Qed.

(** Run 53 (fix 1): the run 49 arms at [mvp_hkcusxwnoplcitbdergy_on]
    ([mvp_yx] on: the lead check of a container and the index side of its
    β-field checks try, after the copy oracle [mvp_copy_cv], the oracle
    [mvp_copy_cvy] = [mvp_cv_d2] with the n-ary δβ moves of run 45).  The
    switch is read only under lazy [if]s after the old check failed, so
    they accept every block the arms at [mvp_hkcusxwnoplcitbderg_on] accept
    ([mvp_nested_fplitbdergy_okb_of_fplitbderg], [..._frlitbdergy_...]):
    this pair REPLACES the run 49 pair in the live gate (same pretest
    [mvp_gx_preb]); [genv_checked_n] keeps the run 49 pair and appends
    this one. *)
Definition mvp_nested_fplitbdergy_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on rest kn md else false.

Lemma mvp_nested_fplitbdergy_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitbdergy_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitbdergy_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_fplitbdergy_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on g rest kn md.

Definition mvp_nested_frlitbdergy_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on rest kn md else false.

Lemma mvp_nested_frlitbdergy_okb_g {cf : checker_flags} rest kn md : mvp_nested_frlitbdergy_okb rest kn md = true ->
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on rest kn md = true.
Proof. rewrite /mvp_nested_frlitbdergy_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_frlitbdergy_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on g rest kn md.

Lemma mvp_hkcusxwnoplcitbderg_yx_off {cf : checker_flags} :
  NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on =
  NestedMvpIContainer.mvp_yx_set false NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on.
Proof. vm_compute. reflexivity. Qed.

Lemma mvp_nested_fplitbdergy_okb_of_fplitbderg {cf : checker_flags} rest kn md :
  mvp_nested_fplitbderg_okb rest kn md = true -> mvp_nested_fplitbdergy_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fplitbderg_okb /mvp_nested_fplitbdergy_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on.
  destruct (mvp_gx_preb rest md); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbderg_yx_off in hh.
  exact (mvp_nested_h_okb_yx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md hh).
Qed.

Lemma mvp_nested_frlitbdergy_okb_of_frlitbderg {cf : checker_flags} rest kn md :
  mvp_nested_frlitbderg_okb rest kn md = true -> mvp_nested_frlitbdergy_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_frlitbderg_okb /mvp_nested_frlitbdergy_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on.
  destruct (mvp_gx_preb rest md); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbderg_yx_off in hh.
  exact (mvp_nested_g_okb_yx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on rest kn md hh).
Qed.

(** Run 55: the run 53 arms at [mvp_hkcusxwnoplcitbdergya_on] ([mvp_ax] on:
    the argument check of a container key tries, after its seven arms, the
    run 51 reader [mvp_lamupx_arg_mb] (a one-binder lambda over a lift whose
    domain is closed but not lift-free), and the β-field domain test tries
    [mvp_wfu 0] after [mvp_wfc 0]).  Both are lazy widenings, so these arms
    accept every block the run 53 arms accept
    ([mvp_nested_fplitbdergya_okb_of_fplitbdergy], [..._frlitbdergya_...]);
    the pair REPLACES the run 53 pair in the live gate (same pretest
    [mvp_gx_preb]); [genv_checked_n] keeps the run 53 pair and appends this one. *)
Definition mvp_nested_fplitbdergya_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on rest kn md else false.

Lemma mvp_nested_fplitbdergya_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitbdergya_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitbdergya_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_fplitbdergya_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on g rest kn md.

Definition mvp_nested_frlitbdergya_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on rest kn md else false.

Lemma mvp_nested_frlitbdergya_okb_g {cf : checker_flags} rest kn md : mvp_nested_frlitbdergya_okb rest kn md = true ->
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on rest kn md = true.
Proof. rewrite /mvp_nested_frlitbdergya_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_frlitbdergya_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on g rest kn md.

Lemma mvp_hkcusxwnoplcitbdergy_ax_off {cf : checker_flags} :
  NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on =
  NestedMvpIContainer.mvp_ax_set false NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on.
Proof. vm_compute. reflexivity. Qed.

Lemma mvp_nested_fplitbdergya_okb_of_fplitbdergy {cf : checker_flags} rest kn md :
  mvp_nested_fplitbdergy_okb rest kn md = true -> mvp_nested_fplitbdergya_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fplitbdergy_okb /mvp_nested_fplitbdergya_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on.
  destruct (mvp_gx_preb rest md); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbdergy_ax_off in hh.
  exact (mvp_nested_h_okb_ax (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on rest kn md hh).
Qed.

Lemma mvp_nested_frlitbdergya_okb_of_frlitbdergy {cf : checker_flags} rest kn md :
  mvp_nested_frlitbdergy_okb rest kn md = true -> mvp_nested_frlitbdergya_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_frlitbdergy_okb /mvp_nested_frlitbdergya_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on.
  destruct (mvp_gx_preb rest md); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbdergy_ax_off in hh.
  exact (mvp_nested_g_okb_ax (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on rest kn md hh).
Qed.

(** Run 58: the run 55 arms at [mvp_hkcusxwnoplcitbdergyaf_on] ([mvp_fx] on:
    the late-field test of the third β arm [mvp_beta_key_okb_wyl] tries,
    after the run 18 test in the parameters, the same test in the
    parameters extended by the leading fixed fields of the constructor
    ([mvp_copy_late_field1b], lazy, open keys only).  It is a lazy widening,
    so these arms accept every block the run 55 arms accept
    ([mvp_nested_fplitbdergyaf_okb_of_fplitbdergya], [..._frlitbdergyaf_...]);
    the pair REPLACES the run 55 pair in the live gate (same pretest
    [mvp_gx_preb]); [genv_checked_n] keeps the run 55 pair and appends this one. *)
Definition mvp_nested_fplitbdergyaf_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on rest kn md else false.

Lemma mvp_nested_fplitbdergyaf_okb_h {cf : checker_flags} rest kn md : mvp_nested_fplitbdergyaf_okb rest kn md = true ->
  mvp_nested_h_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on rest kn md = true.
Proof. rewrite /mvp_nested_fplitbdergyaf_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_fplitbdergyaf_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on g rest kn md.

Definition mvp_nested_frlitbdergyaf_okb {cf : checker_flags} (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  if mvp_gx_preb rest md
  then mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on rest kn md else false.

Lemma mvp_nested_frlitbdergyaf_okb_g {cf : checker_flags} rest kn md : mvp_nested_frlitbdergyaf_okb rest kn md = true ->
  mvp_nested_g_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on rest kn md = true.
Proof. rewrite /mvp_nested_frlitbdergyaf_okb. destruct (mvp_gx_preb rest md); [exact id|discriminate]. Qed.

Definition genv_frlitbdergyaf_step {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on g rest kn md.

Lemma mvp_hkcusxwnoplcitbdergya_fx_off {cf : checker_flags} :
  NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on =
  NestedMvpIContainer.mvp_fx_set false NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on.
Proof. vm_compute. reflexivity. Qed.

Lemma mvp_nested_fplitbdergyaf_okb_of_fplitbdergya {cf : checker_flags} rest kn md :
  mvp_nested_fplitbdergya_okb rest kn md = true -> mvp_nested_fplitbdergyaf_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_fplitbdergya_okb /mvp_nested_fplitbdergyaf_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on.
  destruct (mvp_gx_preb rest md); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbdergya_fx_off in hh.
  exact (mvp_nested_h_okb_fx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on rest kn md hh).
Qed.

Lemma mvp_nested_frlitbdergyaf_okb_of_frlitbdergya {cf : checker_flags} rest kn md :
  mvp_nested_frlitbdergya_okb rest kn md = true -> mvp_nested_frlitbdergyaf_okb rest kn md = true.
Proof.
  rewrite /mvp_nested_frlitbdergya_okb /mvp_nested_frlitbdergyaf_okb /NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on.
  destruct (mvp_gx_preb rest md); [|discriminate].
  intros hh. rewrite mvp_hkcusxwnoplcitbdergya_fx_off in hh.
  exact (mvp_nested_g_okb_fx (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on rest kn md hh).
Qed.

(** The gate (run 39), frozen in run 41: the run 36 gate, then the run 36 arms at
    [mvp_hkcusxwnopl_on] ([mvp_nested_fpl_okb], [mvp_nested_frl_okb]).  A
    block the run 36 gate accepts is accepted with the same model
    ([mvp_env_okb_n_of_r36], [genv_checked_n_r36_eq]).  All alternatives
    stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r39 {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r39 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true else mvp_nested_frl_okb rest kn md) && mvp_env_okb_n_r39 rest
  end.

Fixpoint genv_checked_n_r39 {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r39 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r39 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else genv_frl_step g rest kn md
  end.

(** The gate (run 41), frozen in run 42: the run 39 gate, then the run 39 arms at
    [mvp_hkcusxwnoplc_on] ([mvp_nested_fplc_okb], [mvp_nested_frlc_okb]).  A
    block the run 39 gate accepts is accepted with the same model
    ([mvp_env_okb_n_r41_of_r39], [genv_checked_n_r41_r39_eq]).  All alternatives
    stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r41 {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r41 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true else mvp_nested_frlc_okb rest kn md) && mvp_env_okb_n_r41 rest
  end.

Fixpoint genv_checked_n_r41 {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r41 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r41 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else genv_frlc_step g rest kn md
  end.

(** The gate (run 42), frozen in run 43: the run 41 gate, then the run 41 arms at
    [mvp_hkcusxwnoplci_on] ([mvp_nested_fpli_okb], [mvp_nested_frli_okb]).  A
    block the run 41 gate accepts is accepted with the same model
    ([mvp_env_okb_n_r42_of_r41], [genv_checked_n_r42_r41_eq]).  All alternatives
    stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r42 {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r42 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fpli_okb rest kn md then true else mvp_nested_frli_okb rest kn md) && mvp_env_okb_n_r42 rest
  end.

Fixpoint genv_checked_n_r42 {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r42 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r42 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else genv_frli_step g rest kn md
  end.

(** The gate (run 43), frozen in run 44: the run 42 gate, then the run 42 arms at
    [mvp_hkcusxwnoplcit_on] ([mvp_nested_fplit_okb], [mvp_nested_frlit_okb]).  A
    block the run 42 gate accepts is accepted with the same model
    ([mvp_env_okb_n_r43_of_r42], [genv_checked_n_r43_r42_eq]).  All alternatives
    stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r43 {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r43 rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fpli_okb rest kn md then true
     else if mvp_nested_frli_okb rest kn md then true
     else if mvp_nested_fplit_okb rest kn md then true else mvp_nested_frlit_okb rest kn md) && mvp_env_okb_n_r43 rest
  end.

Fixpoint genv_checked_n_r43 {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r43 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r43 rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else genv_frlit_step g rest kn md
  end.

(** The gate (run 44, item 1: consolidation of the trailing arms), frozen
    in run 44 (item 2).  The
    EVALUATED gate [mvp_env_okb_n_r44a] no longer tests the pair
    [mvp_nested_fpli_okb] / [mvp_nested_frli_okb]: the pair at the newest
    instance accepts every block that pair accepts
    ([mvp_nested_fplit_okb_of_fpli], [mvp_nested_frlit_okb_of_frli]), so the
    accepted set is that of the run 43 gate ([mvp_env_okb_n_r44a_of_r43]; the
    converse holds too, the arms of the new gate being arms of the old one).
    The interpretation [genv_checked_n] is never computed and keeps every
    arm in the run 43 order, so every accepted block keeps its run 43 model
    ([genv_checked_n_r43_eq]).  Standing rule since run 44: a new switch
    REPLACES the newest evaluated pair, with a superset lemma, instead of
    appending a pair.  All alternatives stay under explicit [if]s.

    The two pairs at the switches [mvp_lx] (run 39, [fpl] / [frl]) and
    [mvp_lc] (run 41, [fplc] / [frlc]) are KEPT: no superset lemma is proved
    for them (nor for [mvp_li], whose pair [fpli] / [frli] is dropped
    through the newest pair only because [mvp_tx] is read by the checker
    alone).  They are evaluated AFTER the newest pair: the value of the
    disjunction does not depend on the order, a block accepted by the newest
    pair no longer pays for them, and a block accepted by an alternative up
    to [fp] / [fr] (run 36 and before) is decided by the same alternative
    as before.  What is missing for each switch:
    - [mvp_li] changes the capture telescope of a key that also occurs
      below a lifted inner occurrence of another key ([mvp_inner_caps]
      returns the first hit of the traversal, and the switch turns an
      earlier subterm into a hit): the compiled texts at the two values
      differ (binders read from another constructor), so "accepted at
      [false] -> accepted at [true]" needs the invariance of the whole
      capture gate under the choice of the capture binders;
    - [mvp_lc] replaces the source sort of a lifted copy reference by the
      sort of the copy ([mvp_lc_sort]): equality of the compiled texts under
      acceptance at [false] needs uniqueness of sorts through the target
      checker;
    - [mvp_lx] makes the lifted inner occurrences keys ([mvp_key_args_ok],
      the [mvp_lsw] sites of the compiler, [mvp_upcopy_arg_mb]): equality
      under acceptance at [false] needs "an accepted block has no lifted
      inner occurrence", which no conjunct of the gate states.
    No counterexample is known (the arm vectors of every block of
    ModelNestedUxTests.v are monotone along [fp], [fpl], [fplc], [fpli],
    [fplit]). *)
Fixpoint mvp_env_okb_n_r44a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r44a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplit_okb rest kn md then true
     else if mvp_nested_frlit_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true else mvp_nested_frlc_okb rest kn md) && mvp_env_okb_n_r44a rest
  end.

(** Run 44 (item 1): the frozen gate accepts exactly the blocks of the run 43 gate. *)
Lemma mvp_env_okb_n_r44a_of_r43 {cf : checker_flags} decls : mvp_env_okb_n_r43 decls -> mvp_env_okb_n_r44a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r44a mvp_env_okb_n_r43]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplit_okb rest kn md) eqn:ept; [reflexivity|].
  destruct (mvp_nested_frlit_okb rest kn md) eqn:ert; [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpli_okb rest kn md) eqn:epi.
  { rewrite (mvp_nested_fplit_okb_of_fpli _ _ _ epi) in ept. discriminate ept. }
  destruct (mvp_nested_frli_okb rest kn md) eqn:eri.
  { rewrite (mvp_nested_frlit_okb_of_frli _ _ _ eri) in ert. discriminate ert. }
  exact h1.
Qed.

Lemma mvp_env_okb_n_r43_of_r44a {cf : checker_flags} decls : mvp_env_okb_n_r44a decls -> mvp_env_okb_n_r43 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r44a mvp_env_okb_n_r43]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|exact h1].
Qed.

(** The gate (run 44, item 2: B', open redex arguments), frozen in run 45.  The pair at the
    newest instance is now evaluated at [mvp_hkcusxwnoplcitb_on] ([mvp_bx]
    on; [mvp_nested_fplitb_okb], [mvp_nested_frlitb_okb]) and REPLACES the
    pair at [mvp_hkcusxwnoplcit_on] (standing rule of run 44): it accepts
    every block that pair accepts ([mvp_nested_fplitb_okb_of_fplit],
    [mvp_nested_frlitb_okb_of_frlit]), so a block the frozen gate
    [mvp_env_okb_n_r44a] accepts is accepted ([mvp_env_okb_n_r45a_of_r44a]).
    The interpretation [genv_checked_n] is never computed; it keeps every
    arm in the run 43 order, then the new pair, so every block the run 43
    gate accepts keeps its run 43 model ([genv_checked_n_r43_eq]).  The two
    pairs at [mvp_lx] and [mvp_lc] are kept, after the newest pair (see
    [mvp_env_okb_n_r44a]).  All alternatives stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r45a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r45a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitb_okb rest kn md then true
     else if mvp_nested_frlitb_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true else mvp_nested_frlc_okb rest kn md) && mvp_env_okb_n_r45a rest
  end.

(** Run 44 (item 2): old implies new. *)
Lemma mvp_env_okb_n_r45a_of_r44a {cf : checker_flags} decls : mvp_env_okb_n_r44a decls -> mvp_env_okb_n_r45a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r45a mvp_env_okb_n_r44a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplitb_okb rest kn md) eqn:ept; [reflexivity|].
  destruct (mvp_nested_frlitb_okb rest kn md) eqn:ert; [reflexivity|].
  destruct (mvp_nested_fplit_okb rest kn md) eqn:ep.
  { rewrite (mvp_nested_fplitb_okb_of_fplit _ _ _ ep) in ept. discriminate ept. }
  destruct (mvp_nested_frlit_okb rest kn md) eqn:er.
  { rewrite (mvp_nested_frlitb_okb_of_frlit _ _ _ er) in ert. discriminate ert. }
  exact h1.
Qed.

Fixpoint genv_checked_n_r45a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r45a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r45a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else genv_frlitb_step g rest kn md
  end.

(** The gate (run 45, D2 step (a): conversion-aware late check), frozen in
    run 46.  The pair
    at the newest instance is now evaluated at [mvp_hkcusxwnoplcitbd_on]
    ([mvp_dx] on; [mvp_nested_fplitbd_okb], [mvp_nested_frlitbd_okb]) and
    REPLACES the pair at [mvp_hkcusxwnoplcitb_on] (standing rule of run 44):
    it accepts every block that pair accepts
    ([mvp_nested_fplitbd_okb_of_fplitb], [mvp_nested_frlitbd_okb_of_frlitb]),
    so a block the frozen gate [mvp_env_okb_n_r45a] accepts is accepted
    ([mvp_env_okb_n_r46a_of_r45a]).  The interpretation [genv_checked_n_r46a] is never
    computed; it keeps every arm of [genv_checked_n_r45a] in the same order,
    then the new pair, so every block the run 44 gate accepts keeps its
    run 44 model ([genv_checked_n_r45a_eq]).  The two pairs at [mvp_lx] and
    [mvp_lc] are kept, after the newest pair (see [mvp_env_okb_n_r44a]).
    All alternatives stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r46a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r46a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbd_okb rest kn md then true
     else if mvp_nested_frlitbd_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true else mvp_nested_frlc_okb rest kn md) && mvp_env_okb_n_r46a rest
  end.

(** Run 45 (D2): old implies new. *)
Lemma mvp_env_okb_n_r46a_of_r45a {cf : checker_flags} decls : mvp_env_okb_n_r45a decls -> mvp_env_okb_n_r46a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r46a mvp_env_okb_n_r45a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplitbd_okb rest kn md) eqn:ept; [reflexivity|].
  destruct (mvp_nested_frlitbd_okb rest kn md) eqn:ert; [reflexivity|].
  destruct (mvp_nested_fplitb_okb rest kn md) eqn:ep.
  { rewrite (mvp_nested_fplitbd_okb_of_fplitb _ _ _ ep) in ept. discriminate ept. }
  destruct (mvp_nested_frlitb_okb rest kn md) eqn:er.
  { rewrite (mvp_nested_frlitbd_okb_of_frlitb _ _ _ er) in ert. discriminate ert. }
  exact h1.
Qed.

Fixpoint genv_checked_n_r46a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r46a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r46a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else genv_frlitbd_step g rest kn md
  end.


(** The gate (run 46: the entry [mvp_cv_d2u] of the late oracle), frozen in
    run 47.  The pair
    at the newest instance is now evaluated at [mvp_hkcusxwnoplcitbde_on]
    ([mvp_ex] on; [mvp_nested_fplitbde_okb], [mvp_nested_frlitbde_okb]) and
    REPLACES the pair at [mvp_hkcusxwnoplcitbd_on] (standing rule of run 44):
    it accepts every block that pair accepts
    ([mvp_nested_fplitbde_okb_of_fplitbd],
    [mvp_nested_frlitbde_okb_of_frlitbd]), so a block the frozen gate
    [mvp_env_okb_n_r46a] accepts is accepted ([mvp_env_okb_n_r47a_of_r46a]).  The
    interpretation [genv_checked_n_r47a] is never computed; it keeps every arm of
    [genv_checked_n_r46a] in the same order, then the new pair, so every
    block the run 45 gate accepts keeps its run 45 model
    ([genv_checked_n_r46a_eq]).  The two pairs at [mvp_lx] and [mvp_lc] are
    kept, after the newest pair (see [mvp_env_okb_n_r44a]).  All
    alternatives stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r47a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r47a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbde_okb rest kn md then true
     else if mvp_nested_frlitbde_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true else mvp_nested_frlc_okb rest kn md) && mvp_env_okb_n_r47a rest
  end.

Fixpoint genv_checked_n_r47a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r47a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r47a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else genv_frlitbde_step g rest kn md
  end.

(** Run 46: old implies new. *)
Lemma mvp_env_okb_n_r47a_of_r46a {cf : checker_flags} decls : mvp_env_okb_n_r46a decls -> mvp_env_okb_n_r47a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r47a mvp_env_okb_n_r46a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplitbde_okb rest kn md) eqn:ept; [reflexivity|].
  destruct (mvp_nested_frlitbde_okb rest kn md) eqn:ert; [reflexivity|].
  destruct (mvp_nested_fplitbd_okb rest kn md) eqn:ep.
  { rewrite (mvp_nested_fplitbde_okb_of_fplitbd _ _ _ ep) in ept. discriminate ept. }
  destruct (mvp_nested_frlitbd_okb rest kn md) eqn:er.
  { rewrite (mvp_nested_frlitbde_okb_of_frlitbd _ _ _ er) in ert. discriminate ert. }
  exact h1.
Qed.


(** The gate (run 47: the result-index check reads the late oracle), frozen
    in run 49.  The
    pair at the newest instance is now evaluated at
    [mvp_hkcusxwnoplcitbder_on] ([mvp_rx] on; [mvp_nested_fplitbder_okb],
    [mvp_nested_frlitbder_okb]) and REPLACES the pair at
    [mvp_hkcusxwnoplcitbde_on] (standing rule of run 44): it accepts every
    block that pair accepts ([mvp_nested_fplitbder_okb_of_fplitbde],
    [mvp_nested_frlitbder_okb_of_frlitbde]), so a block the frozen gate
    [mvp_env_okb_n_r47a] accepts is accepted ([mvp_env_okb_n_r49a_of_r47a]).  The
    interpretation [genv_checked_n_r49a] is never computed; it keeps every arm of
    [genv_checked_n_r47a] in the same order, then the new pair, so every
    block the run 46 gate accepts keeps its run 46 model
    ([genv_checked_n_r47a_eq]).  The two pairs at [mvp_lx] and [mvp_lc] are
    kept, after the newest pair (see [mvp_env_okb_n_r44a]).  All
    alternatives stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r49a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r49a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbder_okb rest kn md then true
     else if mvp_nested_frlitbder_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true else mvp_nested_frlc_okb rest kn md) && mvp_env_okb_n_r49a rest
  end.

Fixpoint genv_checked_n_r49a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r49a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r49a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else if mvp_nested_frlitbde_okb rest kn md then genv_frlitbde_step g rest kn md
    else if mvp_nested_fplitbder_okb rest kn md then genv_fplitbder_step g rest kn md
    else genv_frlitbder_step g rest kn md
  end.

(** Run 47: old implies new. *)
Lemma mvp_env_okb_n_r49a_of_r47a {cf : checker_flags} decls : mvp_env_okb_n_r47a decls -> mvp_env_okb_n_r49a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r49a mvp_env_okb_n_r47a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplitbder_okb rest kn md) eqn:ept; [reflexivity|].
  destruct (mvp_nested_frlitbder_okb rest kn md) eqn:ert; [reflexivity|].
  destruct (mvp_nested_fplitbde_okb rest kn md) eqn:ep.
  { rewrite (mvp_nested_fplitbder_okb_of_fplitbde _ _ _ ep) in ept. discriminate ept. }
  destruct (mvp_nested_frlitbde_okb rest kn md) eqn:er.
  { rewrite (mvp_nested_frlitbder_okb_of_frlitbde _ _ _ er) in ert. discriminate ert. }
  exact h1.
Qed.


(** The gate of run 49, frozen in run 50 ([_r50a]): the live gate below with
    the run 49 pretest [mvp_gx_preb_r50a] on its last pair.  A block it
    accepts is accepted by the live gate, by the same arm and with the same
    model ([mvp_env_okb_n_of_r50a], [genv_checked_n_r50a_eq]).  Never computed
    by the development; the tests compare it with the live gate. *)
Fixpoint mvp_env_okb_n_r50a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r50a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbder_okb rest kn md then true
     else if mvp_nested_frlitbder_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fplitbderg_okb_r50a rest kn md then true else mvp_nested_frlitbderg_okb_r50a rest kn md) && mvp_env_okb_n_r50a rest
  end.

Fixpoint genv_checked_n_r50a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r50a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r50a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else if mvp_nested_frlitbde_okb rest kn md then genv_frlitbde_step g rest kn md
    else if mvp_nested_fplitbder_okb rest kn md then genv_fplitbder_step g rest kn md
    else if mvp_nested_frlitbder_okb rest kn md then genv_frlitbder_step g rest kn md
    else if mvp_nested_fplitbderg_okb_r50a rest kn md then genv_fplitbderg_step g rest kn md
    else genv_frlitbderg_step g rest kn md
  end.

Lemma mvp_env_okb_n_r50a_of_r49a {cf : checker_flags} decls : mvp_env_okb_n_r49a decls -> mvp_env_okb_n_r50a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r50a mvp_env_okb_n_r49a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplitbder_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlitbder_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
  rewrite h1. reflexivity.
Qed.

(** The gate of run 52, frozen in run 53 ([_r53a]; run 49, route G: a key argument that is a lambda over a lifted
    inner occurrence).  The run 47 gate [mvp_env_okb_n_r49a], then the pair
    at [mvp_hkcusxwnoplcitbderg_on] ([mvp_gx] on;
    [mvp_nested_fplitbderg_okb], [mvp_nested_frlitbderg_okb]), tried LAST:
    the switch changes the compiled text, so the pair cannot replace the
    run 47 pair (no superset lemma, as for [mvp_lx] and [mvp_lc]); a block
    the frozen gate accepts is accepted by the same arm, with the same
    model ([mvp_env_okb_n_r53a_of_r49a], [genv_checked_n_r53a_r49a_eq]).  The
    interpretation [genv_checked_n_r53a] is never computed; it keeps every arm
    of [genv_checked_n_r49a] in the same order, then the new pair.  All
    alternatives stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r53a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r53a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbder_okb rest kn md then true
     else if mvp_nested_frlitbder_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fplitbderg_okb rest kn md then true else mvp_nested_frlitbderg_okb rest kn md) && mvp_env_okb_n_r53a rest
  end.

Fixpoint genv_checked_n_r53a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r53a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r53a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else if mvp_nested_frlitbde_okb rest kn md then genv_frlitbde_step g rest kn md
    else if mvp_nested_fplitbder_okb rest kn md then genv_fplitbder_step g rest kn md
    else if mvp_nested_frlitbder_okb rest kn md then genv_frlitbder_step g rest kn md
    else if mvp_nested_fplitbderg_okb rest kn md then genv_fplitbderg_step g rest kn md
    else genv_frlitbderg_step g rest kn md
  end.

(** Run 50: the frozen run 49 gate implies the live one, with the same model. *)
Lemma mvp_env_okb_n_r53a_of_r50a {cf : checker_flags} decls : mvp_env_okb_n_r50a decls -> mvp_env_okb_n_r53a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r53a mvp_env_okb_n_r50a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r. move: h1.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplitbder_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlitbder_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
  intros h1. have hp := mvp_nested_r50a_pre _ _ _ h1.
  rewrite (mvp_nested_fplitbderg_okb_r50a_eq _ _ _ hp) (mvp_nested_frlitbderg_okb_r50a_eq _ _ _ hp). exact h1.
Qed.

Lemma genv_checked_n_r53a_r50a_eq {cf : checker_flags} decls : mvp_env_okb_n_r50a decls -> genv_checked_n_r53a decls = genv_checked_n_r50a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r50a genv_checked_n_r53a genv_checked_n_r50a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r50a genv_checked_n_r53a genv_checked_n_r50a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md) eqn:eu; [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md) eqn:es; [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md) eqn:ew; [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md) eqn:ep; [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md) eqn:er; [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md) eqn:epl; [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md) eqn:erl; [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md) eqn:eplc; [reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md) eqn:erlc; [reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbd_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitbd_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbde_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitbde_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbder_okb rest kn md) eqn:eptr; [reflexivity|].
    destruct (mvp_nested_frlitbder_okb rest kn md) eqn:ertr; [reflexivity|].
    move: h1. rewrite ?e0 ?e1 ?e2 ?eu ?es ?ew ?ep ?er ?eptr ?ertr ?epl ?erl ?eplc ?erlc. cbn [orb]. intros h1.
    rewrite (mvp_nested_fplitbderg_okb_r50a_eq _ _ _ (mvp_nested_r50a_pre _ _ _ h1)). reflexivity.
Qed.

(** Run 49: old implies new, and run 47 targets keep their model. *)
Lemma mvp_env_okb_n_r53a_of_r49a {cf : checker_flags} decls : mvp_env_okb_n_r49a decls -> mvp_env_okb_n_r53a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r53a mvp_env_okb_n_r49a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplitbder_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlitbder_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
  rewrite h1. reflexivity.
Qed.

Lemma genv_checked_n_r53a_r49a_eq {cf : checker_flags} decls : mvp_env_okb_n_r49a decls -> genv_checked_n_r53a decls = genv_checked_n_r49a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r49a genv_checked_n_r53a genv_checked_n_r49a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r49a genv_checked_n_r53a genv_checked_n_r49a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md) eqn:eu; [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md) eqn:es; [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md) eqn:ew; [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md) eqn:ep; [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md) eqn:er; [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md) eqn:epl; [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md) eqn:erl; [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md) eqn:eplc; [reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md) eqn:erlc; [reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbd_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitbd_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbde_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitbde_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbder_okb rest kn md) eqn:eptr; [reflexivity|].
    destruct (mvp_nested_frlitbder_okb rest kn md) eqn:ertr; [reflexivity|].
    exfalso. move: h1. rewrite ?e0 ?e1 ?e2 ?eu ?es ?ew ?ep ?er ?eptr ?ertr ?epl ?erl ?eplc ?erlc. discriminate.
Qed.

Lemma mvp_env_okb_n_r53a_of_r47a {cf : checker_flags} decls : mvp_env_okb_n_r47a decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r49a _ (mvp_env_okb_n_r49a_of_r47a _ h)). Qed.

Lemma mvp_env_okb_n_r53a_of_r46a {cf : checker_flags} decls : mvp_env_okb_n_r46a decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r47a _ (mvp_env_okb_n_r47a_of_r46a _ h)). Qed.

Lemma genv_checked_n_r53a_r47a_eq {cf : checker_flags} decls : mvp_env_okb_n_r47a decls -> genv_checked_n_r53a decls = genv_checked_n_r47a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r47a genv_checked_n_r53a genv_checked_n_r47a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r47a genv_checked_n_r53a genv_checked_n_r47a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md) eqn:eu; [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md) eqn:es; [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md) eqn:ew; [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md) eqn:ep; [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md) eqn:er; [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md) eqn:epl; [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md) eqn:erl; [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md) eqn:eplc; [reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md) eqn:erlc; [reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbd_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitbd_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbde_okb rest kn md) eqn:epte; [reflexivity|].
    destruct (mvp_nested_frlitbde_okb rest kn md) eqn:erte; [reflexivity|].
    exfalso. move: h1. rewrite ?e0 ?e1 ?e2 ?eu ?es ?ew ?ep ?er ?epte ?erte ?epl ?erl ?eplc ?erlc. discriminate.
Qed.

Lemma mvp_env_okb_n_r53a_of_r45a {cf : checker_flags} decls : mvp_env_okb_n_r45a decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r46a _ (mvp_env_okb_n_r46a_of_r45a _ h)). Qed.

Lemma genv_checked_n_r53a_r46a_eq {cf : checker_flags} decls : mvp_env_okb_n_r46a decls -> genv_checked_n_r53a decls = genv_checked_n_r46a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r46a genv_checked_n_r53a genv_checked_n_r46a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r46a genv_checked_n_r53a genv_checked_n_r46a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md) eqn:eu; [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md) eqn:es; [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md) eqn:ew; [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md) eqn:ep; [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md) eqn:er; [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md) eqn:epl; [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md) eqn:erl; [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md) eqn:eplc; [reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md) eqn:erlc; [reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitbd_okb rest kn md) eqn:eptd; [reflexivity|].
    destruct (mvp_nested_frlitbd_okb rest kn md) eqn:ertd; [reflexivity|].
    exfalso. move: h1. rewrite ?e0 ?e1 ?e2 ?eu ?es ?ew ?ep ?er ?eptd ?ertd ?epl ?erl ?eplc ?erlc. discriminate.
Qed.

Lemma mvp_env_okb_n_r53a_of_r44a {cf : checker_flags} decls : mvp_env_okb_n_r44a decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r45a _ (mvp_env_okb_n_r45a_of_r44a _ h)). Qed.

Lemma genv_checked_n_r53a_r45a_eq {cf : checker_flags} decls : mvp_env_okb_n_r45a decls -> genv_checked_n_r53a decls = genv_checked_n_r45a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r45a genv_checked_n_r53a genv_checked_n_r45a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r45a genv_checked_n_r53a genv_checked_n_r45a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md) eqn:eu; [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md) eqn:es; [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md) eqn:ew; [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md) eqn:ep; [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md) eqn:er; [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md) eqn:epl; [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md) eqn:erl; [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md) eqn:eplc; [reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md) eqn:erlc; [reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md) eqn:eptb; [reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md) eqn:ertb; [reflexivity|].
    exfalso. move: h1. rewrite ?e0 ?e1 ?e2 ?eu ?es ?ew ?ep ?er ?eptb ?ertb ?epl ?erl ?eplc ?erlc. discriminate.
Qed.

Lemma mvp_env_okb_n_r53a_of_r43 {cf : checker_flags} decls : mvp_env_okb_n_r43 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r44a _ (mvp_env_okb_n_r44a_of_r43 _ h)). Qed.

Lemma genv_checked_n_r53a_r43_eq {cf : checker_flags} decls : mvp_env_okb_n_r43 decls -> genv_checked_n_r53a decls = genv_checked_n_r43 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r43 genv_checked_n_r53a genv_checked_n_r43]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r43 genv_checked_n_r53a genv_checked_n_r43]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
    have hr : mvp_nested_frlit_okb rest kn md = true := h1. rewrite hr. reflexivity.
Qed.

(** Run 43: old implies new, and run 42 targets keep their model (stated at
    the frozen run 43 gate since run 44). *)
Lemma mvp_env_okb_n_r43_of_r42 {cf : checker_flags} decls : mvp_env_okb_n_r42 decls -> mvp_env_okb_n_r43 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r43 mvp_env_okb_n_r42]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
  rewrite h1. reflexivity.
Qed.

Lemma genv_checked_n_r43_r42_eq {cf : checker_flags} decls : mvp_env_okb_n_r42 decls -> genv_checked_n_r43 decls = genv_checked_n_r42 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r42 genv_checked_n_r43 genv_checked_n_r42]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r42 genv_checked_n_r43 genv_checked_n_r42]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
    have hr : mvp_nested_frli_okb rest kn md = true := h1. rewrite hr. reflexivity.
Qed.

(** The run 42 links, restated at the run 44 gate through the run 43 one. *)
Lemma mvp_env_okb_n_r53a_of_r42 {cf : checker_flags} decls : mvp_env_okb_n_r42 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r43 _ (mvp_env_okb_n_r43_of_r42 _ h)). Qed.

Lemma genv_checked_n_r53a_r42_eq {cf : checker_flags} decls : mvp_env_okb_n_r42 decls -> genv_checked_n_r53a decls = genv_checked_n_r42 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r43_eq _ (mvp_env_okb_n_r43_of_r42 _ h)). exact (genv_checked_n_r43_r42_eq _ h). Qed.

(** Run 42: old implies new, and run 41 targets keep their model (stated at
    the frozen run 42 gate since run 43). *)
Lemma mvp_env_okb_n_r42_of_r41 {cf : checker_flags} decls : mvp_env_okb_n_r41 decls -> mvp_env_okb_n_r42 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r42 mvp_env_okb_n_r41]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
  rewrite h1. reflexivity.
Qed.

Lemma genv_checked_n_r42_r41_eq {cf : checker_flags} decls : mvp_env_okb_n_r41 decls -> genv_checked_n_r42 decls = genv_checked_n_r41 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r41 genv_checked_n_r42 genv_checked_n_r41]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r41 genv_checked_n_r42 genv_checked_n_r41]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
    have hr : mvp_nested_frlc_okb rest kn md = true := h1. rewrite hr. reflexivity.
Qed.

(** The run 41 links, restated at the run 43 gate through the run 42 one. *)
Lemma mvp_env_okb_n_r53a_of_r41 {cf : checker_flags} decls : mvp_env_okb_n_r41 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r42 _ (mvp_env_okb_n_r42_of_r41 _ h)). Qed.

Lemma genv_checked_n_r53a_r41_eq {cf : checker_flags} decls : mvp_env_okb_n_r41 decls -> genv_checked_n_r53a decls = genv_checked_n_r41 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r42_eq _ (mvp_env_okb_n_r42_of_r41 _ h)). exact (genv_checked_n_r42_r41_eq _ h). Qed.

(** Run 41: old implies new, and run 39 targets keep their model. *)
Lemma mvp_env_okb_n_r41_of_r39 {cf : checker_flags} decls : mvp_env_okb_n_r39 decls -> mvp_env_okb_n_r41 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r41 mvp_env_okb_n_r39]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
  rewrite h1. reflexivity.
Qed.

Lemma genv_checked_n_r41_r39_eq {cf : checker_flags} decls : mvp_env_okb_n_r39 decls -> genv_checked_n_r41 decls = genv_checked_n_r39 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r39 genv_checked_n_r41 genv_checked_n_r39]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r39 genv_checked_n_r41 genv_checked_n_r39]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
    have hr : mvp_nested_frl_okb rest kn md = true := h1. rewrite hr. reflexivity.
Qed.

(** The run 39 links, restated at the run 42 gate through the run 41 one. *)
Lemma mvp_env_okb_n_r53a_of_r39 {cf : checker_flags} decls : mvp_env_okb_n_r39 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r41 _ (mvp_env_okb_n_r41_of_r39 _ h)). Qed.

Lemma genv_checked_n_r53a_r39_eq {cf : checker_flags} decls : mvp_env_okb_n_r39 decls -> genv_checked_n_r53a decls = genv_checked_n_r39 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r41_eq _ (mvp_env_okb_n_r41_of_r39 _ h)). exact (genv_checked_n_r41_r39_eq _ h). Qed.

(** Run 39: old implies new, and run 36 targets keep their model. *)
Lemma mvp_env_okb_n_r39_of_r36 {cf : checker_flags} decls : mvp_env_okb_n_r36 decls -> mvp_env_okb_n_r39 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r39 mvp_env_okb_n_r36]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
  rewrite h1. reflexivity.
Qed.

Lemma genv_checked_n_r39_r36_eq {cf : checker_flags} decls : mvp_env_okb_n_r36 decls -> genv_checked_n_r39 decls = genv_checked_n_r36 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r36 genv_checked_n_r39 genv_checked_n_r36]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r36 genv_checked_n_r39 genv_checked_n_r36]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:e0; [reflexivity|].
    destruct (mvp_nested_f_okb rest kn md) eqn:e1; [reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md) eqn:e2; [reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
    have hr : mvp_nested_fr_okb rest kn md = true := h1. rewrite hr. reflexivity.
Qed.

(** The run 36 links, restated at the run 41 gate through the run 39 one. *)
Lemma mvp_env_okb_n_r53a_of_r36 {cf : checker_flags} decls : mvp_env_okb_n_r36 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r39 _ (mvp_env_okb_n_r39_of_r36 _ h)). Qed.

Lemma genv_checked_n_r53a_r36_eq {cf : checker_flags} decls : mvp_env_okb_n_r36 decls -> genv_checked_n_r53a decls = genv_checked_n_r36 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r39_eq _ (mvp_env_okb_n_r39_of_r36 _ h)). exact (genv_checked_n_r39_r36_eq _ h). Qed.

(** The run 35 links, restated at the run 39 gate through the run 36 one. *)
Lemma mvp_env_okb_n_r53a_of_r35 {cf : checker_flags} decls : mvp_env_okb_n_r35 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r36 _ (mvp_env_okb_n_r36_of_r35 _ h)). Qed.

Lemma genv_checked_n_r53a_r35_eq {cf : checker_flags} decls : mvp_env_okb_n_r35 decls -> genv_checked_n_r53a decls = genv_checked_n_r35 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r36_eq _ (mvp_env_okb_n_r36_of_r35 _ h)). exact (genv_checked_n_r36_r35_eq _ h). Qed.

(** The earlier links, restated at the run 36 gate through the run 35 one. *)
Lemma mvp_env_okb_n_r53a_of_r34 {cf : checker_flags} decls : mvp_env_okb_n_r34 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r34 _ h)). Qed.

Lemma genv_checked_n_r53a_r34_eq {cf : checker_flags} decls : mvp_env_okb_n_r34 decls -> genv_checked_n_r53a decls = genv_checked_n_r34 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r34 _ h)). exact (genv_checked_n_r35_r34_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r33 {cf : checker_flags} decls : mvp_env_okb_n_r33 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r33 _ h)). Qed.

Lemma genv_checked_n_r53a_r33_eq {cf : checker_flags} decls : mvp_env_okb_n_r33 decls -> genv_checked_n_r53a decls = genv_checked_n_r33 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r33 _ h)). exact (genv_checked_n_r35_r33_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r32 {cf : checker_flags} decls : mvp_env_okb_n_r32 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r32 _ h)). Qed.

Lemma genv_checked_n_r53a_r32_eq {cf : checker_flags} decls : mvp_env_okb_n_r32 decls -> genv_checked_n_r53a decls = genv_checked_n_r32 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r32 _ h)). exact (genv_checked_n_r35_r32_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r31 {cf : checker_flags} decls : mvp_env_okb_n_r31 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r31 _ h)). Qed.

Lemma genv_checked_n_r53a_r31_eq {cf : checker_flags} decls : mvp_env_okb_n_r31 decls -> genv_checked_n_r53a decls = genv_checked_n_r31 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r31 _ h)). exact (genv_checked_n_r35_r31_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r30 {cf : checker_flags} decls : mvp_env_okb_n_r30 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r30 _ h)). Qed.

Lemma genv_checked_n_r53a_r30_eq {cf : checker_flags} decls : mvp_env_okb_n_r30 decls -> genv_checked_n_r53a decls = genv_checked_n_r30 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r30 _ h)). exact (genv_checked_n_r35_r30_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r29 {cf : checker_flags} decls : mvp_env_okb_n_r29 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r29 _ h)). Qed.

Lemma genv_checked_n_r53a_r29_eq {cf : checker_flags} decls : mvp_env_okb_n_r29 decls -> genv_checked_n_r53a decls = genv_checked_n_r29 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r29 _ h)). exact (genv_checked_n_r35_r29_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r27 {cf : checker_flags} decls : mvp_env_okb_n_r27 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r27 _ h)). Qed.

Lemma genv_checked_n_r53a_r27_eq {cf : checker_flags} decls : mvp_env_okb_n_r27 decls -> genv_checked_n_r53a decls = genv_checked_n_r27 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r27 _ h)). exact (genv_checked_n_r35_r27_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r25 {cf : checker_flags} decls : mvp_env_okb_n_r25 decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r25 _ h)). Qed.

Lemma genv_checked_n_r53a_r25_eq {cf : checker_flags} decls : mvp_env_okb_n_r25 decls -> genv_checked_n_r53a decls = genv_checked_n_r25 decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r25 _ h)). exact (genv_checked_n_r35_r25_eq _ h). Qed.

Lemma mvp_env_okb_n_r53a_of_r22 {cf : checker_flags} decls : mvp_env_okb_n_r22 (orc := orc) ncs decls -> mvp_env_okb_n_r53a decls.
Proof. intros h. exact (mvp_env_okb_n_r53a_of_r35 _ (mvp_env_okb_n_r35_of_r22 _ h)). Qed.

Lemma genv_checked_n_r53a_r22_eq {cf : checker_flags} decls : mvp_env_okb_n_r22 (orc := orc) ncs decls ->
  genv_checked_n_r53a decls = genv_checked_n_r22 (orc := orc) ncs decls.
Proof. intros h. rewrite (genv_checked_n_r53a_r35_eq _ (mvp_env_okb_n_r35_of_r22 _ h)). exact (genv_checked_n_r35_r22_eq _ h). Qed.

(** The gate of run 53/54, frozen in run 55 ([_r55a]). Run 53, fix 1: the frozen run 52 gate [mvp_env_okb_n_r53a]
    with its last pair (run 49, [mvp_gx] on) replaced by the same pair at
    [mvp_hkcusxwnoplcitbdergy_on] ([mvp_yx] on), which accepts every block
    the run 49 pair accepts.  [genv_checked_n_r55a] (never computed) keeps every
    arm of [genv_checked_n_r53a] in the same order, then the new pair, so a
    block the frozen gate accepts keeps its model
    ([mvp_env_okb_n_r55a_of_r53a], [genv_checked_n_r55a_r53a_eq]).  All alternatives
    stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r55a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r55a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbder_okb rest kn md then true
     else if mvp_nested_frlitbder_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fplitbdergy_okb rest kn md then true else mvp_nested_frlitbdergy_okb rest kn md) && mvp_env_okb_n_r55a rest
  end.

Fixpoint genv_checked_n_r55a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r55a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r55a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else if mvp_nested_frlitbde_okb rest kn md then genv_frlitbde_step g rest kn md
    else if mvp_nested_fplitbder_okb rest kn md then genv_fplitbder_step g rest kn md
    else if mvp_nested_frlitbder_okb rest kn md then genv_frlitbder_step g rest kn md
    else if mvp_nested_fplitbderg_okb rest kn md then genv_fplitbderg_step g rest kn md
    else if mvp_nested_frlitbderg_okb rest kn md then genv_frlitbderg_step g rest kn md
    else if mvp_nested_fplitbdergy_okb rest kn md then genv_fplitbdergy_step g rest kn md
    else genv_frlitbdergy_step g rest kn md
  end.


(** Run 53: the frozen run 52 gate implies the live one, with the same model. *)
Lemma mvp_env_okb_n_r55a_of_r53a {cf : checker_flags} decls : mvp_env_okb_n_r53a decls -> mvp_env_okb_n_r55a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r55a mvp_env_okb_n_r53a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r. move: h1.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplitbder_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frlitbder_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frlc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplitbderg_okb rest kn md) eqn:e1.
  - intros _. rewrite (mvp_nested_fplitbdergy_okb_of_fplitbderg _ _ _ e1). reflexivity.
  - destruct (mvp_nested_fplitbdergy_okb rest kn md); [intros _; reflexivity|]. exact (mvp_nested_frlitbdergy_okb_of_frlitbderg _ _ _).
Qed.

Lemma genv_checked_n_r55a_r53a_eq {cf : checker_flags} decls : mvp_env_okb_n_r53a decls -> genv_checked_n_r55a decls = genv_checked_n_r53a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r53a genv_checked_n_r55a genv_checked_n_r53a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r53a genv_checked_n_r55a genv_checked_n_r53a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_nested_frlitbderg_okb rest kn md) eqn:e1; [reflexivity|].
    move: h1.
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbd_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbd_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbde_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbde_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbder_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbder_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbderg_okb rest kn md); [intros _; reflexivity|].
    intros h. discriminate h.
Qed.

(** The gate of run 55-57, frozen in run 58 ([_r58a]). Run 55: the frozen run 53 gate [mvp_env_okb_n_r55a] with its
    last pair (run 53, [mvp_yx] on) replaced by the same pair at
    [mvp_hkcusxwnoplcitbdergya_on] ([mvp_ax] on), which accepts every block
    the run 53 pair accepts.  [genv_checked_n_r58a] (never computed) keeps every
    arm of [genv_checked_n_r55a] in the same order, then the new pair, so a
    block the frozen gate accepts keeps its model
    ([mvp_env_okb_n_r58a_of_r55a], [genv_checked_n_r58a_r55a_eq]).  All alternatives
    stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n_r58a {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r58a rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbder_okb rest kn md then true
     else if mvp_nested_frlitbder_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fplitbdergya_okb rest kn md then true else mvp_nested_frlitbdergya_okb rest kn md) && mvp_env_okb_n_r58a rest
  end.

Fixpoint genv_checked_n_r58a {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r58a rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r58a rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else if mvp_nested_frlitbde_okb rest kn md then genv_frlitbde_step g rest kn md
    else if mvp_nested_fplitbder_okb rest kn md then genv_fplitbder_step g rest kn md
    else if mvp_nested_frlitbder_okb rest kn md then genv_frlitbder_step g rest kn md
    else if mvp_nested_fplitbderg_okb rest kn md then genv_fplitbderg_step g rest kn md
    else if mvp_nested_frlitbderg_okb rest kn md then genv_frlitbderg_step g rest kn md
    else if mvp_nested_fplitbdergy_okb rest kn md then genv_fplitbdergy_step g rest kn md
    else if mvp_nested_frlitbdergy_okb rest kn md then genv_frlitbdergy_step g rest kn md
    else if mvp_nested_fplitbdergya_okb rest kn md then genv_fplitbdergya_step g rest kn md
    else genv_frlitbdergya_step g rest kn md
  end.


(** Run 55: the frozen run 53 gate implies the run 55 one, with the same model. *)
Lemma mvp_env_okb_n_r58a_of_r55a {cf : checker_flags} decls : mvp_env_okb_n_r55a decls -> mvp_env_okb_n_r58a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n_r58a mvp_env_okb_n_r55a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r. move: h1.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplitbder_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frlitbder_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frlc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplitbdergy_okb rest kn md) eqn:e1.
  - intros _. rewrite (mvp_nested_fplitbdergya_okb_of_fplitbdergy _ _ _ e1). reflexivity.
  - destruct (mvp_nested_fplitbdergya_okb rest kn md); [intros _; reflexivity|]. exact (mvp_nested_frlitbdergya_okb_of_frlitbdergy _ _ _).
Qed.

Lemma genv_checked_n_r58a_r55a_eq {cf : checker_flags} decls : mvp_env_okb_n_r55a decls -> genv_checked_n_r58a decls = genv_checked_n_r55a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r55a genv_checked_n_r58a genv_checked_n_r55a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r55a genv_checked_n_r58a genv_checked_n_r55a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_nested_frlitbdergy_okb rest kn md) eqn:e1.
    { destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
      destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitb_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitb_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbd_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbd_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbde_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbde_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbder_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbder_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbderg_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbderg_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbdergy_okb rest kn md); [reflexivity|].
      reflexivity. }
    move: h1.
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbd_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbd_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbde_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbde_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbder_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbder_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbderg_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbderg_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbdergy_okb rest kn md); [intros _; reflexivity|].
    intros h. discriminate h.
Qed.

(** The gate (run 58): the frozen run 55 gate [mvp_env_okb_n_r58a] with its
    last pair (run 55, [mvp_ax] on) replaced by the same pair at
    [mvp_hkcusxwnoplcitbdergyaf_on] ([mvp_fx] on), which accepts every block
    the run 55 pair accepts.  [genv_checked_n] (never computed) keeps every
    arm of [genv_checked_n_r58a] in the same order, then the new pair, so a
    block the frozen gate accepts keeps its model
    ([mvp_env_okb_n_of_r58a], [genv_checked_n_r58a_eq]).  All alternatives
    stay under explicit [if]s. *)
Fixpoint mvp_env_okb_n {cf : checker_flags} (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n rest
  | (kn, InductiveDecl md) :: rest =>
    (if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbder_okb rest kn md then true
     else if mvp_nested_frlitbder_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fplitbdergyaf_okb rest kn md then true else mvp_nested_frlitbdergyaf_okb rest kn md) && mvp_env_okb_n rest
  end.

Fixpoint genv_checked_n {cf : checker_flags} (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else if mvp_nested_frlitbde_okb rest kn md then genv_frlitbde_step g rest kn md
    else if mvp_nested_fplitbder_okb rest kn md then genv_fplitbder_step g rest kn md
    else if mvp_nested_frlitbder_okb rest kn md then genv_frlitbder_step g rest kn md
    else if mvp_nested_fplitbderg_okb rest kn md then genv_fplitbderg_step g rest kn md
    else if mvp_nested_frlitbderg_okb rest kn md then genv_frlitbderg_step g rest kn md
    else if mvp_nested_fplitbdergy_okb rest kn md then genv_fplitbdergy_step g rest kn md
    else if mvp_nested_frlitbdergy_okb rest kn md then genv_frlitbdergy_step g rest kn md
    else if mvp_nested_fplitbdergya_okb rest kn md then genv_fplitbdergya_step g rest kn md
    else if mvp_nested_frlitbdergya_okb rest kn md then genv_frlitbdergya_step g rest kn md
    else if mvp_nested_fplitbdergyaf_okb rest kn md then genv_fplitbdergyaf_step g rest kn md
    else genv_frlitbdergyaf_step g rest kn md
  end.

(** Run 151: the inductive step of the gate and of its interpretation, at
    an arbitrary interpretation [g] of the base (the bodies of the two
    fixpoints above, which are unchanged; [mvp_env_okb_n_ind] and
    [genv_checked_n_ind] hold by [eq_refl]).  [nested_env_step_n] below is
    the model of one accepted step over any model of the base. *)
Definition mvp_block_okb_nx {cf : checker_flags} (rest : global_declarations) (kn : kername)
  (md : mutual_inductive_body) : bool :=
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md
     then true else if mvp_nested_fu_okb rest kn md then true
     else if mvp_nested_fs_okb rest kn md then true
     else if mvp_nested_fw_okb rest kn md then true
     else if mvp_nested_fp_okb rest kn md then true
     else if mvp_nested_fr_okb rest kn md then true
     else if mvp_nested_fplitbder_okb rest kn md then true
     else if mvp_nested_frlitbder_okb rest kn md then true
     else if mvp_nested_fpl_okb rest kn md then true
     else if mvp_nested_frl_okb rest kn md then true
     else if mvp_nested_fplc_okb rest kn md then true
     else if mvp_nested_frlc_okb rest kn md then true
     else if mvp_nested_fplitbdergyaf_okb rest kn md then true else mvp_nested_frlitbdergyaf_okb rest kn md.

Definition genv_step_nx {cf : checker_flags} (g : genv) (rest : global_declarations) (kn : kername)
  (md : mutual_inductive_body) : genv :=
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else if mvp_nested_f_okb rest kn md then genv_f_step g rest kn md
    else if mvp_nested_fc_okb rest kn md then genv_fc_step g rest kn md
    else if mvp_nested_fu_okb rest kn md then genv_fu_step g rest kn md
    else if mvp_nested_fs_okb rest kn md then genv_fs_step g rest kn md
    else if mvp_nested_fw_okb rest kn md then genv_fw_step g rest kn md
    else if mvp_nested_fa_okb rest kn md then genv_fa_step g rest kn md
    else if mvp_nested_fe_okb rest kn md then genv_fe_step g rest kn md
    else if mvp_nested_fo_okb rest kn md then genv_fo_step g rest kn md
    else if mvp_nested_fq_okb rest kn md then genv_fq_step g rest kn md
    else if mvp_nested_fp_okb rest kn md then genv_fp_step g rest kn md
    else if mvp_nested_fr_okb rest kn md then genv_fr_step g rest kn md
    else if mvp_nested_fpl_okb rest kn md then genv_fpl_step g rest kn md
    else if mvp_nested_frl_okb rest kn md then genv_frl_step g rest kn md
    else if mvp_nested_fplc_okb rest kn md then genv_fplc_step g rest kn md
    else if mvp_nested_frlc_okb rest kn md then genv_frlc_step g rest kn md
    else if mvp_nested_fpli_okb rest kn md then genv_fpli_step g rest kn md
    else if mvp_nested_frli_okb rest kn md then genv_frli_step g rest kn md
    else if mvp_nested_fplit_okb rest kn md then genv_fplit_step g rest kn md
    else if mvp_nested_frlit_okb rest kn md then genv_frlit_step g rest kn md
    else if mvp_nested_fplitb_okb rest kn md then genv_fplitb_step g rest kn md
    else if mvp_nested_frlitb_okb rest kn md then genv_frlitb_step g rest kn md
    else if mvp_nested_fplitbd_okb rest kn md then genv_fplitbd_step g rest kn md
    else if mvp_nested_frlitbd_okb rest kn md then genv_frlitbd_step g rest kn md
    else if mvp_nested_fplitbde_okb rest kn md then genv_fplitbde_step g rest kn md
    else if mvp_nested_frlitbde_okb rest kn md then genv_frlitbde_step g rest kn md
    else if mvp_nested_fplitbder_okb rest kn md then genv_fplitbder_step g rest kn md
    else if mvp_nested_frlitbder_okb rest kn md then genv_frlitbder_step g rest kn md
    else if mvp_nested_fplitbderg_okb rest kn md then genv_fplitbderg_step g rest kn md
    else if mvp_nested_frlitbderg_okb rest kn md then genv_frlitbderg_step g rest kn md
    else if mvp_nested_fplitbdergy_okb rest kn md then genv_fplitbdergy_step g rest kn md
    else if mvp_nested_frlitbdergy_okb rest kn md then genv_frlitbdergy_step g rest kn md
    else if mvp_nested_fplitbdergya_okb rest kn md then genv_fplitbdergya_step g rest kn md
    else if mvp_nested_frlitbdergya_okb rest kn md then genv_frlitbdergya_step g rest kn md
    else if mvp_nested_fplitbdergyaf_okb rest kn md then genv_fplitbdergyaf_step g rest kn md
    else genv_frlitbdergyaf_step g rest kn md.

Lemma mvp_env_okb_n_ind {cf : checker_flags} rest kn md :
  mvp_env_okb_n ((kn, InductiveDecl md) :: rest) = mvp_block_okb_nx rest kn md && mvp_env_okb_n rest.
Proof. reflexivity. Qed.

Lemma genv_checked_n_ind {cf : checker_flags} rest kn md :
  genv_checked_n ((kn, InductiveDecl md) :: rest) = genv_step_nx (genv_checked_n rest) rest kn md.
Proof. reflexivity. Qed.


(** Run 58: the frozen run 55 gate implies the live one, with the same model. *)
Lemma mvp_env_okb_n_of_r58a {cf : checker_flags} decls : mvp_env_okb_n_r58a decls -> mvp_env_okb_n decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn [mvp_env_okb_n mvp_env_okb_n_r58a]; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r. move: h1.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md || mvp_nested_fc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fu_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fs_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fw_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fp_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fr_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplitbder_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frlitbder_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fpl_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frl_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_frlc_okb rest kn md); [intros _; reflexivity|].
  destruct (mvp_nested_fplitbdergya_okb rest kn md) eqn:e1.
  - intros _. rewrite (mvp_nested_fplitbdergyaf_okb_of_fplitbdergya _ _ _ e1). reflexivity.
  - destruct (mvp_nested_fplitbdergyaf_okb rest kn md); [intros _; reflexivity|]. exact (mvp_nested_frlitbdergyaf_okb_of_frlitbdergya _ _ _).
Qed.

Lemma genv_checked_n_r58a_eq {cf : checker_flags} decls : mvp_env_okb_n_r58a decls -> genv_checked_n decls = genv_checked_n_r58a decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r58a genv_checked_n genv_checked_n_r58a]. intros h. rewrite (IH h). reflexivity.
  - cbn [mvp_env_okb_n_r58a genv_checked_n genv_checked_n_r58a]. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_nested_frlitbdergya_okb rest kn md) eqn:e1.
    { destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [reflexivity|].
      destruct (mvp_nested_f_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fc_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fu_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fs_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fw_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fa_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fe_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fo_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fq_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fp_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fr_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fpl_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frl_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplc_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlc_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fpli_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frli_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplit_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlit_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitb_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitb_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbd_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbd_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbde_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbde_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbder_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbder_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbderg_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbderg_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbdergy_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_frlitbdergy_okb rest kn md); [reflexivity|].
      destruct (mvp_nested_fplitbdergya_okb rest kn md); [reflexivity|].
      reflexivity. }
    move: h1.
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_f_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fu_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fs_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fw_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fa_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fe_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fo_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fq_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fp_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fr_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fpl_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frl_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlc_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fpli_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frli_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplit_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlit_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitb_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitb_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbd_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbd_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbde_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbde_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbder_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbder_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbderg_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbderg_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbdergy_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_frlitbdergy_okb rest kn md); [intros _; reflexivity|].
    destruct (mvp_nested_fplitbdergya_okb rest kn md); [intros _; reflexivity|].
    intros h. discriminate h.
Qed.

(** Run 58: the run 55 links restated at the live gate. *)
Lemma mvp_env_okb_n_of_r55a {cf : checker_flags} decls : mvp_env_okb_n_r55a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r58a _ (mvp_env_okb_n_r58a_of_r55a _ h)). Qed.

Lemma genv_checked_n_r55a_eq {cf : checker_flags} decls : mvp_env_okb_n_r55a decls -> genv_checked_n decls = genv_checked_n_r55a decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r58a_eq _ (mvp_env_okb_n_r58a_of_r55a _ h)) (genv_checked_n_r58a_r55a_eq _ h)). Qed.

(** Run 55: the run 53 links restated at the live gate. *)
Lemma mvp_env_okb_n_of_r53a {cf : checker_flags} decls : mvp_env_okb_n_r53a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r55a _ (mvp_env_okb_n_r55a_of_r53a _ h)). Qed.

Lemma genv_checked_n_r53a_eq {cf : checker_flags} decls : mvp_env_okb_n_r53a decls -> genv_checked_n decls = genv_checked_n_r53a decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r55a_eq _ (mvp_env_okb_n_r55a_of_r53a _ h)) (genv_checked_n_r55a_r53a_eq _ h)). Qed.

(** Run 53: the links of the earlier frozen gates, restated at the live gate. *)
Lemma mvp_env_okb_n_of_r50a {cf : checker_flags} decls : mvp_env_okb_n_r50a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r50a _ h)). Qed.

Lemma genv_checked_n_r50a_eq {cf : checker_flags} decls : mvp_env_okb_n_r50a decls -> genv_checked_n decls = genv_checked_n_r50a decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r50a _ h)) (genv_checked_n_r53a_r50a_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r49a {cf : checker_flags} decls : mvp_env_okb_n_r49a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r49a _ h)). Qed.

Lemma genv_checked_n_r49a_eq {cf : checker_flags} decls : mvp_env_okb_n_r49a decls -> genv_checked_n decls = genv_checked_n_r49a decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r49a _ h)) (genv_checked_n_r53a_r49a_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r47a {cf : checker_flags} decls : mvp_env_okb_n_r47a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r47a _ h)). Qed.

Lemma mvp_env_okb_n_of_r46a {cf : checker_flags} decls : mvp_env_okb_n_r46a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r46a _ h)). Qed.

Lemma genv_checked_n_r47a_eq {cf : checker_flags} decls : mvp_env_okb_n_r47a decls -> genv_checked_n decls = genv_checked_n_r47a decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r47a _ h)) (genv_checked_n_r53a_r47a_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r45a {cf : checker_flags} decls : mvp_env_okb_n_r45a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r45a _ h)). Qed.

Lemma genv_checked_n_r46a_eq {cf : checker_flags} decls : mvp_env_okb_n_r46a decls -> genv_checked_n decls = genv_checked_n_r46a decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r46a _ h)) (genv_checked_n_r53a_r46a_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r44a {cf : checker_flags} decls : mvp_env_okb_n_r44a decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r44a _ h)). Qed.

Lemma genv_checked_n_r45a_eq {cf : checker_flags} decls : mvp_env_okb_n_r45a decls -> genv_checked_n decls = genv_checked_n_r45a decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r45a _ h)) (genv_checked_n_r53a_r45a_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r43 {cf : checker_flags} decls : mvp_env_okb_n_r43 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r43 _ h)). Qed.

Lemma genv_checked_n_r43_eq {cf : checker_flags} decls : mvp_env_okb_n_r43 decls -> genv_checked_n decls = genv_checked_n_r43 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r43 _ h)) (genv_checked_n_r53a_r43_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r42 {cf : checker_flags} decls : mvp_env_okb_n_r42 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r42 _ h)). Qed.

Lemma genv_checked_n_r42_eq {cf : checker_flags} decls : mvp_env_okb_n_r42 decls -> genv_checked_n decls = genv_checked_n_r42 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r42 _ h)) (genv_checked_n_r53a_r42_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r41 {cf : checker_flags} decls : mvp_env_okb_n_r41 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r41 _ h)). Qed.

Lemma genv_checked_n_r41_eq {cf : checker_flags} decls : mvp_env_okb_n_r41 decls -> genv_checked_n decls = genv_checked_n_r41 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r41 _ h)) (genv_checked_n_r53a_r41_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r39 {cf : checker_flags} decls : mvp_env_okb_n_r39 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r39 _ h)). Qed.

Lemma genv_checked_n_r39_eq {cf : checker_flags} decls : mvp_env_okb_n_r39 decls -> genv_checked_n decls = genv_checked_n_r39 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r39 _ h)) (genv_checked_n_r53a_r39_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r36 {cf : checker_flags} decls : mvp_env_okb_n_r36 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r36 _ h)). Qed.

Lemma genv_checked_n_r36_eq {cf : checker_flags} decls : mvp_env_okb_n_r36 decls -> genv_checked_n decls = genv_checked_n_r36 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r36 _ h)) (genv_checked_n_r53a_r36_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r35 {cf : checker_flags} decls : mvp_env_okb_n_r35 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r35 _ h)). Qed.

Lemma genv_checked_n_r35_eq {cf : checker_flags} decls : mvp_env_okb_n_r35 decls -> genv_checked_n decls = genv_checked_n_r35 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r35 _ h)) (genv_checked_n_r53a_r35_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r34 {cf : checker_flags} decls : mvp_env_okb_n_r34 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r34 _ h)). Qed.

Lemma genv_checked_n_r34_eq {cf : checker_flags} decls : mvp_env_okb_n_r34 decls -> genv_checked_n decls = genv_checked_n_r34 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r34 _ h)) (genv_checked_n_r53a_r34_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r33 {cf : checker_flags} decls : mvp_env_okb_n_r33 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r33 _ h)). Qed.

Lemma genv_checked_n_r33_eq {cf : checker_flags} decls : mvp_env_okb_n_r33 decls -> genv_checked_n decls = genv_checked_n_r33 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r33 _ h)) (genv_checked_n_r53a_r33_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r32 {cf : checker_flags} decls : mvp_env_okb_n_r32 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r32 _ h)). Qed.

Lemma genv_checked_n_r32_eq {cf : checker_flags} decls : mvp_env_okb_n_r32 decls -> genv_checked_n decls = genv_checked_n_r32 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r32 _ h)) (genv_checked_n_r53a_r32_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r31 {cf : checker_flags} decls : mvp_env_okb_n_r31 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r31 _ h)). Qed.

Lemma genv_checked_n_r31_eq {cf : checker_flags} decls : mvp_env_okb_n_r31 decls -> genv_checked_n decls = genv_checked_n_r31 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r31 _ h)) (genv_checked_n_r53a_r31_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r30 {cf : checker_flags} decls : mvp_env_okb_n_r30 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r30 _ h)). Qed.

Lemma genv_checked_n_r30_eq {cf : checker_flags} decls : mvp_env_okb_n_r30 decls -> genv_checked_n decls = genv_checked_n_r30 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r30 _ h)) (genv_checked_n_r53a_r30_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r29 {cf : checker_flags} decls : mvp_env_okb_n_r29 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r29 _ h)). Qed.

Lemma genv_checked_n_r29_eq {cf : checker_flags} decls : mvp_env_okb_n_r29 decls -> genv_checked_n decls = genv_checked_n_r29 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r29 _ h)) (genv_checked_n_r53a_r29_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r27 {cf : checker_flags} decls : mvp_env_okb_n_r27 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r27 _ h)). Qed.

Lemma genv_checked_n_r27_eq {cf : checker_flags} decls : mvp_env_okb_n_r27 decls -> genv_checked_n decls = genv_checked_n_r27 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r27 _ h)) (genv_checked_n_r53a_r27_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r25 {cf : checker_flags} decls : mvp_env_okb_n_r25 decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r25 _ h)). Qed.

Lemma genv_checked_n_r25_eq {cf : checker_flags} decls : mvp_env_okb_n_r25 decls -> genv_checked_n decls = genv_checked_n_r25 decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r25 _ h)) (genv_checked_n_r53a_r25_eq _ h)). Qed.

Lemma mvp_env_okb_n_of_r22 {cf : checker_flags} decls : mvp_env_okb_n_r22 (orc := orc) ncs decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r53a _ (mvp_env_okb_n_r53a_of_r22 _ h)). Qed.

Lemma genv_checked_n_r22_eq {cf : checker_flags} decls : mvp_env_okb_n_r22 (orc := orc) ncs decls -> genv_checked_n decls = genv_checked_n_r22 (orc := orc) ncs decls.
Proof. intros h. exact (eq_trans (genv_checked_n_r53a_eq _ (mvp_env_okb_n_r53a_of_r22 _ h)) (genv_checked_n_r53a_r22_eq _ h)). Qed.

(** Run 151: one accepted inductive step over any model [g] of the base
    (the inductive case of [nested_env_model_n], which now calls it). *)
Theorem nested_env_step_n {cf : checker_flags} univs rest kn md g {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  on_global_decls_data (lift_typing typing) univs Retroknowledge.empty rest kn (InductiveDecl md) ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  mvp_block_okb_nx rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)
    (genv_step_nx g rest kn md).
Proof.
  intros hu hrest hd IH hblk.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  rewrite /genv_step_nx. rewrite /mvp_block_okb_nx in hblk.
  destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:hr.
  + exact (nested_block_n_r22 (orc := orc) ncs univs rest kn md _ hu hrest hfresh IH hud hon hr).
  + destruct (mvp_nested_f_okb rest kn md) eqn:hf.
    * exact (nested_k_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
               (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hf).
    * destruct (mvp_nested_fc_okb rest kn md) eqn:hc.
      -- exact (nested_c_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
                 (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hc).
      -- destruct (mvp_nested_fu_okb rest kn md) eqn:hx.
         ++ exact (nested_u_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hx).
         ++ destruct (mvp_nested_fs_okb rest kn md) eqn:hs.
            ** exact (nested_s_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fs_okb_s _ _ _ hs)).
            ** destruct (mvp_nested_fw_okb rest kn md) eqn:hw.
               { exact (nested_w_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fw_okb_w _ _ _ hw)). }
               destruct (mvp_nested_fa_okb rest kn md) eqn:ha.
               { exact (nested_a_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fa_okb_a _ _ _ ha)). }
               destruct (mvp_nested_fe_okb rest kn md) eqn:he.
               { exact (nested_e_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon he). }
               destruct (mvp_nested_fo_okb rest kn md) eqn:ho.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwno_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fo_okb_h _ _ _ ho)). }
               destruct (mvp_nested_fq_okb rest kn md) eqn:hq.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwno_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hq). }
               destruct (mvp_nested_fp_okb rest kn md) eqn:hp.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnop_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fp_okb_h _ _ _ hp)). }
               destruct (mvp_nested_fr_okb rest kn md) eqn:hr2.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnop_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hr2). }
               destruct (mvp_nested_fpl_okb rest kn md) eqn:hpl.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnopl_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fpl_okb_h _ _ _ hpl)). }
               destruct (mvp_nested_frl_okb rest kn md) eqn:hrl.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnopl_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrl). }
               destruct (mvp_nested_fplc_okb rest kn md) eqn:hplc.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplc_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplc_okb_h _ _ _ hplc)). }
               destruct (mvp_nested_frlc_okb rest kn md) eqn:hrlc.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplc_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrlc). }
               destruct (mvp_nested_fpli_okb rest kn md) eqn:hpli.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fpli_okb_h _ _ _ hpli)). }
               destruct (mvp_nested_frli_okb rest kn md) eqn:hrli.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplci_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrli). }
               destruct (mvp_nested_fplit_okb rest kn md) eqn:hplit.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplit_okb_h _ _ _ hplit)). }
               destruct (mvp_nested_frlit_okb rest kn md) eqn:hrlit.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcit_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrlit). }
               destruct (mvp_nested_fplitb_okb rest kn md) eqn:hplitb.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitb_okb_h _ _ _ hplitb)). }
               destruct (mvp_nested_frlitb_okb rest kn md) eqn:hrlitb.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitb_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrlitb). }
               destruct (mvp_nested_fplitbd_okb rest kn md) eqn:hplitbd.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitbd_okb_h _ _ _ hplitbd)). }
               destruct (mvp_nested_frlitbd_okb rest kn md) eqn:hrlitbd.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbd_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrlitbd). }
               destruct (mvp_nested_fplitbde_okb rest kn md) eqn:hplitbde.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitbde_okb_h _ _ _ hplitbde)). }
               destruct (mvp_nested_frlitbde_okb rest kn md) eqn:hrlitbde.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbde_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrlitbde). }
               destruct (mvp_nested_fplitbder_okb rest kn md) eqn:hplitbder.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitbder_okb_h _ _ _ hplitbder)). }
               destruct (mvp_nested_frlitbder_okb rest kn md) eqn:hrlitbder.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbder_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hrlitbder). }
               destruct (mvp_nested_fplitbderg_okb rest kn md) eqn:hplitbderg.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitbderg_okb_h _ _ _ hplitbderg)). }
               destruct (mvp_nested_frlitbderg_okb rest kn md) eqn:hrlitbderg.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbderg_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_frlitbderg_okb_g _ _ _ hrlitbderg)). }
               destruct (mvp_nested_fplitbdergy_okb rest kn md) eqn:hplitbdergy.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitbdergy_okb_h _ _ _ hplitbdergy)). }
               destruct (mvp_nested_frlitbdergy_okb rest kn md) eqn:hrlitbdergy.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergy_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_frlitbdergy_okb_g _ _ _ hrlitbdergy)). }
               destruct (mvp_nested_fplitbdergya_okb rest kn md) eqn:hplitbdergya.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitbdergya_okb_h _ _ _ hplitbdergya)). }
               destruct (mvp_nested_frlitbdergya_okb rest kn md) eqn:hrlitbdergya.
               { exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergya_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_frlitbdergya_okb_g _ _ _ hrlitbdergya)). }
               destruct (mvp_nested_fplitbdergyaf_okb rest kn md) eqn:hplitbdergyaf.
               { exact (nested_h_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_fplitbdergyaf_okb_h _ _ _ hplitbdergyaf)). }
               have hr' : mvp_nested_frlitbdergyaf_okb rest kn md = true.
               { move: hblk. rewrite ?hr ?hf ?hc ?hx ?hs ?hw ?hp ?hr2 ?hpl ?hrl ?hplc ?hrlc ?hpli ?hrli ?hplit ?hrlit ?hplitb ?hrlitb ?hplitbd ?hrlitbd ?hplitbde ?hrlitbde ?hplitbder ?hrlitbder ?hplitbdergy ?hplitbdergyaf.
                 destruct (mvp_nested_frlitbdergyaf_okb rest kn md); [intros _; reflexivity|exact id]. }
               exact (nested_g_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs NestedMvpIContainer.mvp_hkcusxwnoplcitbdergyaf_on univs rest kn md _
                  (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon (mvp_nested_frlitbdergyaf_okb_g _ _ _ hr')).
Qed.

Theorem nested_env_model_n {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn [mvp_env_okb_n genv_checked_n snoc] in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    exact (nested_env_step_n (hup := hup) univs rest kn md _ hu hrest hd IH hblk).
Qed.

(** The run 21/22 links, restated at the run 23 gate. *)
Lemma mvp_env_okb_n_of_r20 {cf : checker_flags} decls : mvp_env_okb_n_r20 (orc := orc) ncs decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r22 _ (mvp_env_okb_n_r22_of_r20 _ _ h)). Qed.

Lemma mvp_env_okb_n_of_x {cf : checker_flags} decls : mvp_env_okb_x (orc := orc) decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r22 _ (mvp_env_okb_n_r22_of_x _ _ h)). Qed.

Lemma mvp_env_okb_n_of_x_r18 {cf : checker_flags} decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r22 _ (mvp_env_okb_n_r22_of_x_r18 _ _ h)). Qed.

Lemma genv_checked_n_x {cf : checker_flags} decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n decls = genv_checked decls.
Proof.
  intros h. rewrite (genv_checked_n_r22_eq _ (mvp_env_okb_n_r22_of_x_r18 _ _ h)).
  exact (genv_checked_n_r22_x _ _ h).
Qed.
End NormalizingR23.

(** * Run 24: the run 23 gate, frozen

    Run 24 adds one certificate constructor, [nc_upind] (FAS [conv_up_Ind]
    as a normalization step, [NestedMvpUpInd]), read by [mvp_nred] only
    under the run 23 switch [mvp_nirr].  The text of the gate above is
    unchanged; what changed is the certificate language.  The run 23 gate is
    therefore the gate above on the run 23 tables, those without
    [nc_upind] ([NestedMvpNorm.mvp_nc_r23]), with the same interpretation. *)
Section FrozenR23.
Context {orc : NestedMvpInfer.mvp_orc} (ncs : list (term × mvp_nc)).

Definition mvp_ncs_r23 : bool := forallb (fun p => mvp_nc_r23 p.2) ncs.

(* Run 27: the run 23 gate is stated on the frozen run 25 gate text
   ([mvp_env_okb_n_r25], [genv_checked_n_r25]), which is the run 23-25 gate. *)
Definition mvp_env_okb_n_r23 (decls : global_declarations) : bool :=
  mvp_ncs_r23 && mvp_env_okb_n_r25 (orc := orc) ncs decls.

Definition genv_checked_n_r23 (decls : global_declarations) : genv := genv_checked_n_r25 (orc := orc) ncs decls.

Lemma mvp_env_okb_n_of_r23 {cf : checker_flags} decls : mvp_env_okb_n_r23 decls -> mvp_env_okb_n (orc := orc) ncs decls.
Proof. move=> /andP [_ h]. exact (mvp_env_okb_n_of_r25 _ _ h). Qed.

Lemma genv_checked_n_r23_eq {cf : checker_flags} decls : mvp_env_okb_n_r23 decls ->
  genv_checked_n (orc := orc) ncs decls = genv_checked_n_r23 decls.
Proof. move=> /andP [_ h]. exact (genv_checked_n_r25_eq _ _ h). Qed.

Theorem nested_env_model_n_r23 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r23 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r23 decls).
Proof.
  intros e hu hd haf h. rewrite -(genv_checked_n_r23_eq _ h).
  exact (nested_env_model_n (orc := orc) ncs univs retro decls e hu hd haf (mvp_env_okb_n_of_r23 _ h)).
Qed.

Lemma mvp_env_okb_n_r25_of_r22 decls : mvp_env_okb_n_r22 (orc := orc) ncs decls -> mvp_env_okb_n_r25 (orc := orc) ncs decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  have e : mvp_block_okb_n_r22 (orc := orc) ncs rest kn md = true := h1.
  rewrite e. reflexivity.
Qed.

(** The run 22 gate is inside the run 23 one on run 23 tables. *)
Lemma mvp_env_okb_n_r23_of_r22 decls : mvp_ncs_r23 -> mvp_env_okb_n_r22 (orc := orc) ncs decls -> mvp_env_okb_n_r23 decls.
Proof. move=> h1 h2. by rewrite /mvp_env_okb_n_r23 h1 (mvp_env_okb_n_r25_of_r22 _ h2). Qed.
End FrozenR23.

(** The decidable instance of the normalizing gate: [mvp_env_okb_u] with the
    certificate table [ncs], untrusted like [pairs] and [tbl] (a certificate
    is replayed where it is used). *)
Definition mvp_env_okb_nu {cf : checker_flags} (Σ : global_env) (pairs : list (Sort.t × Sort.t))
  (tbl : list (term × term × NestedMvpInfer.mvp_ctrace)) (ncs : list (term × mvp_nc)) : bool :=
  mvp_env_okb_n (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) ncs Σ.(declarations).

(** Everything accepted by [mvp_env_okb_u] is accepted by [mvp_env_okb_nu],
    with the same interpretation. *)
Lemma mvp_env_okb_nu_of_u {cf : checker_flags} Σ pairs tbl ncs : mvp_env_okb_u Σ pairs tbl -> mvp_env_okb_nu Σ pairs tbl ncs.
Proof. exact (mvp_env_okb_n_of_x _ _). Qed.

(** Run 19: restated at the run 18 extended gate (see [genv_checked_n_x]). *)
Lemma genv_checked_nu_u {cf : checker_flags} Σ pairs tbl ncs :
  mvp_env_okb_x_r18 (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) Σ.(declarations) ->
  genv_checked_n (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) ncs Σ.(declarations)
  = genv_checked Σ.(declarations).
Proof. exact (genv_checked_n_x _ _). Qed.
End ModelNestedEnv.
