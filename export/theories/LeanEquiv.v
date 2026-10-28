(* Distributed under the terms of the MIT license. *)
(** * What the Lean normal form identifies

    [LeanNorm.norm_lean] is the normal form under which a Lean export is
    compared with the read-back of its checked translation.  This file
    characterises its kernel ([norm_lean_equiv]):
    [norm_lean f = norm_lean f' <-> lean_equiv f f'], where [lean_equiv]
    holds when neither file has a normal form, or when both read
    ([resolve]) as declarations [ds], [ds'] with normal forms that match
    one to one ([decls_equiv]: up to the order of the declarations) and
    pairwise are [lean_decl_equiv].

    - Names: [name_equiv n n'], the names render alike ([show_name]):
      [[NStr "a.b"]] and [[NStr "a"; NStr "b"]], [[NStr "1"]] and
      [[NNum 1]] ([canon_name_equiv]).
    - Levels of a declaration with universe parameters [ns] (at mask 0):
      [lev_equiv ns ns' l l'], the levels have the same normal form; on
      parameters that render alike this is the same value
      ([lev_equiv_eval]): a level is [SProp] (level zero) or a set of
      atoms (zero or a parameter, plus an offset), [LeanNorm.eval_level]:
      [max] is union with [SProp] as unit, [succ] adds one to every atom,
      [imax a b] is [b] if [b] is [SProp], else [max a b]; the names of
      the parameters only count through their position.
    - Expressions ([xequiv H ns ns']): the least equivalence (between
      expressions over the parameters [ns] and [ns'], [xe_sym],
      [xe_trans]) closed under congruence, where binder names, constant
      names and projection structure names are compared by [name_equiv]
      and levels by [lev_equiv], with two more rules: a [natVal] literal
      (decimal, at most 100000) is the chain of [Nat.succ] over
      [Nat.zero] ([xe_nat]), and [fun/let Δ => c ext(Δ)], the
      eta-expansion of a head [c] (an inductive type or a constructor of
      the file, [Quot] or [Quot.mk]: in [H], up to [canon_name]) over a
      nonempty telescope of [fun] and [let] binders whose types and values
      have normal forms, applied to the variables of its [fun] binders, is
      [c] ([xe_eta]).  [xequiv_sound], [xequiv_complete]: two expressions
      are [xequiv] exactly when they have the same normal form
      ([canon_term]).
    - Declarations ([lean_decl_equiv H]): same kind; names [name_equiv];
      universe parameters pairwise [name_equiv] (at most 12, distinct
      after [canon_name]); types, bodies, arities, rule right-hand sides
      [xequiv]; for a constant, both or neither have a body, and the
      [def]/[thm]/[opaque] flag is not compared; for an inductive, the same
      numbers of parameters and indices and recursiveness, the arity has
      at least the parameters as products, the constructors pairwise in
      order with the same number of fields and types [xequiv] except for
      the binder names of their parameters; the recursors match one to one
      ([Permutation]: their order is forgotten), with the same numbers,
      one rule per constructor (matched by the constructor's name in
      normal form), and the rules match one to one with the same number
      of fields and right-hand sides [xequiv]; for a quotient primitive,
      the same kind.
    - Files: [decls_equiv], the declarations match one to one, with the
      heads of the first file.

    What [resolve] drops before (mdata, binder infos, hints, safety,
    [all], ...: [LeanNorm]) is not visible here: [lean_equiv] speaks of
    what [resolve] reads.  Whether a file has a normal form ([canon_x ds
    <> None]) is a side condition: unbound or [Prop] levels, string
    literals, literals beyond 100000, more than 12 universe parameters,
    names that clash after [canon_name], recursors without one rule per
    constructor, and the [lean_readable] checks ([LeanNorm]). *)
From Stdlib Require Import List NArith Bool Lia Permutation Sorting.
From MetaRocq.Utils Require Import utils bytestring ByteCompare.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec LeanAst LeanFormat LeanQuotient LeanTranslate LeanNorm
  LeanNormProps.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

Set Default Goal Selector "!".

(** ** Names *)

Definition name_equiv (n n' : lean_name) : Prop := show_name n = show_name n'.

Lemma canon_name_equiv n n' : canon_name n = canon_name n' <-> name_equiv n n'.
Proof.
  unfold name_equiv, canon_name. split; [|now intros ->].
  intros e. rewrite <- (show_name_of_string (show_name n)), <- (show_name_of_string (show_name n')). now f_equal.
Qed.

Lemma name_equiv_canon n : name_equiv n (canon_name n).
Proof. apply canon_name_equiv. now rewrite canon_name_idem. Qed.

Lemma name_equiv_refl n : name_equiv n n.
Proof. reflexivity. Qed.

(** ** Levels *)

(** The universe parameters [ns] of a declaration at mask 0. *)
Definition ce0 (ns : list lean_name) : cenv := {| ce_names := ns; ce_mask := 0; ce_canon := map canon_name ns |}.

Definition lev_equiv (ns ns' : list lean_name) (l l' : xlev) : Prop :=
  ce_level (ce0 ns) l = ce_level (ce0 ns') l' /\ ce_level (ce0 ns) l <> None.

Lemma ce_fix_ce0 ns : ce_fix (ce0 ns) = ce0 (map canon_name ns).
Proof. unfold ce_fix, ce0. cbn. now rewrite map_canon_name_idem. Qed.

Lemma cenv_at_ce0 ns ce : cenv_at ns 0 = Some ce -> ce = ce0 ns.
Proof.
  unfold cenv_at. destruct (Nat.ltb 12 (List.length ns) || _ || _); [discriminate|]. intros [= <-].
  unfold ce0. now rewrite unmasked_at_0.
Qed.

Lemma ce0_good ns : NoDup (map name_key (map canon_name ns)) -> ce_good (ce0 ns).
Proof. intros h. split; [exact h|]. apply map_canon_name_idem. Qed.

Lemma cenv_at_good0 ns ce : cenv_at ns 0 = Some ce -> ce_good (ce0 ns).
Proof. intros h. rewrite <- (cenv_at_ce0 _ _ h). exact (proj1 (cenv_at_good _ _ _ h)). Qed.

(** On parameters that render alike, [lev_equiv] is equality of values. *)
Theorem lev_equiv_eval ns ns' l l' :
  NoDup (map name_key (map canon_name ns)) -> map canon_name ns = map canon_name ns' ->
  lev_equiv ns ns' l l' <->
  exists v, eval_level ns 0 l = Some v /\ eval_level ns' 0 l' = Some v /\ xlev_of (map canon_name ns) v <> None.
Proof.
  intros hnd hc. unfold lev_equiv, ce_level, ce0. cbn [ce_names ce_mask ce_canon]. rewrite <- hc.
  split.
  - destruct (eval_level ns 0 l) as [v|] eqn:e1; [|intros [_ hn0]; now destruct hn0].
    destruct (eval_level ns' 0 l') as [v'|] eqn:e2; cbn.
    + destruct (xlev_of (map canon_name ns) v) as [x|] eqn:x1; [|intros [_ hn0]; now destruct hn0].
      intros [x2 _]. symmetry in x2. exists v. split; [reflexivity|]. split; [|congruence].
      apply NoDup_name_key in hnd.
      pose proof (xlev_of_eval _ _ _ hnd (eval_level_wf _ _ _ _ e1) x1) as h1.
      pose proof (xlev_of_eval _ _ _ hnd (eval_level_wf _ _ _ _ e2) x2) as h2. congruence.
    + intros [e hn0]. destruct (xlev_of _ v); [discriminate|now destruct hn0].
  - intros (v & e1 & e2 & hx). rewrite e1, e2. cbn. split; [reflexivity|exact hx].
Qed.

(** ** Binder telescopes *)

Inductive xbinder := BLam (n : lean_name) (a : xexpr) | BLet (n : lean_name) (a v : xexpr).

Definition bind (b : xbinder) (t : xexpr) : xexpr :=
  match b with BLam n a => XLam n a t | BLet n a v => XLet n a v t end.

Definition binders (Δ : list xbinder) (t : xexpr) : xexpr := fold_right bind t Δ.

Definition is_let_b (b : xbinder) : bool := match b with BLet _ _ _ => true | BLam _ _ => false end.

(** The variables of the [fun] binders of [Δ], outermost first
    ([TemplateContract.ext_list]). *)
Definition ext_vars (Δ : list xbinder) : list xexpr := map XBVar (ext_x_rec [] 0 (List.rev (map is_let_b Δ))).

Definition apps (h : xexpr) (args : list xexpr) : xexpr := fold_left XApp args h.

(** The types and values of a binder have normal forms. *)
Definition binder_ok (ns : list lean_name) (b : xbinder) : Prop :=
  match b with
  | BLam _ a => canon_expr (ce0 ns) a <> None
  | BLet _ a v => canon_expr (ce0 ns) a <> None /\ canon_expr (ce0 ns) v <> None
  end.

(** ** Expressions *)

Inductive xequiv (H : KernameSet.t) : list lean_name -> list lean_name -> xexpr -> xexpr -> Prop :=
| xe_bvar ns ns' i : xequiv H ns ns' (XBVar i) (XBVar i)
| xe_sort ns ns' l l' : lev_equiv ns ns' l l' -> xequiv H ns ns' (XSort l) (XSort l')
| xe_const ns ns' n n' us us' : name_equiv n n' -> Forall2 (lev_equiv ns ns') us us' ->
    xequiv H ns ns' (XConst n us) (XConst n' us')
| xe_app ns ns' f f' a a' : xequiv H ns ns' f f' -> xequiv H ns ns' a a' -> xequiv H ns ns' (XApp f a) (XApp f' a')
| xe_lam ns ns' n n' a a' b b' : name_equiv n n' -> xequiv H ns ns' a a' -> xequiv H ns ns' b b' ->
    xequiv H ns ns' (XLam n a b) (XLam n' a' b')
| xe_pi ns ns' n n' a a' b b' : name_equiv n n' -> xequiv H ns ns' a a' -> xequiv H ns ns' b b' ->
    xequiv H ns ns' (XPi n a b) (XPi n' a' b')
| xe_let ns ns' n n' a a' v v' b b' : name_equiv n n' -> xequiv H ns ns' a a' -> xequiv H ns ns' v v' ->
    xequiv H ns ns' b b' -> xequiv H ns ns' (XLet n a v b) (XLet n' a' v' b')
| xe_proj ns ns' tn tn' i s s' : name_equiv tn tn' -> xequiv H ns ns' s s' ->
    xequiv H ns ns' (XProj tn i s) (XProj tn' i s')
(** A literal is its chain of [Nat.succ]. *)
| xe_nat ns s k : decimal_value s = Some k -> (k <= 100000)%N -> xequiv H ns ns (XNat s) (nat_chain (N.to_nat k))
(** An eta-expanded head is the head. *)
| xe_eta ns Δ c us : Δ <> [] -> KernameSet.mem (name_key (canon_name c)) H = true -> Forall (binder_ok ns) Δ ->
    Forall (fun l => ce_level (ce0 ns) l <> None) us ->
    xequiv H ns ns (binders Δ (apps (XConst c us) (ext_vars Δ))) (XConst c us)
| xe_sym ns ns' e e' : xequiv H ns ns' e e' -> xequiv H ns' ns e' e
| xe_trans ns ns' ns'' e e' e'' : xequiv H ns ns' e e' -> xequiv H ns' ns'' e' e'' -> xequiv H ns ns'' e e''.

(** *** Equations of [canon_term] *)

Section Eqns.
  Context (H : KernameSet.t) (ce : cenv).
  Local Abbreviation ct := (canon_term H ce).

  Lemma ct_bvar i : ct (XBVar i) = Some (XBVar i).
  Proof. reflexivity. Qed.

  Lemma ct_sort l : ct (XSort l) = option_map XSort (ce_level ce l).
  Proof. unfold canon_term. cbn. now destruct (ce_level ce l). Qed.

  Lemma ct_const n us : ct (XConst n us) = option_map (XConst (canon_name n)) (omap (ce_level ce) us).
  Proof. unfold canon_term. cbn. now destruct (omap _ us). Qed.

  Lemma ct_app f a : ct (XApp f a) = match ct f, ct a with Some F, Some A => Some (XApp F A) | _, _ => None end.
  Proof.
    unfold canon_term. cbn [canon_expr]. destruct (canon_expr ce f), (canon_expr ce a); reflexivity.
  Qed.

  Lemma ct_lam n a b :
    ct (XLam n a b) = match ct a, ct b with Some A, Some B => Some (eta_x H (XLam (canon_name n) A B)) | _, _ => None end.
  Proof. unfold canon_term. cbn [canon_expr]. destruct (canon_expr ce a), (canon_expr ce b); reflexivity. Qed.

  Lemma ct_pi n a b :
    ct (XPi n a b) = match ct a, ct b with Some A, Some B => Some (XPi (canon_name n) A B) | _, _ => None end.
  Proof. unfold canon_term. cbn [canon_expr]. destruct (canon_expr ce a), (canon_expr ce b); reflexivity. Qed.

  Lemma ct_let n a v b :
    ct (XLet n a v b) =
    match ct a, ct v, ct b with Some A, Some V, Some B => Some (eta_x H (XLet (canon_name n) A V B)) | _, _, _ => None end.
  Proof.
    unfold canon_term. cbn [canon_expr]. destruct (canon_expr ce a), (canon_expr ce v), (canon_expr ce b); reflexivity.
  Qed.

  Lemma ct_proj tn i s : ct (XProj tn i s) = option_map (XProj (canon_name tn) i) (ct s).
  Proof. unfold canon_term. cbn [canon_expr]. destruct (canon_expr ce s); reflexivity. Qed.

  Lemma contract_chain k : contract_x H (nat_chain k) = nat_chain k.
  Proof. induction k as [|k ih]; [reflexivity|]. cbn [nat_chain Nat.iter]. cbn. f_equal. exact ih. Qed.

  Lemma ct_chain k : ct (nat_chain k) = Some (nat_chain k).
  Proof. unfold canon_term. rewrite nat_chain_fixed. cbn. now rewrite contract_chain. Qed.

  Lemma ct_nat s k : decimal_value s = Some k -> (k <= 100000)%N -> ct (XNat s) = Some (nat_chain (N.to_nat k)).
  Proof.
    intros hd hk. unfold canon_term. cbn [canon_expr]. rewrite hd.
    replace (100000 <? k)%N with false by (symmetry; apply N.ltb_ge; lia). cbn. now rewrite contract_chain.
  Qed.
End Eqns.

Lemma omap_lev_equiv ns ns' us us' :
  Forall2 (lev_equiv ns ns') us us' ->
  exists ls, omap (ce_level (ce0 ns)) us = Some ls /\ omap (ce_level (ce0 ns')) us' = Some ls.
Proof.
  induction 1 as [|l l' us us' [e hn] _ (ls & h1 & h2)]; [now exists []|]. cbn. rewrite <- e, h1, h2.
  destruct (ce_level (ce0 ns) l) as [x|]; [|contradiction]. now exists (x :: ls).
Qed.

(** *** Eta-expansions contract to their head *)

Lemma ext_x_rec_app acc p l1 l2 :
  ext_x_rec acc p (l1 ++ l2) = ext_x_rec (ext_x_rec acc p l1) (p + N.of_nat (List.length l1)) l2.
Proof.
  induction l1 as [|b l1 ih] in acc, p |- *; cbn [List.app ext_x_rec List.length]; [now rewrite N.add_0_r|].
  destruct b; rewrite ih; f_equal; lia.
Qed.

Lemma ext_x_rec_acc acc p l : ext_x_rec acc p l = ext_x_rec [] p l ++ acc.
Proof.
  induction l as [|b l ih] in acc, p |- *; cbn [ext_x_rec]; [reflexivity|].
  destruct b; [apply ih|]. rewrite ih, (ih [p]). now rewrite <- app_assoc.
Qed.

Lemma ext_x_rec_nil p l : ext_x_rec [] p l = [] <-> forallb (fun b => b) l = true.
Proof.
  induction l as [|b l ih] in p |- *; cbn [ext_x_rec forallb]; [easy|].
  destruct b; cbn [andb]; [apply ih|]. rewrite ext_x_rec_acc. split; [|discriminate].
  intros e. apply (f_equal (@List.length N)) in e. rewrite List.length_app in e. cbn in e. lia.
Qed.

Lemma forallb_rev_id (l : list bool) : forallb (fun b => b) (List.rev l) = forallb (fun b => b) l.
Proof. induction l as [|b l ih]; cbn; [reflexivity|]. rewrite forallb_app, ih. cbn. now rewrite andb_true_r, andb_comm. Qed.

(** The variables of [pre ++ ks] are those of [ks] exactly when [pre]
    has no [fun] binder. *)
Lemma ext_prefix pre ks :
  ext_x_rec [] 0 (List.rev (pre ++ ks)) = ext_x_rec [] 0 (List.rev ks) <-> forallb (fun b => b) pre = true.
Proof.
  rewrite rev_app_distr, ext_x_rec_app, ext_x_rec_acc. split.
  - intros e. rewrite <- forallb_rev_id. apply (proj1 (ext_x_rec_nil (0 + N.of_nat (List.length (List.rev ks))) _)).
    apply (f_equal (@List.length N)) in e. rewrite List.length_app in e.
    destruct (ext_x_rec [] _ (List.rev pre)); [reflexivity|cbn in e; lia].
  - intros h. rewrite <- forallb_rev_id in h. apply (ext_x_rec_nil (0 + N.of_nat (List.length (List.rev ks)))) in h.
    now rewrite h.
Qed.

Lemma bvars_eqb_map l l' : bvars_eqb (map XBVar l) l' = true <-> l = l'.
Proof.
  induction l as [|i l ih] in l' |- *; destruct l' as [|j l']; cbn; try easy.
  rewrite andb_true_iff, ih, N.eqb_eq. split; [intros [-> ->]; reflexivity|intros [= -> ->]; now split].
Qed.

Lemma bvars_eqb_inv args vs : bvars_eqb args vs = true -> args = map XBVar vs.
Proof.
  induction args as [|a args ih] in vs |- *; destruct vs as [|v vs]; cbn; try easy;
    destruct a; cbn; try easy. intros h. apply andb_prop in h as [h1 h2]. apply N.eqb_eq in h1. subst.
  f_equal. now apply ih.
Qed.

Lemma deapp_apps h args acc : deapp_x (apps h args) acc = deapp_x h (args ++ acc).
Proof. unfold apps. induction args as [|a args ih] in h, acc |- *; cbn [fold_left List.app]; [reflexivity|]. now rewrite ih. Qed.

Lemma deapp_x_inv t acc h args : deapp_x t acc = (h, args) -> apps h args = apps t acc.
Proof.
  induction t in acc |- *; cbn [deapp_x]; try (intros [= <- <-]; reflexivity).
  intros e. rewrite (IHt1 _ e). reflexivity.
Qed.

Lemma peel_x_binders Δ t : peel_x (binders Δ t) = (fst (peel_x t) ++ List.rev (map is_let_b Δ), snd (peel_x t)).
Proof.
  induction Δ as [|b Δ ih]; cbn [binders fold_right map List.rev].
  - rewrite app_nil_r. now destruct (peel_x t).
  - change (fold_right bind t Δ) with (binders Δ t). destruct b; cbn [bind peel_x is_let_b]; rewrite ih;
      cbn [fst snd]; now rewrite app_assoc.
Qed.

Lemma peel_x_inv t d body : peel_x t = (d, body) -> exists Δ, t = binders Δ body /\ d = List.rev (map is_let_b Δ).
Proof.
  induction t in d, body |- *; cbn [peel_x]; try (intros [= <- <-]; now exists []).
  - destruct (peel_x t2) as [d0 b0] eqn:e. intros [= <- <-]. destruct (IHt2 _ _ eq_refl) as (Δ & -> & ->).
    exists (BLam n t1 :: Δ). split; reflexivity.
  - destruct (peel_x t3) as [d0 b0] eqn:e. intros [= <- <-]. destruct (IHt3 _ _ eq_refl) as (Δ & -> & ->).
    exists (BLet n t1 t2 :: Δ). split; reflexivity.
Qed.

Lemma peel_apps_const c us args : peel_x (apps (XConst c us) args) = ([], apps (XConst c us) args).
Proof. destruct args using rev_ind; [reflexivity|]. unfold apps. rewrite fold_left_app. reflexivity. Qed.

Definition cbind (H : KernameSet.t) (b : xbinder) : xbinder :=
  match b with BLam n a => BLam n (contract_x H a) | BLet n a v => BLet n (contract_x H a) (contract_x H v) end.

Lemma contract_bind H b t : contract_x H (bind b t) = eta_x H (bind (cbind H b) (contract_x H t)).
Proof. destruct b; reflexivity. Qed.

Lemma contract_apps_vars H h vs : contract_x H h = h -> contract_x H (apps h (map XBVar vs)) = apps h (map XBVar vs).
Proof.
  unfold apps. induction vs as [|v vs ih] in h |- *; cbn [map fold_left]; [easy|]. intros e. apply ih. cbn. now rewrite e.
Qed.

Lemma map_is_let_cbind H Δ : map is_let_b (map (cbind H) Δ) = map is_let_b Δ.
Proof. rewrite map_map. apply map_ext. now intros []. Qed.

Lemma contract_eta_chain H c us (hc : KernameSet.mem (name_key c) H = true) :
  forall Δ pre, Δ <> [] ->
  let args := map XBVar (ext_x_rec [] 0 (List.rev (pre ++ map is_let_b Δ))) in
  contract_x H (binders Δ (apps (XConst c us) args)) =
  if forallb (fun b => b) pre then XConst c us else binders (map (cbind H) Δ) (apps (XConst c us) args).
Proof.
  intros Δ. induction Δ as [|b Δ ih]; intros pre hne args; [contradiction|]. clear hne.
  cbn [binders fold_right]. change (fold_right bind ?t Δ) with (binders Δ t). rewrite contract_bind.
  assert (hargs : forall Δ', map is_let_b Δ' = map is_let_b (b :: Δ) ->
    eta_x H (binders Δ' (apps (XConst c us) args)) =
    if forallb (fun b => b) pre then XConst c us else binders Δ' (apps (XConst c us) args)).
  { intros Δ' hk. assert (hn : Δ' <> []) by (destruct Δ'; discriminate).
    unfold eta_x. rewrite peel_x_binders, peel_apps_const. cbn [fst snd List.app]. rewrite hk.
    destruct (List.rev (map is_let_b (b :: Δ))) as [|k ks] eqn:er; [cbn in er; destruct (List.rev (map is_let_b Δ)); discriminate|].
    rewrite deapp_apps, app_nil_r. cbn [deapp_x is_head_x]. rewrite hc, andb_true_l.
    rewrite <- er. unfold args. destruct (forallb (fun b => b) pre) eqn:hp.
    - rewrite (proj2 (bvars_eqb_map _ _)); [reflexivity|]. now apply ext_prefix.
    - destruct (bvars_eqb _ _) eqn:e; [|reflexivity]. apply bvars_eqb_map, ext_prefix in e. congruence. }
  destruct Δ as [|b2 Δ2].
  - cbn [binders fold_right].
    assert (hc0 : contract_x H (apps (XConst c us) args) = apps (XConst c us) args)
      by (subst args; now apply contract_apps_vars). rewrite hc0.
    exact (hargs [cbind H b] ltac:(destruct b; reflexivity)).
  - specialize (ih (pre ++ [is_let_b b]) ltac:(discriminate)). cbv zeta in ih.
    replace ((pre ++ [is_let_b b]) ++ map is_let_b (b2 :: Δ2)) with (pre ++ map is_let_b (b :: b2 :: Δ2)) in ih
      by (cbn; now rewrite <- app_assoc).
    fold args in ih. rewrite ih. rewrite forallb_app. cbn [forallb andb].
    destruct (forallb (fun b => b) pre) eqn:hp.
    + destruct b as [n a|n a v]; cbn [is_let_b andb].
      * exact (hargs (map (cbind H) (BLam n a :: b2 :: Δ2)) ltac:(now rewrite map_is_let_cbind)).
      * unfold eta_x. cbn. rewrite hc. reflexivity.
    + rewrite andb_false_l. exact (hargs (map (cbind H) (b :: b2 :: Δ2)) ltac:(now rewrite map_is_let_cbind)).
Qed.

Lemma canon_expr_apps_vars ce h h' vs :
  canon_expr ce h = Some h' -> canon_expr ce (apps h (map XBVar vs)) = Some (apps h' (map XBVar vs)).
Proof.
  unfold apps. induction vs as [|v vs ih] in h, h' |- *; cbn [map fold_left]; [easy|]. intros e. apply ih. cbn. now rewrite e.
Qed.

Lemma canon_expr_binders ns Δ t t' :
  Forall (binder_ok ns) Δ -> canon_expr (ce0 ns) t = Some t' ->
  exists Δ', canon_expr (ce0 ns) (binders Δ t) = Some (binders Δ' t') /\ map is_let_b Δ' = map is_let_b Δ.
Proof.
  induction 1 as [|b Δ hb _ ih]; intros ht; [now exists []|]. destruct (ih ht) as (Δ' & e & ek).
  cbn [binders fold_right]. change (fold_right bind ?u ?D) with (binders D u).
  destruct b as [n a|n a v]; cbn [bind canon_expr binder_ok] in *; rewrite e.
  - destruct (canon_expr _ a) as [a'|]; [|contradiction]. exists (BLam (canon_name n) a' :: Δ'). cbn. now rewrite ek.
  - destruct hb as [ha hv]. destruct (canon_expr _ a) as [a'|]; [|contradiction].
    destruct (canon_expr _ v) as [v'|]; [|contradiction].
    exists (BLet (canon_name n) a' v' :: Δ'). cbn. now rewrite ek.
Qed.

Lemma ct_eta H ns Δ c us :
  Δ <> [] -> KernameSet.mem (name_key (canon_name c)) H = true -> Forall (binder_ok ns) Δ ->
  Forall (fun l => ce_level (ce0 ns) l <> None) us ->
  exists u, canon_term H (ce0 ns) (binders Δ (apps (XConst c us) (ext_vars Δ))) = Some u /\
    canon_term H (ce0 ns) (XConst c us) = Some u.
Proof.
  intros hne hm hb hus.
  assert (hus' : exists us', omap (ce_level (ce0 ns)) us = Some us').
  { induction hus as [|l us hl _ (us' & e)]; [now exists []|]. cbn. rewrite e.
    destruct (ce_level _ l) as [l'|]; [now exists (l' :: us')|contradiction]. }
  destruct hus' as (us' & hus').
  assert (hC : canon_expr (ce0 ns) (XConst c us) = Some (XConst (canon_name c) us')) by (cbn; now rewrite hus').
  pose proof (canon_expr_apps_vars _ _ _ (ext_x_rec [] 0 (List.rev (map is_let_b Δ))) hC) as hA.
  destruct (canon_expr_binders _ _ _ _ hb hA) as (Δ' & hB & ek).
  exists (XConst (canon_name c) us'). split.
  - unfold canon_term, ext_vars. rewrite hB. cbn [option_map]. f_equal.
    pose proof (contract_eta_chain H (canon_name c) us' hm Δ' [] ltac:(destruct Δ, Δ'; easy)) as e.
    cbv zeta in e. cbn [List.app forallb] in e. rewrite ek in e. exact e.
  - unfold canon_term. now rewrite hC.
Qed.

(** ** Soundness *)

Theorem xequiv_sound H ns ns' e e' :
  xequiv H ns ns' e e' -> exists u, canon_term H (ce0 ns) e = Some u /\ canon_term H (ce0 ns') e' = Some u.
Proof.
  induction 1 as [ns ns' i|ns ns' l l' [hl hn]|ns ns' n n' us us' hn hus|ns ns' f f' a a' _ [F [hf hf']] _ [A [ha ha']]
    |ns ns' n n' a a' b b' hn _ [A [ha ha']] _ [B [hb hb']]|ns ns' n n' a a' b b' hn _ [A [ha ha']] _ [B [hb hb']]
    |ns ns' n n' a a' v v' b b' hn _ [A [ha ha']] _ [V [hv hv']] _ [B [hb hb']]|ns ns' tn tn' i s s' hn _ [S [hs hs']]
    |ns s k hd hk|ns Δ c us hne hm hbs hus|ns ns' e e' _ [u [h1 h2]]|ns ns' ns'' e e' e'' _ [u [h1 h2]] _ [u' [h3 h4]]].
  - now exists (XBVar i).
  - rewrite !ct_sort, <- hl. destruct (ce_level _ l) as [x|]; [now exists (XSort x)|contradiction].
  - rewrite !ct_const. destruct (omap_lev_equiv _ _ _ _ hus) as (ls & e1 & e2). rewrite e1, e2.
    apply canon_name_equiv in hn. rewrite hn. now eexists.
  - rewrite !ct_app, hf, hf', ha, ha'. now eexists.
  - rewrite !ct_lam, ha, ha', hb, hb'. apply canon_name_equiv in hn. rewrite hn. now eexists.
  - rewrite !ct_pi, ha, ha', hb, hb'. apply canon_name_equiv in hn. rewrite hn. now eexists.
  - rewrite !ct_let, ha, ha', hv, hv', hb, hb'. apply canon_name_equiv in hn. rewrite hn. now eexists.
  - rewrite !ct_proj, hs, hs'. apply canon_name_equiv in hn. rewrite hn. now eexists.
  - rewrite (ct_nat _ _ _ _ hd hk), ct_chain. now eexists.
  - exact (ct_eta _ _ _ _ _ hne hm hbs hus).
  - now exists u.
  - exists u'. split; [|exact h4]. congruence.
Qed.

(** ** Completeness *)

Lemma xequiv_refl_l H ns ns' e e' : xequiv H ns ns' e e' -> xequiv H ns ns e e.
Proof. intros h. exact (xe_trans _ _ _ _ _ _ _ h (xe_sym _ _ _ _ _ h)). Qed.

Lemma xequiv_refl_r H ns ns' e e' : xequiv H ns ns' e e' -> xequiv H ns' ns' e' e'.
Proof. intros h. exact (xe_trans _ _ _ _ _ _ _ (xe_sym _ _ _ _ _ h) h). Qed.

(** A chain of [Nat.succ] is related to itself over any parameters. *)
Lemma chain_equiv H ns ns' k : xequiv H ns ns' (nat_chain k) (nat_chain k).
Proof.
  induction k as [|k ih]; cbn [nat_chain Nat.iter].
  - apply xe_const; [reflexivity|constructor].
  - apply xe_app; [apply xe_const; [reflexivity|constructor]|exact ih].
Qed.

Section Complete.
  Context (H : KernameSet.t) (ns : list lean_name) (hg : ce_good (ce0 ns)).
  Local Abbreviation cns := (map canon_name ns).

  (** An expression is related to its [canon_expr] image. *)
  Lemma canon_expr_xequiv e t : canon_expr (ce0 ns) e = Some t -> xequiv H ns cns e t.
  Proof.
    induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn i x ih|s|s]
      in t |- *; cbn [canon_expr].
    - intros [= <-]. apply xe_bvar.
    - destruct (ce_level _ l) as [l'|] eqn:e; [|discriminate]. intros [= <-]. apply xe_sort.
      split; [|congruence]. rewrite e, <- ce_fix_ce0. symmetry. exact (ce_level_idem _ _ _ hg e).
    - destruct (omap _ us) as [us'|] eqn:e; [|discriminate]. intros [= <-]. apply xe_const; [apply name_equiv_canon|].
      apply omap_Forall2 in e. induction e as [|l l' us us' hl _ ihl]; constructor; [|exact ihl].
      split; [|congruence]. rewrite hl, <- ce_fix_ce0. symmetry. exact (ce_level_idem _ _ _ hg hl).
    - destruct (canon_expr _ f) eqn:e1; [|discriminate]. destruct (canon_expr _ a) eqn:e2; [|discriminate].
      intros [= <-]. apply xe_app; auto.
    - destruct (canon_expr _ a) eqn:e1; [|discriminate]. destruct (canon_expr _ b) eqn:e2; [|discriminate].
      intros [= <-]. apply xe_lam; [apply name_equiv_canon|auto|auto].
    - destruct (canon_expr _ a) eqn:e1; [|discriminate]. destruct (canon_expr _ b) eqn:e2; [|discriminate].
      intros [= <-]. apply xe_pi; [apply name_equiv_canon|auto|auto].
    - destruct (canon_expr _ a) eqn:e1; [|discriminate]. destruct (canon_expr _ v) eqn:e2; [|discriminate].
      destruct (canon_expr _ b) eqn:e3; [|discriminate]. intros [= <-]. apply xe_let; [apply name_equiv_canon|auto..].
    - destruct (canon_expr _ x) eqn:e1; [|discriminate]. intros [= <-]. apply xe_proj; [apply name_equiv_canon|auto].
    - destruct (decimal_value s) as [k|] eqn:hd; [|discriminate]. destruct (100000 <? k)%N eqn:hk; [discriminate|].
      intros [= <-]. apply N.ltb_ge in hk. eapply xe_trans; [exact (xe_nat _ _ _ _ hd hk)|apply chain_equiv].
    - discriminate.
  Qed.
End Complete.

Lemma cfix_binders ce Δ t :
  cfix ce (binders Δ t) -> Forall (fun b => match b with BLam _ a => cfix ce a | BLet _ a v => cfix ce a /\ cfix ce v end) Δ
    /\ cfix ce t.
Proof.
  induction Δ as [|b Δ ih]; cbn [binders fold_right]; [now split|]. change (fold_right bind t Δ) with (binders Δ t).
  destruct b; cbn [bind cfix].
  - intros (_ & ha & hb). destruct (ih hb). split; [now constructor|assumption].
  - intros (_ & ha & hv & hb). destruct (ih hb). split; [now constructor|assumption].
Qed.

Lemma cfix_apps ce h args : cfix ce (apps h args) -> cfix ce h.
Proof. unfold apps. induction args as [|a args ih] in h |- *; cbn [fold_left]; [easy|]. intros hc. now destruct (ih _ hc). Qed.

Section Contract.
  Context (H : KernameSet.t) (cn : list lean_name).

  (** A fixpoint of [canon_expr] is related to its contraction. *)
  Lemma contract_xequiv t : cfix (ce0 cn) t -> xequiv H cn cn t (contract_x H t).
  Proof.
    assert (heta : forall t, cfix (ce0 cn) t -> xequiv H cn cn t t -> xequiv H cn cn t (eta_x H t)).
    { intros u hc hr. unfold eta_x.
      destruct (peel_x u) as [d body] eqn:hp. destruct d as [|k ks]; [exact hr|].
      destruct (deapp_x body []) as [h args] eqn:hd.
      destruct (is_head_x H h && bvars_eqb args (ext_x_rec [] 0 (k :: ks))) eqn:e; [|exact hr].
      apply andb_prop in e as [eh ea]. apply bvars_eqb_inv in ea.
      destruct (is_head_const _ _ eh) as (c & us & ->).
      destruct (peel_x_inv _ _ _ hp) as (Δ & -> & ed).
      apply deapp_x_inv in hd. change (apps body []) with body in hd. rewrite ea, ed in hd.
      destruct (cfix_binders _ _ _ hc) as [hbs hbody].
      assert (hcc : cfix (ce0 cn) (XConst c us)) by (rewrite <- hd in hbody; exact (cfix_apps _ _ _ hbody)).
      destruct hcc as [hcn hus].
      rewrite <- hd. change (map XBVar (ext_x_rec [] 0 (List.rev (map is_let_b Δ)))) with (ext_vars Δ).
      apply xe_eta.
      - intros ->. discriminate ed.
      - cbn in eh. now rewrite hcn.
      - rewrite Forall_forall in hbs |- *. intros [n a|n a v] hin; specialize (hbs _ hin); cbn [binder_ok] in *.
        + now rewrite (cfix_canon _ _ hbs).
        + destruct hbs as [ha hv]. now rewrite (cfix_canon _ _ ha), (cfix_canon _ _ hv).
      - rewrite Forall_forall in hus |- *. intros l hl. now rewrite (hus l hl). }
    induction t as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn i x ih|s|s];
      cbn [contract_x cfix].
    - intros _. apply xe_bvar.
    - intros e. apply xe_sort. split; [reflexivity|congruence].
    - intros [_ hus]. apply xe_const; [reflexivity|]. induction hus; constructor; [split; congruence|assumption].
    - intros [h1 h2]. apply xe_app; auto.
    - intros (hn & h1 & h2). pose proof (xe_lam _ _ _ _ _ _ _ _ _ (name_equiv_refl n) (iha h1) (ihb h2)) as r.
      eapply xe_trans; [exact r|]. apply heta; [|exact (xequiv_refl_r _ _ _ _ _ r)].
      cbn. split; [exact hn|]. split; apply contract_cfix; assumption.
    - intros (hn & h1 & h2). apply xe_pi; [reflexivity|auto|auto].
    - intros (hn & h1 & h2 & h3).
      pose proof (xe_let _ _ _ _ _ _ _ _ _ _ _ (name_equiv_refl n) (iha h1) (ihv h2) (ihb h3)) as r.
      eapply xe_trans; [exact r|]. apply heta; [|exact (xequiv_refl_r _ _ _ _ _ r)].
      cbn. split; [exact hn|]. split; [|split]; apply contract_cfix; assumption.
    - intros [hn h]. apply xe_proj; [reflexivity|auto].
    - intros [].
    - intros [].
  Qed.
End Contract.

(** An expression is related to its normal form. *)
Lemma canon_term_xequiv H ns e u :
  ce_good (ce0 ns) -> canon_term H (ce0 ns) e = Some u -> xequiv H ns (map canon_name ns) e u.
Proof.
  intros hg. unfold canon_term. destruct (canon_expr (ce0 ns) e) as [t|] eqn:ht; [|discriminate]. intros [= <-].
  eapply xe_trans; [exact (canon_expr_xequiv H ns hg e t ht)|]. apply contract_xequiv.
  rewrite <- ce_fix_ce0. exact (canon_cfix _ _ _ hg ht).
Qed.

Theorem xequiv_complete H ns ns' e e' u :
  ce_good (ce0 ns) -> ce_good (ce0 ns') -> map canon_name ns = map canon_name ns' ->
  canon_term H (ce0 ns) e = Some u -> canon_term H (ce0 ns') e' = Some u -> xequiv H ns ns' e e'.
Proof.
  intros hg hg' hc h h'. pose proof (canon_term_xequiv _ _ _ _ hg h) as r.
  pose proof (canon_term_xequiv _ _ _ _ hg' h') as r'. rewrite <- hc in r'.
  exact (xe_trans _ _ _ _ _ _ _ r (xe_sym _ _ _ _ _ r')).
Qed.

(** Two expressions over parameters that render alike are [xequiv] exactly
    when they have the same normal form. *)
Corollary xequiv_iff H ns ns' e e' :
  ce_good (ce0 ns) -> ce_good (ce0 ns') -> map canon_name ns = map canon_name ns' ->
  xequiv H ns ns' e e' <-> exists u, canon_term H (ce0 ns) e = Some u /\ canon_term H (ce0 ns') e' = Some u.
Proof.
  intros hg hg' hc. split; [apply xequiv_sound|]. intros (u & h & h'). exact (xequiv_complete _ _ _ _ _ _ hg hg' hc h h').
Qed.

(** ** Lists matched one to one *)

(** [l] and [l'] match one to one by [R], in some order. *)
Definition matched {A B} (R : A -> B -> Prop) (l : list A) (l' : list B) : Prop :=
  exists l'', Permutation l' l'' /\ Forall2 R l l''.

Lemma F2_impl {A B} (R R' : A -> B -> Prop) l l' :
  Forall2 R l l' -> (forall a b, R a b -> R' a b) -> Forall2 R' l l'.
Proof. induction 1; constructor; auto. Qed.

Lemma omap_ext {A B} (f g : A -> option B) l : (forall x, f x = g x) -> omap f l = omap g l.
Proof. intros h. induction l as [|x l ih]; cbn; [reflexivity|]. now rewrite h, ih. Qed.

Lemma omap_perm {A B} (f : A -> option B) l l' L :
  Permutation l l' -> omap f l = Some L -> exists L', omap f l' = Some L' /\ Permutation L L'.
Proof.
  intros hp. induction hp as [|x l l' hp ih|x y l|l l' l'' h1 ih1 h2 ih2] in L |- *; cbn [omap].
  - intros [= <-]. now exists [].
  - destruct (f x) as [y|]; [|discriminate]. destruct (omap f l) as [ys|]; [|discriminate]. intros [= <-].
    destruct (ih _ eq_refl) as (L' & -> & hp'). exists (y :: L'). split; [reflexivity|]. now constructor.
  - destruct (f y) as [b|]; [|discriminate]. destruct (f x) as [a|]; [|discriminate].
    destruct (omap f l) as [ys|]; [|discriminate]. intros [= <-]. exists (a :: b :: ys). split; [reflexivity|].
    constructor.
  - intros h. destruct (ih1 _ h) as (L1 & e1 & p1). destruct (ih2 _ e1) as (L2 & e2 & p2).
    exists L2. split; [exact e2|]. now transitivity L1.
Qed.

(** Two lists whose images under [f] and [g] are permutations of each
    other match one to one, by equal images. *)
Lemma omap_matched {A B C} (f : A -> option C) (g : B -> option C) l l' L L' :
  omap f l = Some L -> omap g l' = Some L' -> Permutation L L' ->
  matched (fun a b => exists c, f a = Some c /\ g b = Some c) l l'.
Proof.
  intros h h' hp. apply omap_Forall2 in h, h'.
  apply Forall2_flip in h'. destruct (Permutation_Forall2 (Permutation_sym hp) h') as (l'' & hp' & h2).
  exists l''. split; [exact hp'|].
  clear hp hp' h'. induction h as [|a c l L hac _ ih] in l'', h2 |- *; inversion h2 as [|? b ? l2 hbc h2']; subst;
    constructor; [now exists c|exact (ih _ h2')].
Qed.

Lemma Forall2_omap_eq {A B C} (f : A -> option C) (g : B -> option C) l l' :
  Forall2 (fun a b => exists c, f a = Some c /\ g b = Some c) l l' ->
  exists L, omap f l = Some L /\ omap g l' = Some L.
Proof.
  induction 1 as [|a b l l' (c & e1 & e2) _ (L & h1 & h2)]; [now exists []|]. cbn. rewrite e1, e2, h1, h2.
  now exists (c :: L).
Qed.

(** ** Declarations *)

(** At most 12 universe parameters, distinct after [canon_name]. *)
Definition params_ok (ns : list lean_name) : Prop := cenv_at ns 0 <> None.

Definition params_equiv (ns ns' : list lean_name) : Prop := Forall2 name_equiv ns ns'.

Lemma params_equiv_iff ns ns' : params_equiv ns ns' <-> map canon_name ns = map canon_name ns'.
Proof.
  unfold params_equiv. split.
  - induction 1 as [|n n' ns ns' h _ ih]; [reflexivity|]. cbn. apply canon_name_equiv in h. now rewrite h, ih.
  - induction ns as [|n ns ih] in ns' |- *; destruct ns' as [|n' ns']; cbn; try discriminate; [constructor|].
    intros [= e1 e2]. constructor; [now apply canon_name_equiv|exact (ih _ e2)].
Qed.

Lemma cenv_at_0_iff ns ce : cenv_at ns 0 = Some ce <->
  ce = ce0 ns /\ List.length ns <= 12 /\ names_unique (map canon_name ns) = true.
Proof.
  unfold cenv_at. rewrite N.shiftr_0_l. cbn [N.eqb negb orb]. rewrite orb_false_r.
  destruct (Nat.ltb 12 (List.length ns)) eqn:e1; cbn [orb negb].
  - apply Nat.ltb_lt in e1. split; [discriminate|lia].
  - apply Nat.ltb_ge in e1. destruct (names_unique _); cbn [negb].
    + unfold ce0. rewrite unmasked_at_0. split; [intros [= <-]; auto|intros (-> & _); reflexivity].
    + split; [discriminate|intros (_ & _ & e); discriminate].
Qed.

Lemma params_ok_iff ns : params_ok ns <-> cenv_at ns 0 = Some (ce0 ns).
Proof.
  unfold params_ok. split; [|congruence]. destruct (cenv_at ns 0) as [ce|] eqn:e; [|contradiction].
  intros _. now rewrite <- (cenv_at_ce0 _ _ e).
Qed.

Lemma params_transfer ns ns' :
  params_ok ns -> params_equiv ns ns' ->
  cenv_at ns 0 = Some (ce0 ns) /\ cenv_at ns' 0 = Some (ce0 ns') /\ map canon_name ns = map canon_name ns' /\
  ce_good (ce0 ns) /\ ce_good (ce0 ns').
Proof.
  intros hp he. apply params_ok_iff in hp. pose proof he as hl. apply Forall2_length in hl.
  apply params_equiv_iff in he. pose proof hp as hp'. apply cenv_at_0_iff in hp' as (_ & h12 & hu).
  assert (hp2 : cenv_at ns' 0 = Some (ce0 ns')) by (apply cenv_at_0_iff; rewrite <- he, <- hl; auto).
  split; [exact hp|]. split; [exact hp2|]. split; [exact he|].
  split; [exact (cenv_at_good0 _ _ hp)|exact (cenv_at_good0 _ _ hp2)].
Qed.

Definition body_equiv H ns ns' (o o' : option xexpr) : Prop :=
  match o, o' with
  | Some b, Some b' => xequiv H ns ns' b b'
  | None, None => True
  | _, _ => False
  end.

(** A constructor type: the binder names of its first [np] products (the
    parameters) are not compared. *)
Inductive ctor_type_equiv H ns ns' : nat -> xexpr -> xexpr -> Prop :=
| cte_end t t' : xequiv H ns ns' t t' -> ctor_type_equiv H ns ns' 0 t t'
| cte_param np n n' a a' b b' : xequiv H ns ns' a a' -> ctor_type_equiv H ns ns' np b b' ->
    ctor_type_equiv H ns ns' (S np) (XPi n a b) (XPi n' a' b').

Definition ctor_equiv H ns ns' np (k k' : xctor) : Prop :=
  name_equiv (xk_name k) (xk_name k') /\ xk_nfields k = xk_nfields k' /\
  ctor_type_equiv H ns ns' np (xk_type k) (xk_type k').

Definition rule_equiv H ns ns' (q q' : xrule) : Prop :=
  name_equiv (xru_ctor q) (xru_ctor q') /\ xru_nfields q = xru_nfields q' /\ xequiv H ns ns' (xru_rhs q) (xru_rhs q').

(** One rule per constructor ([ctors], in normal form), by the normal
    form of the constructor name of the rule. *)
Definition one_rule_each (ctors : list lean_name) (rs : list xrule) : Prop :=
  List.length rs = List.length ctors /\
  Forall (fun c => List.length (filter (fun q => name_eqb (canon_name (xru_ctor q)) c) rs) = 1) ctors.

Definition rec_equiv H (ctors : list lean_name) (r r' : xrec) : Prop :=
  name_equiv (xrec_name r) (xrec_name r') /\ params_ok (xrec_univs r) /\ params_equiv (xrec_univs r) (xrec_univs r') /\
  xequiv H (xrec_univs r) (xrec_univs r') (xrec_type r) (xrec_type r') /\
  one_rule_each ctors (xrec_rules r) /\
  matched (rule_equiv H (xrec_univs r) (xrec_univs r')) (xrec_rules r) (xrec_rules r') /\
  xrec_nparams r = xrec_nparams r' /\ xrec_nindices r = xrec_nindices r' /\
  xrec_nmotives r = xrec_nmotives r' /\ xrec_nminors r = xrec_nminors r'.

Inductive lean_decl_equiv (H : KernameSet.t) : xdecl -> xdecl -> Prop :=
| de_const c c' :
    name_equiv (xc_name c) (xc_name c') -> params_ok (xc_univs c) -> params_equiv (xc_univs c) (xc_univs c') ->
    xequiv H (xc_univs c) (xc_univs c') (xc_type c) (xc_type c') ->
    body_equiv H (xc_univs c) (xc_univs c') (xc_body c) (xc_body c') ->
    lean_decl_equiv H (XDConst c) (XDConst c')
| de_ind i i' :
    name_equiv (xi_name i) (xi_name i') -> params_ok (xi_univs i) -> params_equiv (xi_univs i) (xi_univs i') ->
    xequiv H (xi_univs i) (xi_univs i') (xi_type i) (xi_type i') ->
    xi_nparams i = xi_nparams i' -> (exists ps, pi_names (xi_nparams i) (xi_type i) = Some ps) ->
    xi_nindices i = xi_nindices i' -> xi_recursive i = xi_recursive i' ->
    Forall2 (ctor_equiv H (xi_univs i) (xi_univs i') (xi_nparams i)) (xi_ctors i) (xi_ctors i') ->
    matched (rec_equiv H (map (fun k => canon_name (xk_name k)) (xi_ctors i))) (xi_recs i) (xi_recs i') ->
    lean_decl_equiv H (XDInd i) (XDInd i')
| de_quot q q' :
    xq_kind q = xq_kind q' -> name_equiv (xq_name q) (xq_name q') -> params_ok (xq_univs q) ->
    params_equiv (xq_univs q) (xq_univs q') -> xequiv H (xq_univs q) (xq_univs q') (xq_type q) (xq_type q') ->
    lean_decl_equiv H (XDQuot q) (XDQuot q').

(** ** Files *)

Definition decls_equiv (H : KernameSet.t) (ds ds' : list xdecl) : Prop := matched (lean_decl_equiv H) ds ds'.

(** The normal form of the declarations of a file, if any. *)
Definition nf_of (f : lfile) : option (list xdecl) :=
  match resolve f with IOk ds => canon_x ds | _ => None end.

Definition lean_equiv (f f' : lfile) : Prop :=
  (nf_of f = None /\ nf_of f' = None) \/
  exists ds ds', resolve f = IOk ds /\ resolve f' = IOk ds' /\ canon_x ds <> None /\ canon_x ds' <> None /\
    decls_equiv (heads_of ds) ds ds'.

(** ** Products and constructor types *)

Lemma pi_names_length n t ps : pi_names n t = Some ps -> List.length ps = n.
Proof.
  induction n as [|n ih] in t, ps |- *; cbn [pi_names]; [now intros [= <-]|].
  destruct t; try discriminate. destruct (pi_names n t2) as [ps'|] eqn:e; [|discriminate].
  intros [= <-]. cbn. now rewrite (ih _ _ e).
Qed.

Lemma pi_names_ct H ce n t ps u :
  pi_names n t = Some ps -> canon_term H ce t = Some u -> exists ps', pi_names n u = Some ps'.
Proof.
  induction n as [|n ih] in t, ps, u |- *; cbn [pi_names]; [eauto|].
  destruct t as [| | | | |x a b| | | |]; try discriminate.
  destruct (pi_names n b) as [ps0|] eqn:e; [|discriminate]. intros _.
  rewrite ct_pi. destruct (canon_term H ce a) as [A|]; [|discriminate].
  destruct (canon_term H ce b) as [B|] eqn:hb; [|discriminate]. intros [= <-].
  destruct (ih _ _ _ e hb) as (ps' & hps'). cbn. rewrite hps'. eauto.
Qed.

Lemma ct_not_pi_eta H t x A B : eta_x H t = XPi x A B -> t = XPi x A B.
Proof.
  intros e. destruct (eta_x_cases H t) as [e'|[_ hh]]; [congruence|].
  rewrite e in hh. discriminate hh.
Qed.

Lemma chain_not_pi k x A B : nat_chain k <> XPi x A B.
Proof. destruct k; discriminate. Qed.

Lemma ct_pi_inv H ce t x A B :
  canon_term H ce t = Some (XPi x A B) ->
  exists n a b, t = XPi n a b /\ x = canon_name n /\ canon_term H ce a = Some A /\ canon_term H ce b = Some B.
Proof.
  destruct t as [i|l|n us|f a|n a b|n a b|n a v b|tn i s|s|s].
  - discriminate.
  - rewrite ct_sort. destruct (ce_level ce l); discriminate.
  - rewrite ct_const. destruct (omap _ us); discriminate.
  - rewrite ct_app. destruct (canon_term H ce f), (canon_term H ce a); discriminate.
  - rewrite ct_lam. destruct (canon_term H ce a), (canon_term H ce b); try discriminate.
    intros [= e]. apply ct_not_pi_eta in e. discriminate.
  - rewrite ct_pi. destruct (canon_term H ce a) as [A'|] eqn:ha; [|discriminate].
    destruct (canon_term H ce b) as [B'|] eqn:hb; [|discriminate]. intros [= <- <- <-]. now exists n, a, b.
  - rewrite ct_let. destruct (canon_term H ce a), (canon_term H ce v), (canon_term H ce b); try discriminate.
    intros [= e]. apply ct_not_pi_eta in e. discriminate.
  - rewrite ct_proj. destruct (canon_term H ce s); discriminate.
  - unfold canon_term. cbn [canon_expr]. destruct (decimal_value s) as [k|]; [|discriminate].
    destruct (100000 <? k)%N; [discriminate|]. cbn. rewrite contract_chain. intros [= e].
    exfalso. exact (chain_not_pi _ _ _ _ e).
  - discriminate.
Qed.

Lemma pi_names_raw H ce n t u ps : canon_term H ce t = Some u -> pi_names n u = Some ps -> exists ps', pi_names n t = Some ps'.
Proof.
  induction n as [|n ih] in t, u, ps |- *; cbn [pi_names]; [eauto|].
  destruct u as [| | | | |x A B| | | |]; try discriminate.
  destruct (pi_names n B) as [ps0|] eqn:e; [|discriminate]. intros hu _.
  destruct (ct_pi_inv _ _ _ _ _ _ hu) as (n0 & a & b & -> & _ & _ & hb).
  destruct (ih _ _ _ hb e) as (ps' & h). cbn. rewrite h. eauto.
Qed.

(** The type of a constructor in normal form: [canon_term], then the
    parameters renamed. *)
Definition crn H ce (params : list lean_name) (t : xexpr) : option xexpr :=
  match canon_term H ce t with Some u => rename_pis params u | None => None end.

Lemma crn_pi H ce p ps n a b :
  crn H ce (p :: ps) (XPi n a b) =
  match canon_term H ce a, crn H ce ps b with Some A, Some B => Some (XPi p A B) | _, _ => None end.
Proof.
  unfold crn. rewrite ct_pi. destruct (canon_term H ce a), (canon_term H ce b); cbn; try reflexivity;
    now destruct (rename_pis ps _).
Qed.

Lemma cte_sound H ns ns' np t t' :
  ctor_type_equiv H ns ns' np t t' -> forall params, List.length params = np ->
  exists z, crn H (ce0 ns) params t = Some z /\ crn H (ce0 ns') params t' = Some z.
Proof.
  induction 1 as [t t' h|np n n' a a' b b' ha _ ih]; intros params hl.
  - destruct params; [|discriminate]. destruct (xequiv_sound _ _ _ _ _ h) as (u & h1 & h2).
    exists u. unfold crn. now rewrite h1, h2.
  - destruct params as [|p ps]; [discriminate|]. injection hl as hl.
    destruct (xequiv_sound _ _ _ _ _ ha) as (A & h1 & h2). destruct (ih _ hl) as (B & h3 & h4).
    exists (XPi p A B). rewrite !crn_pi, h1, h2, h3, h4. now split.
Qed.

Lemma cte_complete H ns ns' np t t' params z :
  ce_good (ce0 ns) -> ce_good (ce0 ns') -> map canon_name ns = map canon_name ns' -> List.length params = np ->
  crn H (ce0 ns) params t = Some z -> crn H (ce0 ns') params t' = Some z -> ctor_type_equiv H ns ns' np t t'.
Proof.
  intros hg hg' hc. induction np as [|np ih] in params, t, t', z |- *; intros hl h h'.
  - destruct params; [|discriminate]. constructor. unfold crn in h, h'. cbn in h, h'.
    destruct (canon_term H _ t) eqn:e1; [|discriminate]. destruct (canon_term H _ t') eqn:e2; [|discriminate].
    injection h as ->. injection h' as ->. exact (xequiv_complete _ _ _ _ _ _ hg hg' hc e1 e2).
  - destruct params as [|p ps]; [discriminate|]. injection hl as hl.
    unfold crn in h, h'. destruct (canon_term H _ t) as [u|] eqn:e1; [|discriminate].
    destruct (canon_term H _ t') as [u'|] eqn:e2; [|discriminate].
    destruct u as [| | | | |x A B| | | |]; try discriminate. destruct u' as [| | | | |x' A' B'| | | |]; try discriminate.
    cbn [rename_pis] in h, h'.
    destruct (rename_pis ps B) as [B0|] eqn:r1; [|discriminate]. destruct (rename_pis ps B') as [B0'|] eqn:r2; [|discriminate].
    rewrite <- h' in h. injection h as -> ->.
    destruct (ct_pi_inv _ _ _ _ _ _ e1) as (n & a & b & -> & _ & ha & hb).
    destruct (ct_pi_inv _ _ _ _ _ _ e2) as (n' & a' & b' & -> & _ & ha' & hb').
    constructor; [exact (xequiv_complete _ _ _ _ _ _ hg hg' hc ha ha')|].
    apply (ih b b' ps B0' hl); unfold crn; [now rewrite hb|now rewrite hb'].
Qed.

Lemma canon_ctor_crn H ce params k :
  canon_ctor H ce params k =
  option_map (fun ty => {| xk_name := canon_name (xk_name k); xk_type := ty; xk_nfields := xk_nfields k |})
    (crn H ce params (xk_type k)).
Proof.
  unfold canon_ctor, crn. destruct (canon_term H ce (xk_type k)); [|reflexivity]. now destruct (rename_pis _ _).
Qed.

Lemma canon_ctor_names H ce params ks cs :
  omap (canon_ctor H ce params) ks = Some cs -> map xk_name cs = map (fun k => canon_name (xk_name k)) ks.
Proof.
  intros e. apply omap_Forall2 in e. induction e as [|k c ks cs hk _ ih]; [reflexivity|]. cbn. rewrite ih.
  rewrite canon_ctor_crn in hk. destruct (crn _ _ _ _); [|discriminate]. now injection hk as <-.
Qed.

(** ** Rules *)

Definition rule_c H ce (q : xrule) : option xrule :=
  option_map (fun rhs => {| xru_ctor := canon_name (xru_ctor q); xru_nfields := xru_nfields q; xru_rhs := rhs |})
    (canon_term H ce (xru_rhs q)).

Lemma canon_rec_at_eq H ctors m r :
  canon_rec_at H ctors m r =
  match cenv_at (xrec_univs r) m with
  | Some ce =>
    match canon_term H ce (xrec_type r), omap (rule_c H ce) (xrec_rules r) with
    | Some ty, Some rules0 =>
      match order_rules ctors rules0 with
      | Some rules =>
        Some {| xrec_name := canon_name (xrec_name r); xrec_univs := ce_canon ce; xrec_type := ty; xrec_rules := rules;
                xrec_nparams := xrec_nparams r; xrec_nindices := xrec_nindices r; xrec_nmotives := xrec_nmotives r;
                xrec_nminors := xrec_nminors r |}
      | None => None
      end
    | _, _ => None
    end
  | None => None
  end.
Proof.
  unfold canon_rec_at. destruct (cenv_at _ m) as [ce|]; [|reflexivity].
  rewrite (omap_ext _ (rule_c H ce)); [|intros q; unfold rule_c; now destruct (canon_term H ce (xru_rhs q))].
  destruct (canon_term H ce _); [|reflexivity]. reflexivity.
Qed.

Lemma pick_perm (l l' : list xrule) :
  Permutation l l' ->
  match l with [r] => Some r | _ => None end = match l' with [r] => Some r | _ => None end.
Proof.
  intros hp. destruct l as [|r [|r2 l]].
  - now apply Permutation_nil in hp as ->.
  - now apply Permutation_length_1_inv in hp as ->.
  - apply Permutation_length in hp. destruct l' as [|? [|]]; cbn in hp; try lia. reflexivity.
Qed.

Lemma order_rules_perm ctors L L' : Permutation L L' -> order_rules ctors L = order_rules ctors L'.
Proof.
  intros hp. unfold order_rules. rewrite (Permutation_length hp).
  destruct (negb _); [reflexivity|]. apply omap_ext. intros c. apply pick_perm. now apply Permutation_filter.
Qed.

Lemma filter_length_Forall2 {A B} (P : A -> bool) (Q : B -> bool) (R : A -> B -> Prop) l l' :
  Forall2 R l l' -> (forall a b, R a b -> P a = Q b) -> List.length (filter P l) = List.length (filter Q l').
Proof.
  intros h hpq. induction h as [|a b l l' hab _ ih]; [reflexivity|]. cbn. rewrite (hpq _ _ hab).
  destruct (Q b); cbn; auto.
Qed.

Lemma rule_c_ctor H ce q x : rule_c H ce q = Some x -> xru_ctor x = canon_name (xru_ctor q).
Proof. unfold rule_c. destruct (canon_term _ _ _); [|discriminate]. now intros [= <-]. Qed.

Lemma order_rules_some H ce ctors rs L :
  one_rule_each ctors rs -> omap (rule_c H ce) rs = Some L -> exists R, order_rules ctors L = Some R.
Proof.
  intros [hl hall] hL. apply omap_Forall2 in hL. unfold order_rules.
  rewrite <- (Forall2_length hL), hl, Nat.eqb_refl. cbn [negb].
  enough (h : forall c, In c ctors -> exists r, match filter (fun r => name_eqb (xru_ctor r) c) L with
    | [r] => Some r | _ => None end = Some r).
  { clear hall hl. induction ctors as [|c cs ih]; [now eexists|]. cbn [omap].
    destruct (h c (or_introl eq_refl)) as (r & ->). destruct ih as (R & ->); [intros; apply h; now right|].
    now eexists. }
  intros c hc. eapply Forall_forall in hall; [|exact hc].
  rewrite (filter_length_Forall2 _ (fun r => name_eqb (xru_ctor r) c) _ _ _ hL) in hall.
  2:{ intros q x hx. now rewrite (rule_c_ctor _ _ _ _ hx). }
  destruct (filter _ L) as [|r [|]]; cbn in hall; try lia. now exists r.
Qed.

Lemma order_rules_one H ce ctors rs L R :
  omap (rule_c H ce) rs = Some L -> order_rules ctors L = Some R -> one_rule_each ctors rs.
Proof.
  intros hL ho. apply omap_Forall2 in hL. unfold order_rules in ho.
  destruct (Nat.eqb (List.length L) (List.length ctors)) eqn:e; [|discriminate]. apply Nat.eqb_eq in e.
  split; [now rewrite (Forall2_length hL)|]. cbn [negb] in ho. apply omap_Forall2 in ho.
  apply Forall_forall. intros c hc. destruct (Forall2_In_l _ _ _ _ ho hc) as (r & _ & hr).
  rewrite (filter_length_Forall2 _ (fun r => name_eqb (xru_ctor r) c) _ _ _ hL).
  2:{ intros q x hx. now rewrite (rule_c_ctor _ _ _ _ hx). }
  destruct (filter _ L) as [|r' [|]]; cbn in hr |- *; try discriminate. reflexivity.
Qed.

Lemma order_rules_out_perm ctors L R : NoDup ctors -> order_rules ctors L = Some R -> Permutation L R.
Proof.
  intros hnd ho. destruct (order_rules_spec _ _ _ ho) as [hf hin].
  assert (hmap : map xru_ctor R = ctors).
  { clear -hf. induction hf as [|c r cs rs e _ ih]; [reflexivity|]. cbn. now rewrite e, ih. }
  assert (hlen : List.length L = List.length ctors).
  { unfold order_rules in ho. destruct (Nat.eqb (List.length L) (List.length ctors)) eqn:e; [|discriminate].
    now apply Nat.eqb_eq. }
  symmetry. apply NoDup_Permutation_bis.
  - rewrite <- hmap in hnd. now apply NoDup_map_inv in hnd.
  - rewrite hlen, <- hmap, length_map. lia.
  - intros r hr. eapply Forall_forall in hin; [|exact hr]. exact hin.
Qed.

Lemma matched_impl {A B} (R R' : A -> B -> Prop) l l' :
  (forall a b, In a l -> R a b -> R' a b) -> matched R l l' -> matched R' l l'.
Proof.
  intros h (l'' & hp & hf). exists l''. split; [exact hp|]. clear hp.
  induction hf as [|a b l l'' hab _ ih]; [constructor|]. constructor; [apply h; [now left|exact hab]|].
  apply ih. intros a' b' ha. apply h. now right.
Qed.

Lemma rule_sound H ns ns' q q' :
  rule_equiv H ns ns' q q' -> exists x, rule_c H (ce0 ns) q = Some x /\ rule_c H (ce0 ns') q' = Some x.
Proof.
  intros (hn & hf & he). destruct (xequiv_sound _ _ _ _ _ he) as (u & h1 & h2). unfold rule_c. rewrite h1, h2.
  apply canon_name_equiv in hn. rewrite hn, hf. now eexists.
Qed.

Lemma rule_complete H ns ns' q q' x :
  ce_good (ce0 ns) -> ce_good (ce0 ns') -> map canon_name ns = map canon_name ns' ->
  rule_c H (ce0 ns) q = Some x -> rule_c H (ce0 ns') q' = Some x -> rule_equiv H ns ns' q q'.
Proof.
  intros hg hg' hc. unfold rule_c. destruct (canon_term H _ (xru_rhs q)) as [u|] eqn:e1; [|discriminate].
  destruct (canon_term H _ (xru_rhs q')) as [u'|] eqn:e2; [|discriminate]. intros [= <-] [= e3 e4 e5].
  split; [now apply canon_name_equiv|]. split; [congruence|]. subst u'.
  exact (xequiv_complete _ _ _ _ _ _ hg hg' hc e1 e2).
Qed.

(** ** Recursors *)

Lemma rec_sound H ctors r r' :
  rec_equiv H ctors r r' -> exists y, canon_rec_at H ctors 0 r = Some y /\ canon_rec_at H ctors 0 r' = Some y.
Proof.
  intros (hn & hok & hpe & hty & hone & (l'' & hp & hf) & e1 & e2 & e3 & e4).
  destruct (params_transfer _ _ hok hpe) as (hc1 & hc2 & hcn & _ & _).
  rewrite !canon_rec_at_eq, hc1, hc2.
  destruct (xequiv_sound _ _ _ _ _ hty) as (ty & ht1 & ht2). rewrite ht1, ht2.
  assert (hf' : Forall2 (fun a b => exists c, rule_c H (ce0 (xrec_univs r)) a = Some c /\
                                             rule_c H (ce0 (xrec_univs r')) b = Some c) (xrec_rules r) l'').
  { apply (F2_impl _ _ _ _ hf). intros a b h. exact (rule_sound _ _ _ _ _ h). }
  destruct (Forall2_omap_eq _ _ _ _ hf') as (L & hL & hL'').
  destruct (omap_perm _ _ _ _ (Permutation_sym hp) hL'') as (L' & hL' & hpL).
  rewrite hL, hL'. rewrite <- (order_rules_perm ctors _ _ hpL).
  destruct (order_rules_some _ _ _ _ _ hone hL) as (R & ->).
  apply canon_name_equiv in hn. rewrite hn, e1, e2, e3, e4. cbn [ce_canon ce0]. rewrite hcn. now eexists.
Qed.

Lemma rec_complete H ctors r r' y :
  NoDup ctors -> canon_rec_at H ctors 0 r = Some y -> canon_rec_at H ctors 0 r' = Some y -> rec_equiv H ctors r r'.
Proof.
  intros hnd. rewrite !canon_rec_at_eq.
  destruct (cenv_at (xrec_univs r) 0) as [ce|] eqn:hc1; [|discriminate].
  destruct (cenv_at (xrec_univs r') 0) as [ce'|] eqn:hc2; [|discriminate].
  pose proof (cenv_at_good0 _ _ hc1) as hg. pose proof (cenv_at_good0 _ _ hc2) as hg'.
  rewrite (cenv_at_ce0 _ _ hc1) in hc1 |- *. rewrite (cenv_at_ce0 _ _ hc2) in hc2 |- *.
  destruct (canon_term H _ (xrec_type r)) as [ty|] eqn:ht1; [|discriminate].
  destruct (omap (rule_c H _) (xrec_rules r)) as [L|] eqn:hL; [|discriminate].
  destruct (order_rules ctors L) as [R|] eqn:ho; [|discriminate].
  destruct (canon_term H _ (xrec_type r')) as [ty'|] eqn:ht2; [|discriminate].
  destruct (omap (rule_c H _) (xrec_rules r')) as [L'|] eqn:hL'; [|discriminate].
  destruct (order_rules ctors L') as [R'|] eqn:ho'; [|discriminate].
  intros [= <-] [= en eu et er e1 e2 e3 e4]. subst ty' R'. cbn [ce_canon ce0] in eu.
  assert (hok : params_ok (xrec_univs r)) by (unfold params_ok; congruence).
  split; [now apply canon_name_equiv|]. split; [exact hok|]. split; [now apply params_equiv_iff|].
  split; [exact (xequiv_complete _ _ _ _ _ _ hg hg' (eq_sym eu) ht1 ht2)|].
  split; [exact (order_rules_one _ _ _ _ _ _ hL ho)|].
  split.
  - pose proof (order_rules_out_perm _ _ _ hnd ho) as p1. pose proof (order_rules_out_perm _ _ _ hnd ho') as p2.
    apply (matched_impl (fun a b => exists c, rule_c H (ce0 (xrec_univs r)) a = Some c /\
                                            rule_c H (ce0 (xrec_univs r')) b = Some c)).
    { intros a b _ (c & h1 & h2). exact (rule_complete _ _ _ _ _ c hg hg' (eq_sym eu) h1 h2). }
    exact (omap_matched _ _ _ _ _ _ hL hL' (Permutation_trans p1 (Permutation_sym p2))).
  - repeat split; congruence.
Qed.

(** ** Declarations *)

Lemma canon_const_eq H m c :
  canon_decl_at H m (XDConst c) =
  match cenv_at (xc_univs c) m with
  | Some ce =>
    match canon_term H ce (xc_type c) with
    | Some ty =>
      match xc_body c with
      | Some b => option_map (fun b' => XDConst {| xc_name := canon_name (xc_name c); xc_univs := ce_canon ce;
                     xc_type := ty; xc_body := Some b'; xc_theorem := false |}) (canon_term H ce b)
      | None => Some (XDConst {| xc_name := canon_name (xc_name c); xc_univs := ce_canon ce; xc_type := ty;
                                 xc_body := None; xc_theorem := false |})
      end
    | None => None
    end
  | None => None
  end.
Proof.
  cbn [canon_decl_at]. destruct (cenv_at _ m); [|reflexivity]. destruct (canon_term _ _ _); [|reflexivity].
  destruct (xc_body c); [|reflexivity]. now destruct (canon_term _ _ _).
Qed.

Lemma NoDup_names_recs y : NoDup (map name_key (names_of (XDInd y))) ->
  NoDup (map (fun r => render_name (xrec_name r)) (xi_recs y)) /\ NoDup (map xk_name (xi_ctors y)).
Proof.
  cbn [names_of]. intros h. rewrite map_cons, map_app in h. apply NoDup_cons_iff in h as [_ h].
  apply NoDup_app_inv in h as (h1 & h2 & _). split.
  - rewrite map_map in h2. apply (NoDup_map_inv (fun s => (MPfile [], s) : kername)). now rewrite map_map.
  - now apply NoDup_name_key.
Qed.

Lemma sort_recs_perm (rs rs' : list xrec) :
  Permutation rs rs' -> NoDup (map (fun r => render_name (xrec_name r)) (sort_by (fun r => render_name (xrec_name r)) rs)) ->
  sort_by (fun r => render_name (xrec_name r)) rs = sort_by (fun r => render_name (xrec_name r)) rs'.
Proof.
  intros hp hnd. apply (sorted_perm_eq (fun r => render_name (xrec_name r))); [apply sort_by_sorted|apply sort_by_sorted| |exact hnd].
  eapply Permutation_trans; [apply sort_by_perm|]. eapply Permutation_trans; [exact hp|].
  symmetry. apply sort_by_perm.
Qed.

Theorem decl_sound H d d' y :
  lean_decl_equiv H d d' -> canon_decl_at H 0 d = Some y -> NoDup (map name_key (names_of y)) ->
  canon_decl_at H 0 d' = Some y.
Proof.
  intros he. destruct he as [c c' hn hok hpe hty hb|i i' hn hok hpe hty hnp [ps hps] hni hrec hcs hrs
    |q q' hk hn hok hpe hty].
  - destruct (params_transfer _ _ hok hpe) as (hc1 & hc2 & hcn & _ & _). rewrite !canon_const_eq, hc1, hc2.
    destruct (xequiv_sound _ _ _ _ _ hty) as (ty & ht1 & ht2). rewrite ht1, ht2.
    apply canon_name_equiv in hn. cbn [ce_canon ce0]. rewrite hn, hcn.
    unfold body_equiv in hb. destruct (xc_body c), (xc_body c'); try contradiction; [|easy].
    destruct (xequiv_sound _ _ _ _ _ hb) as (b & hb1 & hb2). rewrite hb1, hb2. easy.
  - destruct (params_transfer _ _ hok hpe) as (hc1 & hc2 & hcn & _ & _). cbn [canon_decl_at]. rewrite hc1, hc2.
    destruct (xequiv_sound _ _ _ _ _ hty) as (ty & ht1 & ht2). rewrite ht1, ht2. rewrite <- hnp.
    destruct (pi_names_ct _ _ _ _ _ _ hps ht1) as (params & hparams). rewrite hparams.
    assert (hcs' : Forall2 (fun a b => exists z, canon_ctor H (ce0 (xi_univs i)) params a = Some z /\
                                                 canon_ctor H (ce0 (xi_univs i')) params b = Some z) (xi_ctors i) (xi_ctors i')).
    { apply (F2_impl _ _ _ _ hcs). intros k k' (hkn & hkf & hkt).
      destruct (cte_sound _ _ _ _ _ _ hkt params (pi_names_length _ _ _ hparams)) as (z & hz1 & hz2).
      rewrite !canon_ctor_crn, hz1, hz2. apply canon_name_equiv in hkn. rewrite hkn, hkf. now eexists. }
    destruct (Forall2_omap_eq _ _ _ _ hcs') as (cs & hcs1 & hcs2). rewrite hcs1, hcs2.
    pose proof (canon_ctor_names _ _ _ _ _ hcs1) as hnames.
    destruct hrs as (l'' & hp & hf).
    assert (hf' : Forall2 (fun a b => exists z, canon_rec_at H (map xk_name cs) 0 a = Some z /\
                                               canon_rec_at H (map xk_name cs) 0 b = Some z) (xi_recs i) l'').
    { apply (F2_impl _ _ _ _ hf). intros a b h. rewrite hnames. exact (rec_sound _ _ _ _ h). }
    destruct (Forall2_omap_eq _ _ _ _ hf') as (rs & hrs1 & hrs2).
    destruct (omap_perm _ _ _ _ (Permutation_sym hp) hrs2) as (rs' & hrs' & hprs).
    rewrite hrs1, hrs'. intros [= <-] hnd. apply canon_name_equiv in hn. rewrite hn, hni, hrec, hnp.
    cbn [ce_canon ce0]. rewrite hcn. do 2 f_equal.
    apply NoDup_names_recs in hnd as [hnd _]. cbn [xi_recs] in hnd.
    symmetry. now rewrite (sort_recs_perm _ _ hprs hnd).
  - destruct (params_transfer _ _ hok hpe) as (hc1 & hc2 & hcn & _ & _). cbn [canon_decl_at]. rewrite hc1, hc2.
    destruct (xequiv_sound _ _ _ _ _ hty) as (ty & ht1 & ht2). rewrite ht1, ht2.
    apply canon_name_equiv in hn. cbn [ce_canon ce0]. rewrite hn, hcn, hk. now intros [= <-].
Qed.

Theorem decl_complete H d d' y :
  canon_decl_at H 0 d = Some y -> canon_decl_at H 0 d' = Some y -> NoDup (map name_key (names_of y)) ->
  lean_decl_equiv H d d'.
Proof.
  intros h h' hnd. destruct d as [c|i|q], d' as [c'|i'|q'].
  all: cbn [canon_decl_at] in h, h'.
  all: destruct (cenv_at _ 0) as [ce|] eqn:hc1 in h; [|discriminate].
  all: destruct (cenv_at _ 0) as [ce'|] eqn:hc2 in h'; [|discriminate].
  all: pose proof (cenv_at_good0 _ _ hc1) as hg; pose proof (cenv_at_good0 _ _ hc2) as hg'.
  all: pose proof (cenv_at_ce0 _ _ hc1) as ece; subst ce; pose proof (cenv_at_ce0 _ _ hc2) as ece'; subst ce'.
  all: assert (hok : params_ok _) by (unfold params_ok; rewrite hc1; discriminate).
  all: destruct (canon_term H _ _) as [ty|] eqn:ht1 in h; [|discriminate].
  all: destruct (canon_term H _ _) as [ty'|] eqn:ht2 in h'; [|discriminate].
  all: try (destruct (match xc_body c with Some b => _ | None => _ end) as [bd|] eqn:hb1 in h; [|discriminate]).
  all: try (destruct (match xc_body c' with Some b => _ | None => _ end) as [bd'|] eqn:hb2 in h'; [|discriminate]).
  all: try (destruct (pi_names _ ty) as [ps|] eqn:hps in h; [|discriminate]).
  all: try (destruct (pi_names _ ty') as [ps'|] eqn:hps' in h'; [|discriminate]).
  all: try (destruct (omap (canon_ctor _ _ _) _) as [cs|] eqn:hcs in h; [|discriminate]).
  all: try (destruct (omap (canon_ctor _ _ _) _) as [cs'|] eqn:hcs' in h'; [|discriminate]).
  all: try (destruct (omap (canon_rec_at _ _ _) _) as [rs|] eqn:hrs in h; [|discriminate]).
  all: try (destruct (omap (canon_rec_at _ _ _) _) as [rs'|] eqn:hrs' in h'; [|discriminate]).
  all: injection h' as <-.
  all: try discriminate h.
  - injection h as en eu e3 e4. subst ty'. cbn [ce_canon ce0] in eu.
    apply de_const; [now apply canon_name_equiv|exact hok|now apply params_equiv_iff|
      exact (xequiv_complete _ _ _ _ _ _ hg hg' eu ht1 ht2)|].
    unfold body_equiv. subst bd'. destruct (xc_body c) as [b|], (xc_body c') as [b'|].
    + destruct (canon_term H _ b) as [B|] eqn:hb; [|discriminate].
      destruct (canon_term H _ b') as [B'|] eqn:hb'; [|discriminate].
      injection hb1 as <-. injection hb2 as ->. exact (xequiv_complete _ _ _ _ _ _ hg hg' eu hb hb').
    + destruct (canon_term H _ b); [|discriminate]. injection hb1 as <-. discriminate hb2.
    + destruct (canon_term H _ b'); [|discriminate]. injection hb2 as <-. discriminate hb1.
    + exact I.
  - injection h as en eu e3 e4 e5 e6 e7 e8. subst ty' cs'. cbn [ce_canon ce0] in eu.
    assert (hps0 : ps = ps') by congruence. subst ps'.
    destruct (pi_names_raw _ _ _ _ _ _ ht1 hps) as (ps0 & hps0).
    apply NoDup_names_recs in hnd as [hndr hndc]. cbn [xi_recs xi_ctors] in hndr, hndc.
    apply de_ind; [now apply canon_name_equiv|exact hok|now apply params_equiv_iff|
      exact (xequiv_complete _ _ _ _ _ _ hg hg' eu ht1 ht2)|congruence|now exists ps0|congruence|congruence| |].
    + apply omap_Forall2 in hcs, hcs'. pose proof (pi_names_length _ _ _ hps) as hpl.
      revert hcs'. generalize (xi_ctors i'). intros ks' hcs'.
      clear -hcs hcs' hg hg' eu hpl.
      induction hcs as [|k z ks zs hk _ ih] in ks', hcs' |- *.
      { inversion hcs'; constructor. }
      inversion hcs' as [|k' ? ks'' ? hk' hrest]; subst. constructor; [|exact (ih _ hrest)].
      rewrite !canon_ctor_crn in hk, hk'.
      destruct (crn H _ ps (xk_type k)) as [t1|] eqn:c1; [|discriminate].
      destruct (crn H _ ps (xk_type k')) as [t2|] eqn:c2; [|discriminate].
      injection hk as <-. injection hk' as e1 e2 e3. subst t2.
      split; [now apply canon_name_equiv|]. split; [congruence|].
      exact (cte_complete _ _ _ _ _ _ _ _ hg hg' eu hpl c1 c2).
    + rewrite <- (canon_ctor_names _ _ _ _ _ hcs).
      apply (matched_impl (fun a b => exists z, canon_rec_at H (map xk_name cs) 0 a = Some z /\
                                              canon_rec_at H (map xk_name cs) 0 b = Some z)).
      { intros a b _ (z & h1 & h2). exact (rec_complete _ _ _ _ _ hndc h1 h2). }
      apply (omap_matched _ _ _ _ _ _ hrs hrs').
      eapply Permutation_trans; [symmetry; apply sort_by_perm|]. rewrite e8. apply sort_by_perm.
  - injection h as ek en eu e4. subst ty'. cbn [ce_canon ce0] in eu.
    apply de_quot; [congruence|now apply canon_name_equiv|exact hok|now apply params_equiv_iff|
      exact (xequiv_complete _ _ _ _ _ _ hg hg' eu ht1 ht2)].
Qed.

(** ** Files *)

Lemma ct_ext H H' ce e : heads_eq H H' -> canon_term H ce e = canon_term H' ce e.
Proof. intros hh. unfold canon_term. destruct (canon_expr ce e); cbn; [|reflexivity]. f_equal. now apply contract_ext. Qed.

Lemma canon_rec_ext H H' ctors m r : heads_eq H H' -> canon_rec_at H ctors m r = canon_rec_at H' ctors m r.
Proof.
  intros hh. rewrite !canon_rec_at_eq. destruct (cenv_at _ m) as [ce|]; [|reflexivity].
  rewrite (ct_ext H H' _ _ hh), (omap_ext (rule_c H ce) (rule_c H' ce)); [reflexivity|].
  intros q. unfold rule_c. now rewrite (ct_ext H H' _ _ hh).
Qed.

Lemma canon_decl_ext H H' m d : heads_eq H H' -> canon_decl_at H m d = canon_decl_at H' m d.
Proof.
  intros hh. destruct d as [c|i|q].
  - rewrite !canon_const_eq. destruct (cenv_at _ m); [|reflexivity]. rewrite (ct_ext H H' _ _ hh).
    destruct (canon_term H' _ _); [|reflexivity]. destruct (xc_body c); [|reflexivity]. now rewrite (ct_ext H H' _ _ hh).
  - cbn [canon_decl_at]. destruct (cenv_at _ m) as [ce|]; [|reflexivity]. rewrite (ct_ext H H' _ _ hh).
    destruct (canon_term H' _ _); [|reflexivity]. destruct (pi_names _ _) as [ps|]; [|reflexivity].
    rewrite (omap_ext (canon_ctor H ce ps) (canon_ctor H' ce ps)).
    2:{ intros k. rewrite !canon_ctor_crn. unfold crn. now rewrite (ct_ext H H' _ _ hh). }
    destruct (omap _ _) as [cs|]; [|reflexivity].
    rewrite (omap_ext (canon_rec_at H (map xk_name cs) m) (canon_rec_at H' (map xk_name cs) m)); [reflexivity|].
    intros r. now apply canon_rec_ext.
  - cbn [canon_decl_at]. destruct (cenv_at _ m); [|reflexivity]. now rewrite (ct_ext H H' _ _ hh).
Qed.

Lemma omap_In_r {A B} (f : A -> option B) l L a b : omap f l = Some L -> In a l -> f a = Some b -> In b L.
Proof.
  intros h. apply omap_Forall2 in h. induction h as [|x y l L hxy _ ih]; [easy|].
  intros [<-|ha] hb; [left; congruence|right; now apply ih].
Qed.

Lemma keys_of_omap H m l L :
  omap (canon_decl_at H m) l = Some L -> forall k, In k (flat_map head_keys l) <-> In k (flat_map head_keys L).
Proof.
  intros h. apply omap_Forall2 in h. induction h as [|d y l L hd _ ih]; [easy|]. intros k. cbn [flat_map].
  rewrite !in_app_iff, ih, (head_keys_canon _ _ _ _ hd). reflexivity.
Qed.

Lemma heads_eq_of H H' l l' L L' :
  omap (canon_decl_at H 0) l = Some L -> omap (canon_decl_at H' 0) l' = Some L' -> Permutation L L' ->
  heads_eq (heads_of l) (heads_of l').
Proof.
  intros h h' hp k. apply Bool.eq_iff_eq_true. rewrite !heads_of_mem, (keys_of_omap _ _ _ _ h), (keys_of_omap _ _ _ _ h').
  split; apply Permutation_in; [|symmetry]; now apply Permutation_flat_map.
Qed.

Lemma NoDup_names_in L y : NoDup (map name_key (all_names L)) -> In y L -> NoDup (map name_key (names_of y)).
Proof. rewrite all_names_flat. intros h hy. exact (NoDup_flat_map_in _ _ _ _ h hy). Qed.

Lemma sort_decls_perm L L' :
  Permutation L L' -> NoDup (map xdecl_key L) -> sort_by xdecl_key L = sort_by xdecl_key L'.
Proof.
  intros hp hnd. apply (sorted_perm_eq xdecl_key); [apply sort_by_sorted|apply sort_by_sorted| |].
  - eapply Permutation_trans; [apply sort_by_perm|]. eapply Permutation_trans; [exact hp|]. symmetry. apply sort_by_perm.
  - eapply Permutation_NoDup; [|exact hnd]. apply Permutation_map. symmetry. apply sort_by_perm.
Qed.

Lemma NoDup_all_names_perm L L' : Permutation L L' -> NoDup (map name_key (all_names L)) -> NoDup (map name_key (all_names L')).
Proof.
  intros hp. apply Permutation_NoDup. apply Permutation_map. rewrite !all_names_flat. now apply Permutation_flat_map.
Qed.

Lemma pairs_sound H ds ds'' L :
  omap (canon_decl_at H 0) ds = Some L -> (forall y, In y L -> NoDup (map name_key (names_of y))) ->
  Forall2 (lean_decl_equiv H) ds ds'' ->
  Forall2 (fun a b => exists y, canon_decl_at H 0 a = Some y /\ canon_decl_at H 0 b = Some y) ds ds''.
Proof.
  intros hL hsub hf. apply omap_Forall2 in hL. induction hL as [|d y l L hdy _ ih] in ds'', hf, hsub |- *;
    inversion hf as [|? d'' ? l'' hde hrest]; subst; constructor.
  - exists y. split; [exact hdy|]. exact (decl_sound _ _ _ _ hde hdy (hsub y (or_introl eq_refl))).
  - apply ih; [intros y' hy'; apply hsub; now right|exact hrest].
Qed.

(** Declarations that match one to one by [lean_decl_equiv] have the same
    normal form. *)
Theorem decls_sound ds ds' xs : canon_x ds = Some xs -> decls_equiv (heads_of ds) ds ds' -> canon_x ds' = Some xs.
Proof.
  rewrite (canon_x_eq ds). set (H := heads_of ds).
  destruct (omap (canon_decl_at H 0) ds) as [L|] eqn:hL; [|discriminate].
  destruct (names_unique (all_names L)) eqn:hu; [|discriminate].
  destruct (lean_readable (sort_by xdecl_key L)) eqn:hr; [|discriminate]. intros [= <-] (ds'' & hp & hf).
  apply names_unique_spec in hu.
  pose proof (pairs_sound _ _ _ _ hL (fun y hy => NoDup_names_in _ _ hu hy) hf) as hf'.
  destruct (Forall2_omap_eq _ _ _ _ hf') as (L0 & hL0 & hL0''). rewrite hL in hL0. injection hL0 as <-.
  destruct (omap_perm _ _ _ _ (Permutation_sym hp) hL0'') as (L' & hL' & hpL).
  assert (hh : heads_eq H (heads_of ds')) by exact (heads_eq_of _ _ _ _ _ _ hL hL' hpL).
  rewrite canon_x_eq, (omap_ext (canon_decl_at (heads_of ds') 0) (canon_decl_at H 0));
    [|intros d; symmetry; now apply canon_decl_ext].
  rewrite hL'. rewrite (proj2 (names_unique_spec _) (NoDup_all_names_perm _ _ hpL hu)).
  rewrite <- (sort_decls_perm _ _ hpL (NoDup_decl_keys _ hu)), hr. reflexivity.
Qed.

(** Declarations with the same normal form match one to one by
    [lean_decl_equiv]. *)
Theorem decls_complete ds ds' xs : canon_x ds = Some xs -> canon_x ds' = Some xs -> decls_equiv (heads_of ds) ds ds'.
Proof.
  rewrite !canon_x_eq.
  destruct (omap (canon_decl_at (heads_of ds) 0) ds) as [L|] eqn:hL; [|discriminate].
  destruct (names_unique (all_names L)) eqn:hu; [|discriminate].
  destruct (lean_readable (sort_by xdecl_key L)); [|discriminate].
  destruct (omap (canon_decl_at (heads_of ds') 0) ds') as [L'|] eqn:hL'; [|discriminate].
  destruct (names_unique (all_names L')); [|discriminate].
  destruct (lean_readable (sort_by xdecl_key L')); [|discriminate].
  intros [= <-] [= e]. apply names_unique_spec in hu.
  assert (hp : Permutation L L').
  { transitivity (sort_by xdecl_key L); [symmetry; apply sort_by_perm|]. rewrite <- e. apply sort_by_perm. }
  pose proof (heads_eq_of _ _ _ _ _ _ hL hL' hp) as hh.
  rewrite (omap_ext (canon_decl_at (heads_of ds') 0) (canon_decl_at (heads_of ds) 0)) in hL';
    [|intros d; symmetry; now apply canon_decl_ext].
  apply (matched_impl (fun a b => exists y, canon_decl_at (heads_of ds) 0 a = Some y /\
                                           canon_decl_at (heads_of ds) 0 b = Some y)).
  - intros a b ha (y & h1 & h2). exact (decl_complete _ _ _ _ h1 h2 (NoDup_names_in _ _ hu (omap_In_r _ _ _ _ _ hL ha h1))).
  - exact (omap_matched _ _ _ _ _ _ hL hL' hp).
Qed.

Lemma norm_lean_nf f : norm_lean f = match nf_of f with Some xs => lfile_of xs | None => no_normal_form end.
Proof. unfold norm_lean, nf_of. destruct (resolve f); [|reflexivity..]. now destruct (canon_x _). Qed.

Lemma nf_of_resolve f xs : nf_of f = Some xs -> exists ds, resolve f = IOk ds /\ canon_x ds = Some xs.
Proof. unfold nf_of. destruct (resolve f) as [ds| |]; try discriminate. now exists ds. Qed.

Lemma norm_lean_nf_eq f f' : norm_lean f = norm_lean f' <-> nf_of f = nf_of f'.
Proof.
  rewrite !norm_lean_nf. split; [|now intros ->].
  destruct (nf_of f) as [xs|] eqn:h1, (nf_of f') as [xs'|] eqn:h2; try reflexivity; intros e.
  - destruct (nf_of_resolve _ _ h1) as (ds & r1 & c1). destruct (nf_of_resolve _ _ h2) as (ds' & r2 & c2).
    pose proof (resolve_lfile_of _ _ _ r1 c1) as e1. pose proof (resolve_lfile_of _ _ _ r2 c2) as e2.
    rewrite e in e1. congruence.
  - exfalso. apply (print_no_normal_form xs). now rewrite e.
  - exfalso. apply (print_no_normal_form xs'). now rewrite e.
Qed.

(** The kernel of [norm_lean]. *)
Theorem norm_lean_equiv f f' : norm_lean f = norm_lean f' <-> lean_equiv f f'.
Proof.
  rewrite norm_lean_nf_eq. unfold lean_equiv. split.
  - intros e. destruct (nf_of f) as [xs|] eqn:h1.
    + right. symmetry in e. destruct (nf_of_resolve _ _ h1) as (ds & r1 & c1).
      destruct (nf_of_resolve _ _ e) as (ds' & r2 & c2). exists ds, ds'.
      split; [exact r1|]. split; [exact r2|]. split; [congruence|]. split; [congruence|].
      exact (decls_complete _ _ _ c1 c2).
    + left. now split.
  - intros [[h1 h2]|(ds & ds' & r1 & r2 & c1 & c2 & hde)]; [congruence|].
    unfold nf_of. rewrite r1, r2. destruct (canon_x ds) as [xs|] eqn:e; [|contradiction].
    now rewrite (decls_sound _ _ _ e hde).
Qed.

(** A file with a normal form is [lean_equiv] to it. *)
Corollary lean_equiv_norm f : norm_lean f <> no_normal_form -> lean_equiv f (norm_lean f).
Proof. intros h. apply norm_lean_equiv. symmetry. now apply norm_lean_idem. Qed.
