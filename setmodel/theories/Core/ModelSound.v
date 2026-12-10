(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICAstUtils PCUICEquality PCUICTyping PCUICCumulSize PCUICGuardSpecification PCUICGlobalEnv
  PCUICContextSubst PCUICCtxInst PCUICCases PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus
  PCUICInduction PCUICClosed PCUICCaseInstantiation PCUICNatLiteralTyping PCUICNatLiteralShape PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelInterp ModelTelescope
  ModelInductive ModelCase ModelAbsSyntax ModelAbsSem.

(** * Soundness of typing and conversion in the model

    For a fixed environment and an interpretation [g] of its constants:
    a typed term denotes an element of its type, and convertible terms
    denote the same set, under every valuation satisfying the environment's
    constraints and every assignment of the variables that satisfies the
    context.  The proof is one induction over typing and conversion
    together, [typing_convSpec0_ind].  Without inductive declarations, the
    rules for inductives, matches, projections and fixpoints have premises
    that cannot hold, and cofixpoints are ruled out by the guard. *)

#[local] Transparent relevance_of_family.


Module ModelSound (Import Z : IZFU).
Include ModelAbsSem.ModelAbsSem Z.
Import L.

Set Default Goal Selector "!".
Local Arguments literal_rule_body {key md} _.
Local Arguments literal_rule_zero {key md} _.
Local Arguments literal_rule_next {key md} _.
Local Arguments literal_rule_header {key md} _.
Local Arguments literal_rule_zero_empty {key md} _.
Local Arguments literal_rule_next_view {key md} _.


(** ** Contexts *)

Fixpoint sat_ctx (g : genv) (v : valuation) (γ : nat -> ZFSet) (Γ : context) : SProp :=
  match Γ with
  | [] => TrueS
  | d :: Γ =>
    sat_ctx g v (fun n => γ (S n)) Γ ∧
    (γ 0 ∈ interp g v (fun n => γ (S n)) d.(decl_type)) ∧
    match d.(decl_body) with
    | Some b => γ 0 ≡ interp g v (fun n => γ (S n)) b
    | None => TrueS
    end
  end.

Lemma sat_ctx_nth g v Γ : forall γ n d,
  sat_ctx g v γ Γ -> nth_error Γ n = Some d ->
  (γ n ∈ interp g v (fun k => γ (S n + k)) d.(decl_type)) ∧
  match d.(decl_body) with
  | Some b => γ n ≡ interp g v (fun k => γ (S n + k)) b
  | None => TrueS
  end.
Proof.
  induction Γ as [|d' Γ IH]; intros γ n d hγ hn; [now destruct n|].
  destruct n as [|n]; cbn in hn.
  - injection hn as ->. destruct hγ as [_ [h1 h2]]. split; [exact h1|exact h2].
  - destruct hγ as [hγ _]. exact (IH _ n d hγ hn).
Qed.

(** ** Sorts *)

Lemma interp_tSort g v γ s : interp g v γ (tSort s) = interp_sort v s.
Proof. reflexivity. Qed.

Lemma to_csort_eq φ v (s s' : sort) :
  satisfies v φ -> eq_sort φ s s' -> Sort.to_csort v s = Sort.to_csort v s'.
Proof.
  intros hv e. destruct s, s'; cbn in e; try contradiction; try reflexivity.
  cbn. f_equal. now apply e.
Qed.

Lemma eq_sort_propositional φ (s s' : sort) :
  eq_sort φ s s' -> Sort.is_propositional s = Sort.is_propositional s'.
Proof. destruct s, s'; cbn; easy. Qed.

Lemma interp_sort_prop v (s : sort) :
  Sort.is_propositional s = true -> interp_sort v s = 𝒫 oneS.
Proof. destruct s; easy. Qed.

Lemma irrelevant_propositional (s : sort) :
  isSortRel s Irrelevant -> Sort.is_propositional s = true.
Proof. destruct s; cbn; easy. Qed.

Lemma in_type_univ v (s : sort) X :
  Sort.is_propositional s = false -> X ∈ interp_sort v s -> X ∈ 𝕍 (lvl v s).
Proof. destruct s; cbn; easy. Qed.

Lemma lvl_product_dom v (s1 s2 : sort) X :
  Sort.is_propositional s2 = false -> X ∈ interp_sort v s1 ->
  X ∈ 𝕍 (lvl v (Sort.sort_of_product s1 s2)).
Proof.
  intros hs2 hX. destruct s2; try discriminate.
  unfold lvl. rw to_csort_sort_of_product.
  destruct s1; cbn in *.
  - now apply sub_oneS_in_univ, ZFinpower.
  - now apply sub_oneS_in_univ, ZFinpower.
  - refine (univ_le_incl _ X hX). lia.
Qed.

Lemma lvl_product_cod v (s1 s2 : sort) X :
  Sort.is_propositional s2 = false -> X ∈ interp_sort v s2 ->
  X ∈ 𝕍 (lvl v (Sort.sort_of_product s1 s2)).
Proof.
  intros hs2 hX. destruct s2; try discriminate.
  unfold lvl. rw to_csort_sort_of_product.
  destruct s1; cbn in *; [exact hX|exact hX|].
  refine (univ_le_incl _ X hX). lia.
Qed.

Lemma product_sorted v (s1 s2 : sort) A B :
  A ∈ interp_sort v s1 -> (∀ a ∈ A, B a ∈ interp_sort v s2) ->
  (if Sort.is_propositional s2 then propPi A B
   else setPi (lvl v (Sort.sort_of_product s1 s2)) A B)
  ∈ interp_sort v (Sort.sort_of_product s1 s2).
Proof.
  intros hA hB. destruct (Sort.is_propositional s2) eqn:hs2.
  - destruct s2; try discriminate; destruct s1; apply propPi_in_prop.
  - assert (hT : interp_sort v (Sort.sort_of_product s1 s2) =
                 𝕍 (lvl v (Sort.sort_of_product s1 s2))).
    { destruct s2; try discriminate. unfold interp_sort, lvl.
      rw to_csort_sort_of_product. now destruct s1. }
    rw hT. apply setPi_typing.
    + now apply lvl_product_dom.
    + intros a ha. now apply lvl_product_cod, hB.
Qed.

Lemma lvl_product_eq φ v (s1 s2 s1' s2' : sort) :
  satisfies v φ -> eq_sort φ s1 s1' -> eq_sort φ s2 s2' ->
  lvl v (Sort.sort_of_product s1 s2) = lvl v (Sort.sort_of_product s1' s2').
Proof.
  intros hv e1 e2. unfold lvl. rw !to_csort_sort_of_product.
  now rw (to_csort_eq φ v s1 s1' hv e1) (to_csort_eq φ v s2 s2' hv e2).
Qed.

(** Lifts along [leq_sort] keep the kind of a sort and raise its level. *)
Lemma leq_sort_propositional φ (s s' : sort) :
  leq_sort φ s s' -> Sort.is_propositional s = Sort.is_propositional s'.
Proof. destruct s, s'; cbn; easy. Qed.

Lemma lvl_leq φ v (s s' : sort) : satisfies v φ -> leq_sort φ s s' -> lvl v s <= lvl v s'.
Proof.
  intros hv e. destruct s, s'; cbn in e |- *; try contradiction; try lia.
  unfold lvl; cbn. pose proof (e v hv). lia.
Qed.

Lemma interp_sort_leq φ v (s s' : sort) X :
  satisfies v φ -> leq_sort φ s s' -> X ∈ interp_sort v s -> X ∈ interp_sort v s'.
Proof.
  intros hv e hX. destruct s, s'; cbn in e |- *; try contradiction; try exact hX.
  unfold interp_sort in *; cbn in *. exact (univ_le_incl (e v hv) X hX).
Qed.

Lemma lvl_product_dom_leq φ v (s1 s1' s2 : sort) : satisfies v φ -> leq_sort φ s1 s1' ->
  lvl v (Sort.sort_of_product s1 s2) <= lvl v (Sort.sort_of_product s1' s2).
Proof.
  intros hv e. unfold lvl. rw !to_csort_sort_of_product.
  destruct s1, s1', s2; cbn in e |- *; try contradiction; try lia.
  pose proof (e v hv). lia.
Qed.

Lemma lvl_product_up φ v (sA sB s' : sort) : satisfies v φ ->
  leq_sort φ (Sort.sort_of_product sA sB) s' ->
  lvl v (Sort.sort_of_product sA sB) <= lvl v (Sort.sort_of_product sA s').
Proof.
  intros hv e. pose proof (sort_of_product_up φ sA sB s' e) as [_ e'].
  unfold lvl at 2. rw (to_csort_eq φ v _ _ hv e'). exact (lvl_leq φ v _ _ hv e).
Qed.

(** The codomains of a product formed at [s1, s2] fit in its level. *)
Lemma product_cod_incl v (s1 s2 : sort) X :
  Sort.is_propositional s2 = false -> X ∈ interp_sort v s2 ->
  X ⊂ 𝕍 (lvl v (Sort.sort_of_product s1 s2)).
Proof.
  intros hs hX x hx. exact (ZFuniv_trans _ _ _ hx (lvl_product_cod v s1 s2 X hs hX)).
Qed.

(** ** Instances *)

Lemma instance_val φ v u u' :
  satisfies v φ -> cmp_universe_instance (eq_universe φ) u u' ->
  forall i, val v (nth i u Universe.zero) = val v (nth i u' Universe.zero).
Proof.
  intros hv h. induction h as [|x y u u' hxy h IH]; intros [|i]; cbn; auto.
Qed.

(** ** The fragment *)


Lemma wfm_mkApps P k f args : wfm P k (mkApps f args) -> wfm P k f.
Proof.
  induction args in f |- *; cbn; auto.
  intros h. apply IHargs in h. cbn in h. now rtoProp.
Qed.

Lemma headok_mkApps g v γ f args : headok g v γ (mkApps f args) = headok g v γ f.
Proof. induction args in f |- *; cbn; [reflexivity|]. now rw IHargs. Qed.

Lemma interp_mkApps_cong g v γ f f' args :
  interp g v γ f ≡ interp g v γ f' -> interp g v γ (mkApps f args) ≡ interp g v γ (mkApps f' args).
Proof.
  induction args in f, f' |- *; cbn; [intros e; exact e|].
  intros e. apply IHargs. cbn. destruct Sort.is_propositional; [reflexivity|].
  exact (fequal (fun x => app x _) e).
Qed.

Lemma firstn_S_nth {A} (l : list A) m d : m < #|l| -> firstn (S m) l = firstn m l ++ [nth m l d].
Proof.
  induction l as [|a l IH] in m |- *; destruct m; cbn; intros h; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

(** The functions of a block of fixpoints, at the block's solution. *)
Lemma map_interp_fix_subst g v γ mfix l :
  uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)) l ->
  #|l| = #|mfix| ->
  map (interp g v γ) (fix_subst mfix) ≡ List.rev l.
Proof.
  intros hu hl. unfold fix_subst.
  assert (h : forall m, m <= #|mfix| ->
    map (interp g v γ) ((fix aux (n : nat) : list term :=
       match n with 0 => [] | S n => tFix mfix n :: aux n end) m) ≡ List.rev (firstn m l)).
  { induction m as [|m IH]; intros hm; [reflexivity|].
    cbn [map]. rw (firstn_S_nth l m ∅) ?List.rev_app_distr; [lia|]. cbn [List.rev app].
    have hm' : m < #|mfix| by lia.
    refine (fequal2 (fun x y => x :: y) _ (IH (Nat.lt_le_incl _ _ hm'))).
    rw interp_tFix. exact (fix_val_eq _ _ _ m _ hu hm'). }
  refine (trans (h #|mfix| (le_n _)) _). rw -hl firstn_all. reflexivity.
Qed.

(** The global names of an environment. *)
Definition declared_name (Σ : global_env) (c : kername) : bool :=
  existsb (fun d => eqb d.1 c) Σ.(declarations).

Lemma declared_name_In (Σ : global_env) c d :
  In (c, d) Σ.(declarations) -> declared_name Σ c.
Proof.
  intros h. unfold declared_name. apply existsb_exists. exists (c, d). split; [exact h|].
  cbn. apply eqb_refl.
Qed.

(** ** Soundness *)

Definition ind_informative (idecl : one_inductive_body) : Prop :=
  idecl.(ind_ctors) <> [] \/ idecl.(ind_kelim) <> None.

Lemma ind_informative_dec idecl : sumbool (ind_informative idecl) (~ ind_informative idecl).
Proof.
  unfold ind_informative.
  destruct (ind_ctors idecl) as [|c cs]; [|left; left; discriminate].
  destruct (ind_kelim idecl) as [k|]; [left; right; discriminate|].
  right. intros [h|h]; apply h; reflexivity.
Qed.

Lemma allowed_informative idecl s :
  is_allowed_ind_elimination idecl.(ind_kelim) s -> ind_informative idecl.
Proof. intros h. right. intros e. rw e in h. discriminate h. Qed.

Definition pars_fit (g : genv) (mdecl : mutual_inductive_body) (w : valuation)
    (args : list ZFSet) : SProp :=
  (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
  tsat g w (ptel mdecl) junk (firstn mdecl.(ind_npars) args).

Lemma pars_fit_intro g mdecl w pv iv :
  #|pv| = mdecl.(ind_npars) -> tsat g w (ptel mdecl) junk pv -> pars_fit g mdecl w (pv ++ iv).
Proof.
  intros hl hp. split.
  - destruct (Nat.leb_spec mdecl.(ind_npars) #|pv ++ iv|) as [|h]; [exact ttS|].
    rw length_app in h. lia.
  - now rw firstn_app_left.
Qed.

(** A value of a relevant record whose fields that are proofs hold the one
    proof. *)
Definition projs_ok (idecl : one_inductive_body) (x : ZFSet) : SProp :=
  if Sort.is_propositional idecl.(ind_sort) then TrueS
  else forall i pdecl, nth_error idecl.(ind_projs) i = Some pdecl ->
         Sort.is_propositional pdecl.(proj_sort) -> dnth i (psnd x) ≡ ∅.

Lemma proj_inv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ p u pars s c T :
  Σ ⨾ Γ ⊢ tProj p u pars s c : T ->
  ∑ mdecl idecl cdecl pdecl, declared_projection Σ p mdecl idecl cdecl pdecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s.
Proof.
  intros h. remember (tProj p u pars s c) as t eqn:e. induction h; try discriminate; try exact (IHh1 e).
  - injection e; intros; subst.
    exists mdecl, idecl, cdecl, pdecl. repeat first [assumption | split].
Qed.

(** ** Smashed telescopes

    [smash_context] substitutes away the [let]s of a context.  The smashed
    telescope admits the same values of the assumptions, with the same
    sorts. *)

Definition is_ass (d : context_decl) : bool :=
  match d.(decl_body) with None => true | Some _ => false end.

(** The sorts of the assumptions of a context, outermost first. *)
Definition asorts (Δ : context) : list sort := List.rev (map decl_sort (filter is_ass Δ)).

Lemma filter_subst_context_sorts s k Γ :
  map decl_sort (filter is_ass (subst_context s k Γ)) = map decl_sort (filter is_ass Γ).
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|].
  rw subst_context_snoc. destruct d as [na [b|] ty sd]; cbn; [exact IH|]. now rw IH.
Qed.

Lemma smash_sorts Δ : map decl_sort (smash_context [] Δ) = map decl_sort (filter is_ass Δ).
Proof.
  induction Δ using ctx_length_rev_ind; [reflexivity|].
  destruct d as [na [b|] ty sd].
  - rw smash_context_app_def filter_app. cbn. rw app_nil_r.
    rw (H (subst_context [b] 0 Γ) ltac:(now rw subst_context_length)).
    apply filter_subst_context_sorts.
  - rw smash_context_app_ass filter_app !map_app. cbn. now rw (H Γ (le_n _)).
Qed.

Lemma smash_assumptions Δ : Forall (fun d => d.(decl_body) = None) (smash_context [] Δ).
Proof.
  have h := assumption_context_smash_nil Δ. induction h; constructor; [reflexivity|exact IHh].
Qed.

Section SmashSem.
Context (g : genv) (v : valuation).

Lemma subst_env_single0 b E : forall n, subst_env g v [b] 0 E n ≡ scons (interp g v E b) E n.
Proof.
  intros n. refine (trans (subst_env_single g v b 0 E n) _). refine (trans (ins_0 _ _ n) _).
  apply scons_ext; [|intros; reflexivity]. apply interp_ext. intros m. reflexivity.
Qed.

Lemma smash_tsat Δ : Box (forall γ bs, tsat g v (List.rev (smash_context [] Δ)) γ bs ↔ tsat g v (List.rev Δ) γ bs).
Proof.
  induction Δ using ctx_length_rev_ind; constructor; [intros γ bs; split; intros h; exact h|].
  intros γ bs. destruct d as [na [b|] ty sd].
  - rw smash_context_app_def List.rev_app_distr. cbn.
    destruct (H (subst_context [b] 0 Γ) ltac:(now rw subst_context_length)) as [IH].
    refine (bi_trans (IH γ bs) _). refine (bi_trans (tsat_subst_context g v [b] 0 Γ γ bs) _).
    split; apply tsat_ext; intros n; [|apply sym]; apply subst_env_single0.
  - rw smash_context_app_ass !List.rev_app_distr. cbn.
    destruct (H Γ (le_n _)) as [IH].
    split; intros [h1 h2]; split; try exact h1; apply IH; exact h2.
Qed.

(** In a telescope of assumptions, each value is in the type of its
    declaration, read at the values before it. *)
Lemma tsat_ass_nth T γ bs :
  Forall (fun d => d.(decl_body) = None) T -> #|bs| = #|T| -> tsat g v T γ bs ->
  forall q d, nth_error T q = Some d ->
  nth q bs ∅ ∈ interp g v (fun i => if i <? q then nth (q - S i) bs ∅ else γ (i - q)) d.(decl_type).
Proof.
  induction 1 as [|d0 T hd0 _ IH] in γ, bs |- *; intros hl hs q d hq; [destruct q; discriminate|].
  destruct bs as [|b bs]; [discriminate|]. cbn in hl, hs. rw hd0 in hs. destruct hs as [h1 h2].
  destruct q as [|q]; cbn in hq.
  - injection hq as <-. cbn [nth]. refine (transpS (fun X => b ∈ X) _ h1).
    apply interp_ext. intros i. cbn. now rw Nat.sub_0_r.
  - have h := IH (scons b γ) bs ltac:(lia) h2 q d hq. cbn.
    refine (transpS (fun X => _ ∈ X) _ h). apply interp_ext. intros i.
    destruct (Nat.ltb_spec i q), (Nat.ltb_spec i (S q)); try lia.
    + replace (S q - S i) with (S (q - S i)) by lia. reflexivity.
    + replace i with q by lia. replace (S q - S q) with 0 by lia. rw Nat.sub_diag. reflexivity.
    + destruct (i - q) as [|j] eqn:e; [lia|]. replace (i - S q) with j by lia. reflexivity.
Qed.

End SmashSem.

(** ** Spines of quotient constants

    A function in the interpretation of an annotated, non-propositional
    product is a total graph on its domain: an abstraction in it has every
    element of that domain in its own domain. *)

Lemma pi_pair n A B F x : F ∈ setPi n A B -> x ∈ A -> exS ZFSet (fun y => ⟨ x ; y ⟩ ∈ F).
Proof.
  intros hF hx. apply ZFincomp in hF. destruct hF as [harr _].
  exact (exS_intro _ _ _ (setAppArr_inRel harr hx)).
Qed.

Lemma lam_dom_pi n A B D f x : lam D f ∈ setPi n A B -> x ∈ A -> x ∈ D.
Proof.
  intros hF hx. destruct (pi_pair _ _ _ _ _ hF hx) as [y hy].
  apply in_lam in hy. destruct hy as [x' [hx' e]].
  destruct (pair_inj _ _ _ _ e) as [e1 _]. exact (transpS (fun z => z ∈ D) (sym e1) hx').
Qed.

Lemma empty_not_pi n A B x : ∅ ∈ setPi n A B -> x ∈ A -> FalseS.
Proof. intros hF hx. destruct (pi_pair _ _ _ _ _ hF hx) as [y hy]. exact (ZFinempty _ hy). Qed.

(** Whether [t] is an application node with a propositional codomain. *)
Definition top_prop (t : term) : bool :=
  match t with tApp _ _ sB _ _ _ _ => Sort.is_propositional sB | _ => false end.

Lemma interp_node_prop g v γ t : top_prop t = true -> interp g v γ t ≡ ∅.
Proof. destruct t; try discriminate. cbn. intros ->. reflexivity. Qed.

Lemma interp_node g v γ na sA sB A B f u : Sort.is_propositional sB = false ->
  interp g v γ (tApp na sA sB A B f u) ≡ app (interp g v γ f) (interp g v γ u).
Proof. intros h. cbn. rw h. reflexivity. Qed.

Lemma dead_node g v γ na sA sB A B F x : F ≡ ∅ -> F ∈ interp g v γ (tProd na sA sB A B) ->
  x ∈ interp g v γ A -> Sort.is_propositional sB = true.
Proof.
  intros e hF hx. destruct (Sort.is_propositional sB) eqn:h; [reflexivity|].
  cbn in hF. rw h in hF. destruct (empty_not_pi _ _ _ _ (transpS (fun X => X ∈ _) e hF) hx).
Qed.

(** Whether the first [n] products of [T] have non-propositional codomains. *)
Fixpoint nonprop_lams (n : nat) (T : term) : bool :=
  match n, T with
  | 0, _ => true
  | S n, tProd _ _ s2 _ B => negb (Sort.is_propositional s2) && nonprop_lams n B
  | S _, _ => false
  end.

Definition nonprop_nodes (l : list app_annot) : bool :=
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) l.

Lemma lam_node_dom g v γ na sA sB A B D f x : Sort.is_propositional sB = false ->
  lam D f ∈ interp g v γ (tProd na sA sB A B) -> x ∈ interp g v γ A -> x ∈ D.
Proof. intros h hF hx. cbn in hF. rw h in hF. exact (lam_dom_pi _ _ _ _ _ _ hF hx). Qed.

(** ** The values of the quotient constants

    [n] abstractions over the first [n] products of [T], around the value
    [body] computes from the environment of the bound values.  A quotient
    constant denotes it, at the arity [quot_arity] of its kind,
    around [quot_sem]: [Quot α r] is the set of the classes of [α] for the
    equivalence [r] generates ([ModelSets.quotSet]), [Quot.mk α r a] the
    class of [a], [Quot.lift α r β f h q] the union of the image of [q]
    under [f], which is [f a] when [q] is the class of [a] and [f] respects
    [r], and [Quot.ind] a proof. *)
Fixpoint pi_lam_sem (g : genv) (v : valuation) (n : nat) (body : (nat -> ZFSet) -> ZFSet)
    (T : term) (γ : nat -> ZFSet) : ZFSet :=
  match n, T with
  | 0, _ => body γ
  | S n, tProd _ _ s2 A B =>
    if Sort.is_propositional s2 then ∅
    else lam (interp g v γ A) (fun a => pi_lam_sem g v n body B (scons a γ))
  | S _, _ => ∅
  end.

(** The number of binders the value of a quotient constant abstracts: the
    first binders of its schema ([quot_type]). *)
Definition quot_arity (k : quot_kind) : nat :=
  match k with QuotType => 2 | QuotMk => 3 | QuotLift => 6 | QuotInd => 5 end.

Definition quot_sem (k : quot_kind) (γ : nat -> ZFSet) : ZFSet :=
  match k with
  | QuotType => quotSet (γ 1) (γ 0)
  | QuotMk => qcls (γ 2) (γ 1) (γ 0)
  | QuotLift => ⋃ (repl (γ 0) (app (γ 2)))
  | QuotInd => ∅
  end.

Definition quot_val (g : genv) (v : valuation) (k : quot_kind) (T : term) : ZFSet :=
  pi_lam_sem g v (quot_arity k) (quot_sem k) T (fun _ => ∅).

(** [xs] are values of the first [#|xs|] domains of the telescope of
    products [T], from the environment [ρ]. *)
Fixpoint tele_in (g : genv) (v : valuation) (T : term) (ρ : nat -> ZFSet) (xs : list ZFSet) {struct xs} : SProp :=
  match xs, T with
  | [], _ => TrueS
  | x :: xs, tProd _ _ _ A B => x ∈ interp g v ρ A ∧ tele_in g v B (scons x ρ) xs
  | _ :: _, _ => FalseS
  end.

(** What the reduction of [Quot.lift] needs of the domains of its type: the
    quotient argument is a class of [α] and the function respects [r]. *)
Definition lift_ok (g : genv) (v : valuation) (T : term) : SProp :=
  forall α r β f h x, tele_in g v T (fun _ => ∅) [α; r; β; f; h; x] ->
    (∃ a ∈ α, x ≡ qcls α r a) ∧ (∀ a ∈ α, (∀ b ∈ α, qrel r a b -> app f a ≡ app f b)).

(** The values above depend only on the interpretation of the products of
    the type, so they transfer along any agreement of the interpretations
    on a class of terms closed under the components of products. *)
Section QuotExt.
  Context (g g' : genv) (v v' : valuation) (P : nat -> term -> bool)
    (hP : forall k t γ, P k t = true -> interp g v γ t ≡ interp g' v' γ t)
    (hprod : forall k na s1 s2 A B, P k (tProd na s1 s2 A B) = true -> P k A = true /\ P (S k) B = true).

  Lemma pi_lam_sem_ext n body : forall T k γ, P k T = true ->
    pi_lam_sem g v n body T γ ≡ pi_lam_sem g' v' n body T γ.
  Proof.
    induction n as [|n IH]; intros T k γ hT; [reflexivity|].
    destruct T; try reflexivity. cbn. destruct (hprod _ _ _ _ _ _ hT) as [hA hB].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (hP _ _ _ hA)|]. intros a _. exact (IH _ _ _ hB).
  Qed.

  Lemma quot_val_ext k T : P 0 T = true -> quot_val g v k T ≡ quot_val g' v' k T.
  Proof. exact (pi_lam_sem_ext _ _ T 0 _). Qed.

  Lemma tele_in_ext xs : forall T k ρ, P k T = true -> tele_in g v T ρ xs -> tele_in g' v' T ρ xs.
  Proof.
    induction xs as [|x xs IH]; intros T k ρ hT h; [exact ttS|].
    destruct T; try solve [destruct h]. destruct (hprod _ _ _ _ _ _ hT) as [hA hB].
    exact (mkAndS (transpS (fun X => x ∈ X) (hP _ _ _ hA) (fstS h)) (IH _ _ _ hB (sndS h))).
  Qed.
End QuotExt.

Lemma lift_ok_ext g g' v v' (P : nat -> term -> bool)
  (hP : forall k t γ, P k t = true -> interp g' v' γ t ≡ interp g v γ t)
  (hprod : forall k na s1 s2 A B, P k (tProd na s1 s2 A B) = true -> P k A = true /\ P (S k) B = true)
  T : P 0 T = true -> lift_ok g v T -> lift_ok g' v' T.
Proof.
  intros hT h α r β f hh x ht. exact (h α r β f hh x (tele_in_ext _ _ _ _ P hP hprod _ _ 0 _ hT ht)).
Qed.

(** ** Valuations that agree outside a set of irrelevant levels

    The valuations of two instances of a block that differ only at positions
    its variance declares [Irrelevant] (TO_REVIEW note 116).  A sort or an
    instance that passes [irr_free] has the same value at both. *)

Definition irr_agree (irr : nat -> bool) (w w' : valuation) : Prop :=
  (forall s, valuation_mono w s = valuation_mono w' s) /\
  (forall n, irr n = false -> valuation_poly w n = valuation_poly w' n).

Lemma irr_agree_refl irr w : irr_agree irr w w.
Proof. split; reflexivity. Qed.

Lemma irr_agree_sym irr w w' : irr_agree irr w w' -> irr_agree irr w' w.
Proof. intros [h1 h2]. split; [intros s; symmetry; apply h1|intros n hn; symmetry; now apply h2]. Qed.

Lemma irr_agree_trans irr w1 w2 w3 : irr_agree irr w1 w2 -> irr_agree irr w2 w3 -> irr_agree irr w1 w3.
Proof.
  intros [h1 h2] [h3 h4]. split; [intros s; exact (eq_trans (h1 s) (h3 s))|].
  intros n hn. exact (eq_trans (h2 n hn) (h4 n hn)).
Qed.

Lemma vagree_irr_agree irr w w' : vagree w w' -> irr_agree irr w w'.
Proof. intros [h1 h2]. split; [exact h1|intros n _; exact (h2 n)]. Qed.

Lemma val_irr_level irr w w' (l : Level.t) :
  irr_agree irr w w' -> irr_level irr l = false -> val w l = val w' l.
Proof.
  intros [h1 h2]. destruct l as [|s|n]; cbn; intros hl; [reflexivity|now rw h1|exact (h2 n hl)].
Qed.

Lemma val_irr_expr irr w w' (e : LevelExpr.t) :
  irr_agree irr w w' -> irr_level irr (LevelExpr.get_level e) = false -> val w e = val w' e.
Proof.
  intros h he. destruct e as [l n]. cbn in *. now rw (val_irr_level irr w w' l h he).
Qed.

Lemma irr_free_universe_In irr (u : Universe.t) e :
  irr_free_universe irr u -> LevelExprSet.In e u -> irr_level irr (LevelExpr.get_level e) = false.
Proof.
  intros h hin. unfold irr_free_universe in h.
  apply LevelExprSet.for_all_spec in h; [|now intros x y ->].
  apply negb_true_iff. exact (h e hin).
Qed.

Lemma val_irr_free irr w w' (u : Universe.t) :
  irr_agree irr w w' -> irr_free_universe irr u -> val w u = val w' u.
Proof.
  intros h hu.
  destruct (val_In_max u w) as [e [hin he]]. destruct (val_In_max u w') as [e' [hin' he']].
  pose proof (val_In_le u w' e hin) as h1. pose proof (val_In_le u w e' hin') as h2.
  pose proof (val_irr_expr irr w w' e h (irr_free_universe_In irr u e hu hin)) as e1.
  pose proof (val_irr_expr irr w w' e' h (irr_free_universe_In irr u e' hu hin')) as e2.
  assert (a : val w u <= val w' u).
  { refine (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ _) h1). exact (eq_trans (eq_sym he) e1). }
  assert (b : val w' u <= val w u).
  { refine (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ _) h2). exact (eq_trans (eq_sym he') (eq_sym e2)). }
  exact (Nat.le_antisymm _ _ a b).
Qed.

Lemma to_csort_irr_free irr w w' (s : sort) :
  irr_agree irr w w' -> irr_free_sort irr s -> Sort.to_csort w s = Sort.to_csort w' s.
Proof.
  intros h hs. destruct s as [| |u]; cbn; [reflexivity|reflexivity|].
  now rw (val_irr_free irr w w' u h hs).
Qed.

Lemma interp_sort_irr_free irr w w' (s : sort) :
  irr_agree irr w w' -> irr_free_sort irr s -> interp_sort w s = interp_sort w' s.
Proof. intros h hs. unfold interp_sort. now rw (to_csort_irr_free irr w w' s h hs). Qed.

Lemma inst_agree_irr_free irr w w' (u : Instance.t) :
  irr_agree irr w w' -> irr_free_instance irr u -> inst_agree u u w w'.
Proof.
  intros h hu. split; [exact (proj1 h)|]. intros i.
  destruct (Nat.ltb_spec i #|u|) as [hi|hi].
  - apply (val_irr_free irr _ _ _ h).
    exact (proj1 (forallb_forall _ _) hu _ (nth_In _ _ hi)).
  - now rw !nth_overflow.
Qed.

(** The valuations an instance free of the irrelevant levels makes of two
    such valuations agree everywhere. *)
Lemma vagree_irr_free_instance irr w w' (u : Instance.t) :
  irr_agree irr w w' -> irr_free_instance irr u ->
  vagree (subst_instance_valuation u w) (subst_instance_valuation u w').
Proof.
  intros h hu. split; [exact (proj1 h)|]. intros n. exact (proj2 (inst_agree_irr_free irr w w' u h hu) n).
Qed.

Lemma map_eqS_all {A} (f f' : A -> ZFSet) l : (forall a, f a ≡ f' a) -> map f l ≡ map f' l.
Proof.
  intros h. induction l as [|a l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (h a) IH).
Qed.

(** A typed term that passes the check denotes the same set at two
    valuations that agree outside the irrelevant levels, at an assignment
    that satisfies the context at both; and the same of the occurrences the
    check accepts as the block's own. *)
Definition par_stmt {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv)
    (irr : nat -> bool) (own : inductive -> Instance.t -> bool) : SProp :=
  forall Γ t T w w' γ, Σ ⨾ Γ ⊢ t : T -> irr_agree irr w w' ->
    satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
    irr_free irr own t -> sat_ctx g w γ Γ -> sat_ctx g w' γ Γ ->
    interp g w γ t ≡ interp g w' γ t.

Definition own_stmt {cf : checker_flags} (Σ : global_env_ext) (g : genv)
    (irr : nat -> bool) (own : inductive -> Instance.t -> bool) : SProp :=
  forall ind u mdecl idecl w w' a,
    own ind u = true -> declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    irr_agree irr w w' ->
    satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u w) a ->
    pars_fit g mdecl (subst_instance_valuation u w') a ->
    g.(g_ind) ind u w a ≡ g.(g_ind) ind u w' a.

Section Sound.
  Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).
  Context (hg : genv_ok g).

  Context (hconst : forall c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext Σ cb.(cst_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    g.(g_const) c u v ∈ interp g v γ (subst_instance u cb.(cst_type))).
  Context (hdelta : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    g.(g_const) c u v ≡ interp g v γ (subst_instance u b)).
  (** A quotient constant denotes its value [quot_val]. *)
  Context (hquot : forall c cb k u v,
    declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    g.(g_const) c u v ≡ quot_val g (subst_instance_valuation u v) k cb.(cst_type)).
  Context (hquot_ty : forall c cb k,
    declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    exists q m e, cb.(cst_type) = quot_type q m e k).
  Context (hquot_lift : forall c cb u v,
    declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    lift_ok g (subst_instance_valuation u v) cb.(cst_type)).

  (** A typed term is in the fragment, denotes an element of its type, and
      where it is a fixpoint applied to arguments, the block has a unique
      solution. *)
  Definition Pty (Γ : context) (t T : term) : Type :=
    wfm (declared_name Σ) #|Γ| t ×
    Box2 (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
            interp g v γ t ∈ interp g v γ T)
         (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ -> headok g v γ t).

  Lemma box2_of {P Q : SProp} : Box P -> Q -> Box2 P Q.
  Proof. intros [h] q. exact (box2 h q). Qed.

  Lemma box2_fst {P Q : SProp} : Box2 P Q -> Box P.
  Proof. intros [h _]. exact (box h). Qed.

  Definition Pcu (Γ : context)  (t u A : term) : Type :=
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ t ≡ interp g v γ u).

  Lemma lift_sort {Q : term -> term -> Type} {tm A s r} :
    lift_typing0 Q (Judge tm A (Some s) r) ->
    Q A (tSort s) × option_default (fun t => Q t A) tm unit.
  Proof.
    intros [h1 [s' [h2 [[e _]]]]]. cbn in e. subst s'. split; [exact h2|exact h1].
  Qed.

  (** ** The typed replacement property

      Stated here, so that the soundness induction proves it along with
      [Pty]; its lemmas follow the facts on matches and blocks of
      fixpoints they use. *)

  (** The hypotheses on a configuration of [abstract]: the base relation
      relates the variables kept, and a call denotes what it replaces, given
      that the arguments of its replacement are in their domains and denote
      what their preimages do. *)
  Definition AbsHyps v nloc nfix nih (call : nat -> nat -> list app_annot -> option term)
      (BaseRel : (nat -> ZFSet) -> (nat -> ZFSet) -> SProp) : SProp :=
    (forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
       BaseRel Bo Ba -> BaseRel Bo' Ba') ∧
    (forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i) ∧
    (forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + nih) ≡ Bo i) ∧
    (forall k k' stk r so Eo Ea, call k k' stk = Some r ->
       All2 (annot_abs nloc nfix nih call k) so stk -> AgreeE BaseRel k Eo Ea ->
       ArgsIn g v Ea (spine_annots r) ->
       All (fun a => Box (forall b, FixShape.abstract nloc nfix nih call k [] b = Some a.(aa_arg) ->
                            interp g v Ea a.(aa_arg) ≡ interp g v Eo b)) (spine_annots r) ->
       interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)).

  (** The replacement property of a term [t'] typed in [Γ']: for every
      configuration of [abstract] with these hypotheses, every preimage of
      [t'] denotes what [t'] denotes, at every assignment that satisfies
      [Γ']. *)
  Definition PabsT0 (Γ' : context) (t' : term) : Type :=
    Box (forall v, satisfies v (global_ext_constraints Σ) ->
      forall (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term)
        (BaseRel : (nat -> ZFSet) -> (nat -> ZFSet) -> SProp) (n1 : nat -> nat),
      AbsHyps v nloc nfix nih call BaseRel -> CallSyn nloc nfix nih call n1 ->
      forall k body Eo Ea, FixShape.abstract nloc nfix nih call k [] body = Some t' ->
        AgreeE BaseRel k Eo Ea -> sat_ctx g v Ea Γ' -> interp g v Ea t' ≡ interp g v Eo body).

  (** Values of the binders [Δ] of a prefix of abstractions under [Γ] that
      satisfy them as a telescope ([sat_ass]: the [let]s at their bodies)
      satisfy [Γ ,,, Δ]: the bodies of the [let]s are in their types. *)
  Definition CtxSat (Γ Δ : context) : SProp :=
    forall v E, satisfies v (global_ext_constraints Σ) ->
      sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ass g v E Δ -> sat_ctx g v E (Γ ,,, Δ).

  (** The property survives peeling a prefix of abstractions: obligations are
      typed as their closures [ob_lambda]. *)
  Definition PabsT (Γ : context) (t : term) : Type :=
    forall Δ T s t0, t = it_mkLambda_or_LetIn Δ T s t0 -> PabsT0 (Γ ,,, Δ) t0 × Box (CtxSat Γ Δ).

  (** Every argument of the application spine of [t] is typed at its
      annotated domain and has the property. *)
  Definition PArgs (Γ : context) (t : term) : Type :=
    All (fun a => Pty Γ a.(aa_arg) a.(aa_dom) × PabsT0 Γ a.(aa_arg)) (spine_annots t).

  (** Every node of the application spine of [t] has its function in the
      interpretation of the node's annotated product and its argument in the
      annotated domain; at the top node, the type is in the annotated
      codomain sort.  The reduction rules of quotients read the spines of
      constants through these annotations. *)
  Fixpoint spine_ok v γ (t : term) : SProp :=
    match t with
    | tApp na sA sB A B f u =>
      interp g v γ f ∈ interp g v γ (tProd na sA sB A B) ∧ interp g v γ u ∈ interp g v γ A ∧ spine_ok v γ f
    | _ => TrueS
    end.

  Definition top_ok v γ (t T : term) : SProp :=
    match t with
    | tApp _ _ sB _ _ _ _ => interp g v γ T ∈ interp_sort v sB
    | _ => TrueS
    end.

  Definition PHd (Γ : context) (t T : term) : Type :=
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           spine_ok v γ t ∧ top_ok v γ t T).

  Lemma spine_ok_head v γ H l : spine_ok v γ (mkApps H l) -> spine_ok v γ H.
  Proof.
    induction l as [|a l IH] in H |- *; cbn; [exact (fun h => h)|]. intros h.
    pose proof (IH _ h) as h'. cbn [spine_ok mkApp] in h'. exact (sndS (sndS h')).
  Qed.

  Lemma dead_spine v γ H l : top_prop H = true -> spine_ok v γ (mkApps H l) -> top_prop (mkApps H l) = true.
  Proof.
    induction l as [|a l IH] in H |- *; cbn; [easy|]. intros hH h. apply IH; [|exact h].
    pose proof (spine_ok_head _ _ _ _ h) as h'. cbn [spine_ok mkApp] in h'.
    exact (dead_node _ _ _ _ _ _ _ _ _ _ (interp_node_prop g v γ H hH) (fstS h') (fstS (sndS h'))).
  Qed.

  Lemma dead_spine_some v γ H l rest : nonprop_nodes l = false ->
    spine_ok v γ (mkApps (mkApps H l) rest) -> top_prop (mkApps (mkApps H l) rest) = true.
  Proof.
    induction l as [|a l IH] in H |- *; cbn; [discriminate|].
    destruct (Sort.is_propositional (aa_scod a)) eqn:ha; cbn.
    - intros _. rw -mkApps_app. intros h. exact (dead_spine v γ (mkApp a H) _ ha h).
    - exact (IH _).
  Qed.

  Lemma close_prop v γ t T u : top_prop t = true -> top_ok v γ t T ->
    interp g v γ t ∈ interp g v γ T -> interp g v γ u ∈ interp g v γ T -> interp g v γ t ≡ interp g v γ u.
  Proof.
    destruct t; try discriminate. cbn [top_prop top_ok]. intros hp hT ht hu.
    rw (interp_sort_prop v _ hp) in hT. apply ZFinpower in hT. exact (oneS_unique _ _ _ hT ht hu).
  Qed.

  (** The environment the arguments of a spine extend. *)
  Fixpoint args_env v γ (l : list app_annot) (ρ : nat -> ZFSet) : nat -> ZFSet :=
    match l with
    | [] => ρ
    | a :: l => args_env v γ l (scons (interp g v γ a.(aa_arg)) ρ)
    end.

  Lemma spine_pi_lam v γ w l : forall H T ρ body,
    nonprop_lams #|l| T = true -> nonprop_nodes l = true -> spine_ok v γ (mkApps H l) ->
    interp g v γ H ≡ pi_lam_sem g w #|l| body T ρ ->
    interp g v γ (mkApps H l) ≡ body (args_env v γ l ρ) ∧
    tele_in g w T ρ (map (fun a => interp g v γ a.(aa_arg)) l).
  Proof.
    induction l as [|a l IH]; intros H T ρ body; cbn; [intros _ _ _ e; exact (mkAndS e ttS)|].
    destruct T; try discriminate. cbn. intros hTT hll hsp e. apply andb_prop in hTT as [hs hT]. apply andb_prop in hll as [ha hl].
    apply negb_true_iff in hs, ha. rw hs in e.
    pose proof (spine_ok_head _ _ _ _ hsp) as h. cbn [spine_ok mkApp] in h.
    have hF := transpS (fun X => X ∈ _) e (fstS h).
    have hx := lam_node_dom _ _ _ _ _ _ _ _ _ _ _ ha hF (fstS (sndS h)).
    refine (let e2 := IH _ T2 _ body hT hl hsp _ in mkAndS (fstS e2) (mkAndS hx (sndS e2))).
    refine (trans (interp_node _ _ _ _ _ _ _ _ _ _ ha) _).
    refine (trans (fequal (fun X => app X _) e) _).
    exact (app_lam _ _ _ hx).
  Qed.

  Lemma phd_noapp Γ t T : isApp t = false -> PHd Γ t T.
  Proof. intros h. constructor. intros v γ _ _. destruct t; try discriminate h; split; exact ttS. Qed.

  Definition PtyX (Γ : context) (t T : term) : Type := Pty Γ t T × PabsT Γ t × (PArgs Γ t × PHd Γ t T).

  (** ** Typed telescopes of arguments *)

  Abbreviation TPΓ := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Pty Δ t T)%type).
  Abbreviation TPX := (fun Δ t T => ((Σ ;;; Δ |- t : T) × PtyX Δ t T)%type).

  Lemma ctx_inst_sem Γ args T :
    ctx_inst TPΓ Γ args T ->
    forallb (wfm (declared_name Σ) #|Γ|) args ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v T γ (map (interp g v γ) args)).
  Proof.
    intros h. split.
    - induction h as [|na s t i inst Δ [_ [hw _]] _ IH|na s b t inst Δ _ IH]; cbn;
        [reflexivity|now rw hw IH|exact IH].
    - constructor. intros v γ hv hγ.
      apply (ctx_inst_tsat g v (fun γ => sat_ctx g v γ Γ) Γ args T); [|exact hγ].
      eapply ctx_inst_impl; [exact h|]. intros t U [_ [_ [hs]]]. constructor.
      intros γ' hγ'. exact (hs v γ' hv hγ').
  Qed.

  Lemma context_assumptions_subst_telescope s k Δ :
    context_assumptions (subst_telescope s k Δ) = context_assumptions Δ.
  Proof.
    unfold subst_telescope, mapi. generalize 0 as n.
    induction Δ as [|[na [b|] ty sd] Δ IH]; intros n; cbn; [reflexivity|apply IH|].
    f_equal. apply IH.
  Qed.

  Lemma ctx_inst_length {P Γ args T} : ctx_inst P Γ args T -> #|args| = context_assumptions T.
  Proof.
    induction 1 as [|na s t i inst Δ _ _ IH|na s b t inst Δ _ IH]; cbn;
      try rw context_assumptions_subst_telescope in IH; lia.
  Qed.

  Lemma conv_ctx_inst_eq Γ args args' T :
    conv_ctx_inst (fun Δ t u A => (Σ ⨾ Δ ⊢ t ≡ u : A × Pcu Δ  t u A)%type)
      Γ args args' T ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           map (interp g v γ) args ≡ map (interp g v γ) args').
  Proof.
    induction 1 as [|na s t i i' inst inst' Δ [_ [hi]] _ [IH]|na s b t inst inst' Δ _ [IH]];
      constructor; intros v γ hv hγ; cbn.
    - reflexivity.
    - exact (fequal2 (fun x y => x :: y) (hi v γ hv hγ) (IH v γ hv hγ)).
    - exact (IH v γ hv hγ).
  Qed.

  (** ** Well-formed contexts *)

  Lemma All_local_env_cons_inv {Pj : context -> judgment -> Type} {d Γ} :
    All_local_env Pj (d :: Γ) ->
    All_local_env Pj Γ ×
    match d.(decl_body) with
    | None => Pj Γ (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort))
    | Some b => Pj Γ (Judge (Some b) d.(decl_type) (Some d.(decl_sort))
                       (Some d.(decl_name).(binder_relevance)))
    end.
  Proof. intros h. inversion h; subst; cbn; split; assumption. Qed.

  Lemma wfl_sat Γ Δ :
    All_local_env (lift_typing1 TPΓ) (Γ ,,, Δ) ->
    Box (forall v E, satisfies v (global_ext_constraints Σ) ->
           sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ass g v E Δ -> sat_ctx g v E (Δ ++ Γ)).
  Proof.
    induction Δ as [|d Δ IH]; intros h; constructor; intros v E hv hΓ hΔ.
    - exact hΓ.
    - destruct (All_local_env_cons_inv h) as [h' hd]. destruct (IH h') as [IH'].
      cbn in hΔ. destruct hΔ as [hΔ hd'].
      have hrest := IH' v (fun n => E (S n)) hv hΓ hΔ.
      cbn. split; [exact hrest|].
      destruct d as [na [b|] ty sd]; cbn in *.
      + destruct (lift_sort hd) as [_ [_ [_ [hb]]]].
        split; [|exact hd'].
        exact (transpS (fun x => x ∈ _) (sym hd') (hb v _ hv hrest)).
      + split; [exact hd'|exact ttS].
  Qed.

  Lemma sat_ass_same_shape v E Δ Δ' :
    All2 same_shape (List.rev Δ) (List.rev Δ') -> sat_ass g v E Δ -> sat_ass g v E Δ'.
  Proof.
    intros h. apply All2_rev in h. rw !List.rev_involutive in h.
    induction h as [|d d' Δ Δ' [hb ht] _ IH] in E |- *; cbn; [easy|].
    intros [h1 h2]. split; [exact (IH _ h1)|]. rw -hb -ht. exact h2.
  Qed.

  (** ** What the soundness of inductive types assumes of [g] *)

  (** The equation of an inductive type with constructors or an elimination
      is only asked at an instance and a valuation the typing provides,
      where its parameters fit; its inhabitants are always constructor
      values.  A type with neither constructors nor eliminations, such as
      the arities a block's constructors are checked against, only has to
      be in its sort. *)
  Context (hind : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args).
  Context (hind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) ->
    x ∈ g.(g_ind) ind u v args ->
    pars_fit g mdecl (subst_instance_valuation u v) args ∧ x ∈ ind_sem g mdecl idecl u v args ∧
    projs_ok idecl x).
  Context (hempty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl -> consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
  Context (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
  (** Branch equations are needed only for constructors present in the
      checked declaration; pending arities have none. *)
  Context (hbranch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).
  Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl).
  Context (hsmall : forall ind mdecl idecl k cdecl u v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    tsmall g (subst_instance_valuation u v) (lvl (subst_instance_valuation u v) idecl.(ind_sort))
      (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv)).

  Lemma interp_sort_relevant v (s : sort) :
    Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
  Proof. destruct s; easy. Qed.

  Lemma lvl_subst_instance v u (s : sort) :
    lvl v (subst_instance_sort u s) = lvl (subst_instance_valuation u v) s.
  Proof. unfold lvl. now rw subst_instance_sort_val'. Qed.

  Lemma ind_telescope_split v u mdecl idecl γ av :
    mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
    tsat g v (List.rev (ind_telescope mdecl idecl u)) γ av ->
    tsat g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ
      (firstn mdecl.(ind_npars) av) ∧
    tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
      (tenv g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ av)
      (skipn mdecl.(ind_npars) av).
  Proof.
    intros hn h. unfold ind_telescope in h.
    apply (fstS (tsat_subst_instance g v u _ γ av hg)) in h.
    rw /app_context List.rev_app_distr in h. apply tsat_app in h. destruct h as [h1 h2].
    rw context_assumptions_rev -hn in h2. split; [|exact h2].
    rw -(firstn_skipn mdecl.(ind_npars) av) in h1.
    destruct (Nat.leb_spec mdecl.(ind_npars) #|av|) as [hl|hl].
    - have hle : context_assumptions (List.rev (ind_params mdecl)) <= #|firstn (ind_npars mdecl) av|
        by (rw context_assumptions_rev length_firstn; lia).
      exact (tsat_args_app g _ _ γ _ (skipn (ind_npars mdecl) av) hle h1).
    - rw skipn_all2 in h1; [lia|]. rw app_nil_r in h1. exact h1.
  Qed.

  Lemma params_fit v mdecl γ av :
    tclosed (declared_name Σ) 0 (List.rev mdecl.(ind_params)) ->
    tsat g v (List.rev mdecl.(ind_params)) γ av ->
    tsat g v (ptel mdecl) junk av.
  Proof.
    intros hc h. exact (fstS (fstS (tclosed_sem g v _ 0 _ γ junk av hc
                                       (fun i hi => match Nat.nlt_0_r i hi with end))) h).
  Qed.

  Lemma ind_sem_sorted mdecl idecl ind u v pv iv :
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    ind_sem g mdecl idecl u v (pv ++ iv) ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort)).
  Proof.
    intros hd hu hv hpv hfit.
    have hcl := hclosed _ _ _ hd.
    have hn : #|pv| = mdecl.(ind_npars) by (rw (ic_npars _ _ _ hcl)).
    unfold ind_sem. rw !firstn_app_left // !skipn_all_app_eq //.
    destruct (Sort.is_propositional (ind_sort idecl)) eqn:hprop.
    - rw interp_sort_prop; [now rw is_propositional_subst_instance|].
      apply ZFinpower. intros x hx. apply ZFincomp in hx. destruct hx as [hx _].
      unfold ind_carrier in hx. now rw hprop in hx.
    - rw interp_sort_relevant; [now rw is_propositional_subst_instance|].
      rw lvl_subst_instance.
      set (n := lvl (subst_instance_valuation u v) (ind_sort idecl)).
      apply setComp_sorting. unfold ind_carrier. rw hprop.
      apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
      have hs := hsmall _ _ _ _ _ u v pv hd hk hu hv hprop ltac:(lia) hfit.
      have ht := tset_in_univ g _ n _ _ hs.
      apply repl_in_univ; [exact ht|].
      intros e he. apply setMkPair_sorting; [apply tag_in_univ|].
      exact (ZFuniv_trans _ _ _ he ht).
  Qed.

  Lemma ind_mem Γ ind u args mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    #|args| = context_assumptions (List.rev (ind_telescope mdecl idecl u)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      tsat g v (List.rev (ind_telescope mdecl idecl u)) γ (map (interp g v γ) args)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ (tInd ind u args) ∈ interp g v γ (tSort (subst_instance_sort u idecl.(ind_sort)))).
  Proof.
    intros hd hu hlen [hs]. have hcl := hclosed _ _ _ hd.
    constructor. intros v γ hv hγ. cbn.
    set (av := map (interp g v γ) args).
    destruct (ind_telescope_split v u mdecl idecl γ av (ic_npars _ _ _ hcl) (hs v γ hv hγ)) as [hp _].
    have hlen' : mdecl.(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen (ic_npars _ _ _ hcl).
      unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
      rw context_assumptions_app. lia. }
    have hpf := params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hp.
    assert (hpars : pars_fit g mdecl (subst_instance_valuation u v) av).
    { split; [|exact hpf]. destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia]. }
    destruct (ind_informative_dec idecl) as [hinf|hninf].
    2:{ exact (hempty _ _ _ u v _ hd hninf hu hv hpars). }
    refine (transpS (fun X => X ∈ _) (sym (hind _ _ _ u v _ hd hinf hu hv hpars)) _).
    rw -(firstn_skipn mdecl.(ind_npars) av).
    apply (ind_sem_sorted mdecl idecl ind); [exact hd|exact hu|exact hv| |exact hpf].
    rw length_firstn -(ic_npars _ _ _ hcl). lia.
  Qed.

  Lemma sound_tInd Γ ind u args mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst TPΓ Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    Pty Γ (tInd ind u args) (tSort (subst_instance_sort u idecl.(ind_sort))).
  Proof.
    intros hd hu hinst. destruct (ctx_inst_sem _ _ _ hinst) as [hw hs].
    split; [cbn; rw (declared_name_In _ _ _ (proj1 hd)) hw; reflexivity|].
    exact (box2_of (ind_mem Γ ind u args mdecl idecl hd hu (ctx_inst_length hinst) hs) (fun _ _ _ _ => ttS)).
  Qed.

  Lemma cstr_telescope_eq ind mdecl cdecl u :
    cstr_telescope ind mdecl cdecl u = (mdecl.(ind_params) ,,, cdecl.(cstr_args))@[u].
  Proof.
    unfold cstr_telescope, app_context.
    now rw /subst_instance /subst_instance_context /map_context_su map_app.
  Qed.

  (** The environment the constructor's arguments make, over the
      parameters' values, is the one the declaration's telescope gives. *)
  Lemma cstr_env_agree v u mdecl cdecl γ av :
    let v' := subst_instance_valuation u v in
    let n := mdecl.(ind_npars) in
    n = context_assumptions mdecl.(ind_params) -> n <= #|av| ->
    tclosed (declared_name Σ) 0 (List.rev mdecl.(ind_params)) ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) ->
    (forall i, i < #|cdecl.(cstr_args)| + #|mdecl.(ind_params)| ->
       tenv g v' (List.rev cdecl.(cstr_args)) (tenv g v' (List.rev mdecl.(ind_params)) γ av)
         (skipn n av) i ≡
       tenv g v' (ctel cdecl) (penv g v' mdecl (firstn n av)) (skipn n av) i) ∧
    (tsat g v' (List.rev cdecl.(cstr_args)) (tenv g v' (List.rev mdecl.(ind_params)) γ av) (skipn n av) ↔
     tsat g v' (ctel cdecl) (penv g v' mdecl (firstn n av)) (skipn n av)).
  Proof.
    intros v' n hn hav hcp hca.
    assert (hbase : forall i, i < #|mdecl.(ind_params)| ->
              tenv g v' (List.rev mdecl.(ind_params)) γ av i ≡ penv g v' mdecl (firstn n av) i).
    { intros i hi. rw -{1}(firstn_skipn n av).
      have hle : context_assumptions (List.rev mdecl.(ind_params)) <= #|firstn n av|
        by (rw context_assumptions_rev length_firstn; lia).
      refine (trans (tenv_args_app g v' _ γ _ (skipn n av) hle i) _).
      apply (sndS (tclosed_sem g v' _ 0 _ γ junk _ hcp (fun i hi => match Nat.nlt_0_r i hi with end))).
      rw List.length_rev. lia. }
    destruct (tclosed_sem g v' _ _ _ _ _ (skipn n av) hca hbase) as [h1 h2].
    split; [|exact h1]. intros i hi. apply h2. rw List.length_rev. exact hi.
  Qed.

  Lemma tele_split v u mdecl Δ γ av :
    mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
    tsat g v (List.rev (mdecl.(ind_params) ,,, Δ)@[u]) γ av ->
    tsat g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ
      (firstn mdecl.(ind_npars) av) ∧
    tsat g (subst_instance_valuation u v) (List.rev Δ)
      (tenv g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ av)
      (skipn mdecl.(ind_npars) av).
  Proof.
    intros hn h.
    apply (fstS (tsat_subst_instance g v u _ γ av hg)) in h.
    rw /app_context List.rev_app_distr in h. apply tsat_app in h. destruct h as [h1 h2].
    rw context_assumptions_rev -hn in h2. split; [|exact h2].
    rw -(firstn_skipn mdecl.(ind_npars) av) in h1.
    destruct (Nat.leb_spec mdecl.(ind_npars) #|av|) as [hl|hl].
    - have hle : context_assumptions (List.rev (ind_params mdecl)) <= #|firstn (ind_npars mdecl) av|
        by (rw context_assumptions_rev length_firstn; lia).
      exact (tsat_args_app g _ _ γ _ (skipn (ind_npars mdecl) av) hle h1).
    - rw skipn_all2 in h1; [lia|]. rw app_nil_r in h1. exact h1.
  Qed.

  Lemma node_index_sem v u γ ind mdecl cdecl args s t :
    context_subst (cstr_telescope ind mdecl cdecl u) args s ->
    #|args| = context_assumptions (List.rev (cstr_telescope ind mdecl cdecl u)) ->
    mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
    tclosed (declared_name Σ) 0 (List.rev mdecl.(ind_params)) ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) ->
    wfm (declared_name Σ) (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|) t ->
    let v' := subst_instance_valuation u v in
    let av := map (interp g v γ) args in
    interp g v γ (subst0 (List.rev args) (expand_lets (cstr_telescope ind mdecl cdecl u) t@[u])) ≡
    interp g v' (tenv g v' (ctel cdecl) (penv g v' mdecl (firstn mdecl.(ind_npars) av))
                    (skipn mdecl.(ind_npars) av)) t.
  Proof.
    intros hcs hlen hn hcp hca ht v' av.
    rw -(context_subst_subst_expand_lets _ _ _ _ 0 hcs).
    refine (trans (interp_subst_list g v _ _ γ) _).
    refine (trans (interp_ext _ _ _ _ _ (context_subst_env g v _ _ _ hcs γ)) _).
    refine (trans (interp_subst_instance _ _ _ _ _ hg) _).
    rw cstr_telescope_eq.
    refine (trans (interp_ext _ _ _ _ _ (sndS (tsat_subst_instance g v u _ γ av hg))) _).
    rw /app_context List.rev_app_distr.
    refine (trans (interp_ext _ _ _ _ _ (tenv_app _ _ _ _ _ _)) _).
    rw context_assumptions_rev -hn.
    have hav : mdecl.(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen cstr_telescope_eq context_assumptions_rev
        context_assumptions_subst_instance /app_context context_assumptions_app. lia. }
    destruct (cstr_env_agree v u mdecl cdecl γ av hn hav hcp hca) as [hag _].
    apply (interp_closed g v' _ t _ _ (declared_name Σ) ht). exact hag.
  Qed.

  Lemma eqS_of_eq {A : Set} (x y : A) : x = y -> x ≡ y.
  Proof. intros ->. reflexivity. Qed.

  Lemma ctor_closed {mdecl idecl k cdecl} :
    ind_closed (declared_name Σ) mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) /\
    forallb (wfm (declared_name Σ) (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|)) cdecl.(cstr_indices) /\
    #|cdecl.(cstr_indices)| = context_assumptions idecl.(ind_indices).
  Proof.
    intros hcl hk. have h := ic_ctors _ _ _ hcl. rw Forall_forall in h.
    apply h. now apply nth_error_In in hk.
  Qed.

  Lemma ctor_mem Γ ind i u args mdecl idecl cdecl :
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    #|args| = context_assumptions (List.rev (cstr_telescope ind mdecl cdecl u)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      tsat g v (List.rev (cstr_telescope ind mdecl cdecl u)) γ (map (interp g v γ) args)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ (tConstruct ind i u args) ∈ interp g v γ (cstr_node_type ind mdecl cdecl u args)).
  Proof.
    intros [hd hk] hu hlen [hs].
    have hcs := @mk_ctx_subst_spec (cstr_telescope ind mdecl cdecl u) args
                  ltac:(rw hlen context_assumptions_rev; reflexivity).
    set (s := mk_ctx_subst _ args) in hcs.
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctor_closed hcl hk) as [hca [hidx _]].
    constructor. intros v γ hv hγ.
    set (v' := subst_instance_valuation u v).
    set (av := map (interp g v γ) args).
    set (n := mdecl.(ind_npars)).
    have hav : n <= #|av|.
    { unfold av, n. rw length_map hlen cstr_telescope_eq context_assumptions_rev
        context_assumptions_subst_instance /app_context context_assumptions_app. lia. }
    pose proof (hs v γ hv hγ) as hsat0. rw cstr_telescope_eq in hsat0.
    destruct (tele_split v u mdecl _ γ av hn hsat0) as [hpars0 _].
    have hpf := params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hpars0.
    have hinf : ind_informative idecl.
    { left. intros e. rw e in hk. destruct i; discriminate. }
    have hfl : #|firstn n av| = mdecl.(ind_npars) by (rw length_firstn; lia).
    cbn [interp]. unfold cstr_node_type. cbn [interp].
    rw map_app -hn -firstn_map. fold av.
    refine (transp2S (fun x X => x ∈ X) (sym (hctor _ i _ _ u v _ hd))
              (sym (hind _ _ _ u v _ hd hinf hu hv
                      (pars_fit_intro _ _ _ _ _ hfl hpf))) _).
    have e : ctor_sem mdecl idecl i u v av = ctor_sem mdecl idecl i u v (firstn n av ++ skipn n av)
      by now rw firstn_skipn.
    rw e. apply ind_sem_intro; [rw length_firstn; lia|].
    unfold ctor_fits. rw hk.
    pose proof (hs v γ hv hγ) as hsat. rw cstr_telescope_eq in hsat.
    destruct (tele_split v u mdecl _ γ av hn hsat) as [_ hargs].
    destruct (cstr_env_agree v u mdecl cdecl γ av hn hav (ic_params _ _ _ hcl) hca) as [_ hiff].
    split; [|split].
    - apply eqS_of_eq. rw length_skipn. unfold av. rw length_map hlen cstr_telescope_eq
        context_assumptions_rev context_assumptions_subst_instance /app_context
        context_assumptions_app. lia.
    - exact (fstS hiff hargs).
    - unfold cindices, cstr_node_indices. rw !map_map.
      apply sym, map_eqS. eapply All_impl; [exact (forallb_All _ _ hidx)|].
      intros t ht. constructor.
      exact (node_index_sem v u γ ind mdecl cdecl args s t hcs hlen hn (ic_params _ _ _ hcl) hca ht).
  Qed.

  Lemma sound_tConstruct Γ ind i u args mdecl idecl cdecl :
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst TPΓ Γ args (List.rev (cstr_telescope ind mdecl cdecl u)) ->
    Pty Γ (tConstruct ind i u args) (cstr_node_type ind mdecl cdecl u args).
  Proof.
    intros hdc hu hinst. destruct (ctx_inst_sem _ _ _ hinst) as [hw hs].
    split; [cbn; rw (declared_name_In _ _ _ (proj1 (proj1 hdc))) hw; reflexivity|].
    exact (box2_of (ctor_mem Γ ind i u args mdecl idecl cdecl hdc hu (ctx_inst_length hinst) hs) (fun _ _ _ _ => ttS)).
  Qed.

  Lemma literal_self_interp key A (view : literal_self_view key A) v γ :
    interp g v γ A ≡ interp g v γ (literal_nat_type key).
  Proof. induction view; cbn [interp literal_nat_type]; [reflexivity|exact IHview]. Qed.

  Lemma literal_expansion_interp key n v γ :
    interp g v γ (literal_nat_expansion key n) =
    Nat.iter n (fun x => g.(g_ctor) (mkInd key 0) 1 [] v [x])
               (g.(g_ctor) (mkInd key 0) 0 [] v []).
  Proof.
    induction n; [reflexivity|].
    change (g.(g_ctor) (mkInd key 0) 1 [] v [interp g v γ (literal_nat_expansion key n)] =
      g.(g_ctor) (mkInd key 0) 1 [] v [Nat.iter n
        (fun x => g.(g_ctor) (mkInd key 0) 1 [] v [x]) (g.(g_ctor) (mkInd key 0) 0 [] v [])]).
    now rw IHn.
  Qed.

  Lemma literal_constructor_result key md cd args :
    md.(ind_params) = [] -> cd.(cstr_indices) = [] ->
    cstr_node_type (mkInd key 0) md cd [] args = literal_nat_type key.
  Proof.
    intros params indices. unfold cstr_node_type,cstr_node_indices.
    rw params indices. reflexivity.
  Qed.

  Lemma literal_expansion_mem Γ key md (view : literal_nat_rule_view key md) :
    lookup_env Σ.1 key = Some (InductiveDecl md) -> forall n,
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ (literal_nat_expansion key n) ∈ interp g v γ (literal_nat_type key)).
  Proof.
    intros found.
    destruct view.(literal_rule_header) as [finite [npars [params [free rest]]]].
    destruct view.(literal_rule_zero_empty) as [zargs zindices].
    have zero_decl := literal_rule_declared_zero _ _ view found.
    have next_decl := literal_rule_declared_next _ _ view found.
    have instance := literal_empty_instance (cf := cf) (Σ := Σ) _ free.
    have ztele : cstr_telescope (mkInd key 0) md view.(literal_rule_zero) [] = [].
    { unfold cstr_telescope. rw params zargs. reflexivity. }
    have ztype := literal_constructor_result key md view.(literal_rule_zero) [] params zindices.
    destruct view.(literal_rule_next_view) as [d sargs sbody sindices self].
    destruct d as [na [b|] A sd]; cbn in sbody; [discriminate|].
    cbn in sargs,self.
    have stele : cstr_telescope (mkInd key 0) md view.(literal_rule_next) [] =
      [vass na sd@[[]] A@[[]]].
    { unfold cstr_telescope. rw params sargs. reflexivity. }
    induction n as [|n [previous]].
    - have hlen : #|([] : list term)| = context_assumptions (List.rev
        (cstr_telescope (mkInd key 0) md view.(literal_rule_zero) [])).
      { rw ztele. reflexivity. }
      have hsat : Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
        tsat g v (List.rev (cstr_telescope (mkInd key 0) md view.(literal_rule_zero) [])) γ []).
      { constructor. intros; rw ztele; exact ttS. }
      have result := ctor_mem Γ (mkInd key 0) 0 [] [] md view.(literal_rule_body)
        view.(literal_rule_zero) zero_decl instance hlen hsat.
      rw ztype in result. exact result.
    - have hlen : #|[literal_nat_expansion key n]| = context_assumptions (List.rev
        (cstr_telescope (mkInd key 0) md view.(literal_rule_next) [])).
      { rw stele. reflexivity. }
      have hsat : Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
        tsat g v (List.rev (cstr_telescope (mkInd key 0) md view.(literal_rule_next) [])) γ
          [interp g v γ (literal_nat_expansion key n)]).
      { constructor. intros v γ hv hγ. rw stele. cbn [List.rev tsat]. split; [|exact ttS].
        exact (transpS (fun X => interp g v γ (literal_nat_expansion key n) ∈ X)
          (sym (literal_self_interp key _ (literal_self_instance _ _ self []) v γ))
          (previous v γ hv hγ)). }
      have result := ctor_mem Γ (mkInd key 0) 1 [] [literal_nat_expansion key n] md
        view.(literal_rule_body) view.(literal_rule_next) next_decl instance hlen hsat.
      rw (literal_constructor_result key md view.(literal_rule_next) _ params sindices) in result.
      exact result.
  Qed.

  Lemma sound_native Γ key value md (view : literal_nat_rule_view key md) :
    lookup_env Σ.1 key = Some (InductiveDecl md) ->
    Pty Γ (tNat (mkInd key 0) value) (literal_nat_type key).
  Proof.
    intros found. have declared := literal_rule_declared_zero _ _ view found.
    split; [cbn; exact (declared_name_In _ _ _ (proj1 (proj1 declared)))|].
    destruct (literal_expansion_mem Γ key md view found (N.to_nat (NatLit.to_N value))) as [semantics].
    refine (box2 _ (fun _ _ _ _ => ttS)). intros v γ hv hγ.
    have member := semantics v γ hv hγ. rw literal_expansion_interp in member.
    exact member.
  Qed.

  (** ** Matches *)

  Context (hsingle_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0).
  Context (hsingle_args : forall ind mdecl idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    all_in (fun x => x ≡ ∅) bs).

  Lemma all_empty_repeat bs m : #|bs| = m -> all_in (fun x => x ≡ ∅) bs -> repeat ∅ m ≡ bs.
  Proof.
    intros <-. induction bs as [|b bs IH]; cbn; intros h; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (sym (fstS h)) (IH (sndS h))).
  Qed.

  Lemma ind_inst_params_subst Γ mdecl idecl pu pp idx :
    #|pp| = context_assumptions mdecl.(ind_params) ->
    ctx_inst (typing Σ) Γ (pp ++ idx) (List.rev (ind_telescope mdecl idecl pu)) ->
    ∑ s, context_subst mdecl.(ind_params)@[pu] pp s.
  Proof.
    intros hl h. unfold ind_telescope, app_context in h.
    rw /subst_instance /subst_instance_context /map_context_su map_app List.rev_app_distr in h.
    have ha : context_assumptions (List.rev (map (map_decl_su (subst_instance pu) (subst_instance pu)) (ind_params mdecl))) = #|pp|.
    { rw context_assumptions_rev hl. apply context_assumptions_map_su. }
    destruct (ctx_inst_app_split ha h) as [s [hs _]].
    exists s. apply make_context_subst_spec in hs. now rw List.rev_involutive in hs.
  Qed.

  Lemma map_lift0_interp v E n l :
    (forall i, E (n + i) ≡ E (n + i)) ->
    map (interp g v E) (map (lift0 n) l) ≡ map (interp g v (fun i => E (n + i))) l.
  Proof.
    intros _. rw map_map. apply map_eqS. apply All_refl. intros t. constructor.
    apply interp_lift0.
  Qed.

  Lemma nth_map_seq {A} (f : nat -> A) n i (d : A) : i < n -> nth i (map f (seq 0 n)) d = f i.
  Proof.
    intros h. rw (nth_indep _ _ (f 0)); [rw length_map length_seq; lia|]. rw map_nth seq_nth; [lia|]. reflexivity.
  Qed.

  (** The environment of a branch, from the values of its constructor's
      arguments. *)
  Definition branch_env v (mdecl : mutual_inductive_body) cdecl pu pv bs γ : nat -> ZFSet :=
    let v' := subst_instance_valuation pu v in
    ctx_env #|cdecl.(cstr_args)|
      (map (tenv g v' (ctel cdecl) (penv g v' mdecl pv) bs) (seq 0 #|cdecl.(cstr_args)|)) γ.

  Lemma branch_env_arg v mdecl cdecl pu pv bs γ i :
    i < #|cdecl.(cstr_args)| ->
    branch_env v mdecl cdecl pu pv bs γ i ≡
    tenv g (subst_instance_valuation pu v) (ctel cdecl) (penv g (subst_instance_valuation pu v) mdecl pv) bs i.
  Proof.
    intros h. unfold branch_env, ctx_env. rw (proj2 (Nat.ltb_lt _ _) h) nth_map_seq //.
  Qed.

  Lemma branch_env_shift v mdecl cdecl pu pv bs γ i :
    branch_env v mdecl cdecl pu pv bs γ (#|cdecl.(cstr_args)| + i) ≡ γ i.
  Proof.
    unfold branch_env, ctx_env. destruct (Nat.ltb_spec (#|cstr_args cdecl| + i) #|cstr_args cdecl|); [lia|].
    now replace (#|cstr_args cdecl| + i - #|cstr_args cdecl|) with i by lia.
  Qed.

  Lemma context_assumptions_map2_set_binder_name (nas : list aname) Δ :
    #|nas| = #|Δ| -> context_assumptions (map2 set_binder_name nas Δ) = context_assumptions Δ.
  Proof.
    induction nas as [|na nas IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; intros h; try lia.
    destruct (decl_body d); cbn; rw IH; lia.
  Qed.

  Lemma case_predicate_context_assumptions ci mdecl idecl p :
    #|p.(pcontext)| = S #|idecl.(ind_indices)| ->
    context_assumptions (case_predicate_context ci mdecl idecl p) =
    S (context_assumptions idecl.(ind_indices)).
  Proof.
    intros h. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    rw context_assumptions_map2_set_binder_name.
    { unfold forget_types. rw length_map inst_case_context_length ind_predicate_context_length. exact h. }
    rw inst_case_context_assumptions. unfold ind_predicate_context. cbn.
    now rw context_assumptions_expand_lets_ctx.
  Qed.

  Lemma branch_type_eq v γ ci mdecl idecl p br k cdecl s bs indices c :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    let pv := map (interp g v γ) p.(pparams) in
    let v' := subst_instance_valuation p.(puinst) v in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    context_subst mdecl.(ind_params)@[p.(puinst)] p.(pparams) s ->
    #|p.(pparams)| = mdecl.(ind_npars) ->
    #|p.(pcontext)| = S #|idecl.(ind_indices)| ->
    #|indices| = context_assumptions idecl.(ind_indices) ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    cindices g v' mdecl cdecl pv bs ≡ map (interp g v γ) indices ->
    interp g v γ c ≡ ctor_val idecl k bs ->
    interp g v (branch_env v mdecl cdecl p.(puinst) pv bs γ)
      (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).2 ≡
    interp g v γ (case_type predctx p indices c).
  Proof.
    intros predctx ptm pv v' hd hk hcs hpp hpc hidx hbl hci hcv.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed hcl hk) as [hca [hwi hli]].
    set (E := branch_env v mdecl cdecl p.(puinst) pv bs γ).
    have hsup : Sort.is_propositional (Sort.super (psort p)) = false by (now destruct (psort p)).
    have hpa := case_predicate_context_assumptions ci.(ci_ind) mdecl idecl p hpc.
    unfold case_branch_type, case_branch_type_gen, case_type. cbn [snd]. unfold app_spine.
    refine (trans (interp_mkApps_spine g v _ _ _ _ _ _ E hsup _) _).
    { rw length_app !length_map context_assumptions_rev context_assumptions_lift_context.
      change (case_predicate_context_gen _ _ _ _ _ _) with predctx. rw hpa. cbn. lia. }
    refine (trans _ (sym (interp_mkApps_spine g v _ _ _ _ _ _ γ hsup _))).
    2:{ rw length_app context_assumptions_rev hpa. cbn. lia. }
    apply fequal2.
    - refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intros i.
      apply branch_env_shift.
    - rw !map_app. apply fequal2.
      + rw !map_map. refine (trans _ hci). unfold cindices.
        apply map_eqS. eapply All_impl; [exact (forallb_All _ _ hwi)|]. intros t ht.
        constructor.
        apply (branch_index_sem g hg (declared_name Σ) v mdecl cdecl (pparams p) (puinst p) s γ
                 _ bs t hcs (ic_params _ _ _ hcl) ht).
        intros i hi. rw nth_map_seq //.
      + cbn [map]. apply (fequal (fun x => [x])).
        cbn [interp]. refine (trans (hctor _ k _ _ _ v _ hd) _).
        unfold ctor_sem. rw map_app skipn_all_app_eq; [len; lia|].
        refine (trans _ (sym hcv)). apply fequal.
        apply (to_extended_list_sem g v v' _ (penv g v' mdecl pv)); [exact hbl|].
        intros i hi. apply branch_env_arg. exact hi.
  Qed.

  Lemma sat_ctx_ext v Γ E E' :
    (forall i, E i ≡ E' i) -> sat_ctx g v E Γ -> sat_ctx g v E' Γ.
  Proof.
    induction Γ as [|d Γ IH] in E, E' |- *; intros e; cbn; [easy|].
    intros [h1 [h2 h3]].
    assert (e' : forall i, E (S i) ≡ E' (S i)) by (intros i; apply e).
    split; [exact (IH _ _ e' h1)|]. split.
    - refine (transp2S (fun x X => x ∈ X) (e 0) _ h2). now apply interp_ext.
    - destruct decl_body; [|exact ttS].
      refine (trans (sym (e 0)) (trans h3 _)). now apply interp_ext.
  Qed.

  Lemma branch_env_sat v γ Γ ci mdecl idecl p br k cdecl s bs :
    let ptm := case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p in
    let brctx := (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).1 in
    let pv := map (interp g v γ) p.(pparams) in
    let v' := subst_instance_valuation p.(puinst) v in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    context_subst mdecl.(ind_params)@[p.(puinst)] p.(pparams) s ->
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
    All_local_env (lift_typing1 TPΓ) (Γ ,,, brctx) ->
    satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    tsat g v' (ctel cdecl) (penv g v' mdecl pv) bs ->
    sat_ctx g v (branch_env v mdecl cdecl p.(puinst) pv bs γ) (brctx ++ Γ).
  Proof.
    intros ptm brctx pv v' hd hk hcs heq hwfl hv hγ hbs.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed hcl hk) as [hca _].
    have hbl : #|forget_types br.(bcontext)| = #|cdecl.(cstr_args)|.
    { unfold forget_types. rw length_map (All2_length heq). apply cstr_branch_context_length. }
    have hbr : #|brctx| = #|cdecl.(cstr_args)|.
    { unfold brctx. rw case_branch_type_fst. unfold case_branch_context, case_branch_context_gen.
      rw MRList.map2_length. unfold pre_case_branch_context_gen.
      rw inst_case_context_length cstr_branch_context_length. lia. }
    set (E := branch_env v mdecl cdecl p.(puinst) pv bs γ).
    destruct (branch_ctx_sem g hg (declared_name Σ) v ci.(ci_ind) mdecl cdecl p
                (forget_types br.(bcontext)) s γ bs hbl hcs (ic_params _ _ _ hcl) hca) as [hiff htenv].
    destruct (wfl_sat Γ brctx hwfl) as [h]. apply h; [exact hv| |].
    - apply (sat_ctx_ext _ _ γ); [|exact hγ]. intros i. rw hbr. exact (sym (branch_env_shift _ _ _ _ _ _ _ i)).
    - have hsa := tsat_sat_ass g v brctx γ bs (sndS hiff hbs).
      apply (sat_ass_ext g v brctx (tenv g v (List.rev brctx) γ bs) E); [|exact hsa]. intros i.
      destruct (Nat.ltb_spec i #|cdecl.(cstr_args)|) as [hi|hi].
      + refine (trans (htenv i hi) _). exact (sym (branch_env_arg _ _ _ _ _ _ _ i hi)).
      + replace i with (#|cdecl.(cstr_args)| + (i - #|cdecl.(cstr_args)|)) by lia.
        refine (trans _ (sym (branch_env_shift _ _ _ _ _ _ _ _))).
        have e := tenv_shift g v (List.rev brctx) γ bs (i - #|cdecl.(cstr_args)|).
        rw List.length_rev hbr in e. exact e.
  Qed.

  Lemma nth_mapi {A B} (f : nat -> A -> B) l k a (d : B) :
    nth_error l k = Some a -> nth k (mapi f l) d = f k a.
  Proof.
    intros h. unfold mapi.
    rw (nth_mapi_rec_lt f l 0 k d a); [now apply nth_error_Some_length in h|].
    now rw (nth_error_nth _ _ _ h).
  Qed.

  Lemma All2i_forallb {A B} (P : nat -> A -> B -> Type) (q : B -> bool) n l l' :
    All2i P n l l' -> (forall k a b, P k a b -> q b) -> forallb q l'.
  Proof.
    induction 1 as [|k a b l l' h _ IH]; intros hq; cbn; [reflexivity|].
    rw (hq _ _ _ h). now apply IH.
  Qed.

  Lemma case_branches_wfm Γ ci mdecl idecl p ps brs :
    let ptm := case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p in
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    forallb (fun br => wfm (declared_name Σ) (#|br.(bcontext)| + #|Γ|) br.(bbody)) brs.
  Proof.
    intros ptm [_ hbt]. apply (All2i_forallb _ _ _ _ _ hbt).
    intros k cdecl br [heq [_ [[_ [hw _]] _]]].
    len in hw.
    rw case_branch_type_fst in hw. unfold case_branch_context, case_branch_context_gen in hw.
    rw MRList.map2_length in hw. unfold pre_case_branch_context_gen in hw.
    rw inst_case_context_length cstr_branch_context_length in hw.
    have hl : #|bcontext br| = #|cstr_args cdecl|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    unfold forget_types in hw. rw length_map hl Nat.min_id in hw. now rw hl.
  Qed.

  Lemma eqS_nat_elim (n m : nat) (Q : SProp) : n ≡ m -> (n = m -> Q) -> Q.
  Proof.
    intros e h. destruct (Nat.eq_dec n m) as [e'|ne]; [exact (h e')|].
    have hb := transpS (fun x => if Nat.eqb n x then TrueS else FalseS) e
                 ltac:(cbn; rw Nat.eqb_refl; exact ttS).
    cbn in hb. rw (proj2 (Nat.eqb_neq n m) ne) in hb. destruct hb.
  Qed.

  Lemma branch_val_eq v γ ci (p : predicate term) mdecl idecl k cdecl br bs pv cv :
    declared_inductive Σ ci mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv ≡ bs ->
    interp g v (ctx_env #|br.(bcontext)| (g.(g_branch) ci k p.(puinst) v pv cv) γ) br.(bbody) ≡
    interp g v (branch_env v mdecl cdecl p.(puinst) pv bs γ) br.(bbody).
  Proof.
    intros hd hk hl hbs. apply interp_ext. intros i.
    unfold branch_env, ctx_env. rw hl. destruct (i <? #|cstr_args cdecl|); [|reflexivity].
    apply (fequal (fun l => nth i l ∅)). refine (trans (hbranch _ _ _ _ _ _ _ _ hd cdecl hk) _).
    unfold branch_sem. rw hk. exact (fequal (fun X => map (tenv g _ _ _ X) _) hbs).
  Qed.

  Lemma case_params_fit Γ ind mdecl idecl (p : predicate term) indices v γ :
    declared_inductive Σ ind mdecl idecl ->
    ctx_inst TPΓ Γ (p.(pparams) ++ indices) (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
    #|p.(pparams)| = mdecl.(ind_npars) ->
    satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    tsat g (subst_instance_valuation p.(puinst) v) (ptel mdecl) junk (map (interp g v γ) p.(pparams)).
  Proof.
    intros hd hinst hpp hv hγ.
    have hcl := hclosed _ _ _ hd.
    destruct (ctx_inst_sem _ _ _ hinst) as [_ [hs]].
    destruct (ind_telescope_split v p.(puinst) mdecl idecl γ _ (ic_npars _ _ _ hcl) (hs v γ hv hγ))
      as [hp _].
    rw map_app -hpp firstn_app_left in hp; [now len|].
    exact (params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hp).
  Qed.

  Lemma case_mem Γ ci p c brs indices ps mdecl idecl :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ c ∈ interp g v γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))) ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    Pty Γ (case_type predctx p indices c) (tSort ps) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      interp g v γ (tCase ci p c brs) ∈ interp g v γ (case_type predctx p indices c)).
  Proof.
    intros predctx ptm hd [hc] hsc hbt [_ [hct]].
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctx_inst_sem _ _ _ ind_inst) as [hwi [hsi]].
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    have hilen := ctx_inst_length ind_inst.
    have hidx : #|indices| = context_assumptions idecl.(ind_indices).
    { rw length_app context_assumptions_rev in hilen. unfold ind_telescope in hilen.
      rw context_assumptions_subst_instance /app_context context_assumptions_app in hilen. lia. }
    have hpc : #|p.(pcontext)| = S #|idecl.(ind_indices)|.
    { destruct wf_pred as [_ hf]. apply Forall2_length in hf. unfold forget_types in hf.
      rw length_map in hf. exact hf. }
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    constructor. intros v γ hv hγ. rw interp_tCase.
    set (pv := map (interp g v γ) (pparams p)).
    set (iv := map (interp g v γ) indices).
    set (cv := interp g v γ c).
    set (v' := subst_instance_valuation (puinst p) v).
    pose proof (hc v γ hv hγ) as hcm. cbn [interp] in hcm. rw map_app in hcm.
    pose proof (fstS (sndS (hind_sub _ _ _ _ v _ cv hd (allowed_informative _ _ allowed_elim) hv hcm))) as hcm'.
    apply ind_sem_elim in hcm'; [|unfold pv; rw length_map; exact hpp].
    destruct hcm' as [k [bs [hcv hfit]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
      [|destruct hfit].
    destruct hfit as [hbl [hbs hbi]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br [hbr [heq [hwfl [[_ hbody] _]]]]].
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br k cdecl s bs hd hk hcs heq hwfl hv hγ hbs.
    have htyE := branch_type_eq v γ ci mdecl idecl p br k cdecl s bs indices c hd hk hcs hpp hpc
                   hidx hbl' hbi hcv.
    destruct hbody as [_ [hb]].
    pose proof (transpS (fun X => _ ∈ X) htyE (hb v E hv hsatE)) as hmem.
    destruct (Sort.is_propositional (psort p)) eqn:hps.
    - have hT := hct v γ hv hγ. cbn in hT. rw -sort_eq interp_sort_prop // in hT.
      exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ hT hmem) hmem).
    - refine (transpS (fun x => x ∈ _) _ hmem). apply sym. unfold case_val.
      destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
      + have hps' : Sort.is_propositional ps = false by (now rw -sort_eq).
        have hk0 := hsingle_ctors _ _ _ ps k cdecl hd hip hps' allowed_elim hk. subst k.
        have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
        have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
        have hall := hsingle_args _ _ _ ps cdecl (puinst p) v pv bs hd hip hps' allowed_elim hk hcons hv
                       hpvl hpf hbl' hbs.
        assert (hcv0 : cv ≡ ∅) by (unfold ctor_val in hcv; rw hip in hcv; exact hcv).
        destruct brs as [|br0 brs]; [discriminate|]. cbn in hbr. injection hbr as <-.
        refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                  interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                    (bbody br)) (br0 :: brs))) hcv0) _).
        refine (trans (case_sel_empty _ _) _).
        apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl 0 cdecl br0 bs pv ∅ hd hk hbcl).
        unfold branch_bs. rw hip. exact (all_empty_repeat _ _ hbl' hall).
      + refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                  interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                    (bbody br)) brs)) (hcv : cv ≡ ctor_val idecl k bs)) _).
        unfold ctor_val at 1. rw hip.
        assert (hkl : k < #|brs|) by (now apply nth_error_Some_length in hbr).
        eapply trans; [apply case_sel_ctor; rw mapi_length; exact hkl|].
        rw (nth_mapi _ _ _ _ _ hbr).
        apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl k cdecl br bs pv _ hd hk hbcl).
        rw -hbl'. exact (dec_ctor_val idecl k bs hip).
  Qed.


  (** A match in Type on a constructor's value takes that constructor's
      branch. *)
  Lemma case_select v γ ci (p : predicate term) brs mdecl idecl k cdecl br bs pv cv (ps : sort) :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error brs k = Some br ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    Sort.is_propositional ps = false -> is_allowed_ind_elimination idecl.(ind_kelim) ps ->
    consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
    satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation p.(puinst) v) (ptel mdecl) junk pv ->
    tsat g (subst_instance_valuation p.(puinst) v) (ctel cdecl)
      (penv g (subst_instance_valuation p.(puinst) v) mdecl pv) bs ->
    cv ≡ ctor_val idecl k bs ->
    case_val g v γ ci p brs pv cv ≡ interp g v (branch_env v mdecl cdecl p.(puinst) pv bs γ) br.(bbody).
  Proof.
    intros hd hk hbr hbcl hbl hps hel hcons hv hpvl hpf hbs hcv. unfold case_val.
    destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
    - have hk0 := hsingle_ctors _ _ _ ps k cdecl hd hip hps hel hk. subst k.
      have hall := hsingle_args _ _ _ ps cdecl (puinst p) v pv bs hd hip hps hel hk hcons hv hpvl hpf hbl hbs.
      assert (hcv0 : cv ≡ ∅) by (unfold ctor_val in hcv; rw hip in hcv; exact hcv).
      destruct brs as [|br0 brs]; [discriminate|]. cbn in hbr. injection hbr as <-.
      refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                  (bbody br)) (br0 :: brs))) hcv0) _).
      refine (trans (case_sel_empty _ _) _).
      apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl 0 cdecl br0 bs pv ∅ hd hk hbcl).
      unfold branch_bs. rw hip. exact (all_empty_repeat _ _ hbl hall).
    - refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
                interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                  (bbody br)) brs)) hcv) _).
      unfold ctor_val at 1. rw hip.
      assert (hkl : k < #|brs|) by (now apply nth_error_Some_length in hbr).
      eapply trans; [apply case_sel_ctor; rw mapi_length; exact hkl|].
      rw (nth_mapi _ _ _ _ _ hbr).
      apply (branch_val_eq v γ (ci_ind ci) p mdecl idecl k cdecl br bs pv _ hd hk hbcl).
      rw -hbl. exact (dec_ctor_val idecl k bs hip).
  Qed.

  Lemma iota_red_sem v γ npar p args br :
    #|skipn npar args| = context_assumptions br.(bcontext) ->
    interp g v γ (iota_red npar p args br) ≡
    interp g v (tenv g v (List.rev (inst_case_branch_context p br)) γ
                  (map (interp g v γ) (skipn npar args))) br.(bbody).
  Proof.
    intros hl. unfold iota_red.
    have hcs := @mk_ctx_subst_spec (inst_case_branch_context p br) (skipn npar args)
                  ltac:(unfold inst_case_branch_context; rw inst_case_context_assumptions hl; reflexivity).
    rw -(context_subst_subst_expand_lets _ _ _ _ 0 hcs).
    refine (trans (interp_subst_list g v _ _ γ) _).
    exact (interp_ext _ _ _ _ _ (context_subst_env g v _ _ _ hcs γ)).
  Qed.

  Lemma icbc_branch_env v γ ci mdecl idecl p br k cdecl s bs :
    declared_inductive Σ ci mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    context_subst mdecl.(ind_params)@[p.(puinst)] p.(pparams) s ->
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ->
    forall i, tenv g v (List.rev (inst_case_branch_context p br)) γ bs i ≡
              branch_env v mdecl cdecl p.(puinst) (map (interp g v γ) p.(pparams)) bs γ i.
  Proof.
    intros hd hk hcs heq i.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed hcl hk) as [hca _].
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    destruct (inst_case_branch_ctx_sem g hg (declared_name Σ) v ci mdecl cdecl p br s γ bs
                heq hcs (ic_params _ _ _ hcl) hca) as [_ ht].
    destruct (Nat.ltb_spec i #|cdecl.(cstr_args)|) as [hi|hi].
    - refine (trans (ht i hi) _). exact (sym (branch_env_arg _ _ _ _ _ _ _ i hi)).
    - replace i with (#|cdecl.(cstr_args)| + (i - #|cdecl.(cstr_args)|)) by lia.
      refine (trans _ (sym (branch_env_shift _ _ _ _ _ _ _ _))).
      have e := tenv_shift g v (List.rev (inst_case_branch_context p br)) γ bs
                  (i - #|cdecl.(cstr_args)|).
      rw List.length_rev in e. unfold inst_case_branch_context in e.
      rw inst_case_context_length hbcl in e. exact e.
  Qed.

  Lemma sound_iota_rel Γ  ci mdecl idecl cdecl c u args p ps brs br indices :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) c = Some cdecl ->
    ctx_inst TPΓ Γ args (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
    cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args =
      tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Pcu Γ  (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
      (iota_red ci.(ci_npar) p args br) (case_type predctx p indices (tConstruct ci.(ci_ind) c u args)).
  Proof.
    intros predctx ptm hd hk hinst heqty hsc hbt hbr hlen.
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctor_closed hcl hk) as [hca _].
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br' [hbr' [heq [hwfl [[_ hbody] [_ hbrty]]]]]].
    rw hbr in hbr'. injection hbr' as <-.
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    have hass : context_assumptions br.(bcontext) = context_assumptions cdecl.(cstr_args).
    { rw (eq_context_upto_names_context_assumptions _ _ heq). apply cstr_branch_context_assumptions. }
    have hfirst : firstn mdecl.(ind_npars) args = p.(pparams).
    { unfold cstr_node_type in heqty. injection heqty as heqa.
      rw hn. apply app_inj_length_l in heqa as [h _]; [exact h|].
      rw length_firstn hpp -hn. lia. }
    constructor. intros v γ hv hγ.
    set (av := map (interp g v γ) args).
    set (pv := map (interp g v γ) (pparams p)).
    set (bs := map (interp g v γ) (skipn ci.(ci_npar) args)).
    have hpv : pv = firstn mdecl.(ind_npars) av by (unfold pv, av; now rw -hfirst firstn_map).
    have hbsav : bs = skipn mdecl.(ind_npars) av by (unfold bs, av; now rw eq_npars skipn_map).
    have hbl : #|bs| = context_assumptions cdecl.(cstr_args).
    { unfold bs. rw length_map length_skipn. lia. }
    have hav : mdecl.(ind_npars) <= #|av| by (unfold av; rw length_map; lia).
    destruct (ctx_inst_sem _ _ _ hinst) as [_ [hs]].
    pose proof (hs v γ hv hγ) as hsat. rw cstr_telescope_eq in hsat.
    destruct (tele_split v (puinst p) mdecl _ γ av hn hsat) as [_ hargs].
    destruct (cstr_env_agree v (puinst p) mdecl cdecl γ av hn hav (ic_params _ _ _ hcl) hca) as [_ hiff].
    pose proof (fstS hiff hargs) as hbs. rw -hpv -hbsav in hbs.
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br c cdecl s bs hd hk hcs heq hwfl hv hγ hbs.
    have hTE := icbc_branch_env v γ ci mdecl idecl p br c cdecl s bs hd hk hcs heq.
    have hsk : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext) by (rw length_skipn; lia).
    refine (trans _ (sym (iota_red_sem v γ _ p args br hsk))).
    refine (trans _ (sym (interp_ext _ _ _ _ _ hTE))).
    rw interp_tCase.
    destruct (Sort.is_propositional (psort p)) eqn:hps.
    - destruct hbody as [_ [hb]]. destruct hbrty as [_ [hty]].
      have hmem := hb v E hv hsatE. have hT := hty v E hv hsatE.
      cbn in hT. rw -sort_eq interp_sort_prop // in hT.
      exact (sym (in_prop_empty _ _ hT hmem)).
    - have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
      have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
      apply (case_select v γ ci p brs mdecl idecl c cdecl br bs pv _ ps hd hk hbr hbcl hbl
               ltac:(now rw -sort_eq) allowed_elim hcons hv hpvl hpf hbs).
      cbn [interp]. refine (trans (hctor _ c _ _ u v _ hd) _). unfold ctor_sem.
      fold av. rw -hbsav. reflexivity.
  Qed.

  (** ** Irrelevant iota *)

  Context (hirr_prop : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort)).

  Definition body_shape (Δ : context) : list bool :=
    map (fun d => match d.(decl_body) with None => true | Some _ => false end) Δ.

  Lemma body_shape_map_tel F T : body_shape (map_tel F T) = body_shape T.
  Proof.
    unfold body_shape, map_tel, mapi. generalize 0 as k.
    induction T as [|d T IH]; intros k; cbn; [reflexivity|].
    f_equal; [now destruct d as [? [] ? ?]|apply IH].
  Qed.

  Lemma body_shape_rev Δ : body_shape (List.rev Δ) = List.rev (body_shape Δ).
  Proof. unfold body_shape. now rw List.map_rev. Qed.

  Lemma body_shape_fold f Δ : body_shape (fold_context_k f Δ) = body_shape Δ.
  Proof.
    rw -(List.rev_involutive (fold_context_k f Δ)) body_shape_rev rev_fold_context_k
       body_shape_map_tel body_shape_rev List.rev_involutive. reflexivity.
  Qed.

  Lemma body_shape_subst_instance u Δ : body_shape Δ@[u] = body_shape Δ.
  Proof.
    unfold body_shape. rw /subst_instance /subst_instance_context /map_context_su map_map.
    apply map_ext. intros [? [] ? ?]; reflexivity.
  Qed.

  Lemma body_shape_map2 (nas : list aname) X :
    #|nas| = #|X| -> body_shape (map2 set_binder_name nas X) = body_shape X.
  Proof.
    induction nas as [|na nas IH] in X |- *; destruct X as [|d X]; cbn; intros h; try lia;
      [reflexivity|]. f_equal. apply IH. lia.
  Qed.

  Lemma body_shape_case_branch_context ci mdecl p (bnames : list aname) cdecl :
    #|bnames| = #|cdecl.(cstr_args)| ->
    body_shape (case_branch_context ci mdecl p bnames cdecl) = body_shape cdecl.(cstr_args).
  Proof.
    intros hl. unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
    rw body_shape_map2; [now len|].
    unfold inst_case_context, cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx,
      subst_context, lift_context.
    rw body_shape_fold. rw body_shape_subst_instance. rw body_shape_fold. rw body_shape_fold. reflexivity.
  Qed.

  Lemma nth_error_body_shape Δ Δ' j d :
    body_shape Δ = body_shape Δ' -> nth_error Δ j = Some d -> d.(decl_body) = None ->
    exists d', nth_error Δ' j = Some d' /\ d'.(decl_body) = None.
  Proof.
    intros e hj hb.
    have h1 : nth_error (body_shape Δ) j = Some true by (unfold body_shape; now rw nth_error_map hj /= hb).
    rw e in h1. unfold body_shape in h1. rw nth_error_map in h1.
    destruct (nth_error Δ' j) as [d'|]; cbn in h1; [|discriminate].
    exists d'. split; [reflexivity|]. destruct (decl_body d'); [discriminate|reflexivity].
  Qed.

  Lemma skipn_repeat {A} (x : A) n m : skipn n (repeat x m) = repeat x (m - n).
  Proof.
    induction n as [|n IH] in m |- *; destruct m; cbn; auto.
  Qed.

  Lemma tenv_repeat_empty v Δ γ m j d :
    nth_error Δ j = Some d -> d.(decl_body) = None ->
    tenv g v (List.rev Δ) γ (repeat ∅ m) j ≡ ∅.
  Proof.
    induction Δ as [|d0 Δ IH] in j, m |- *; [destruct j; discriminate|].
    intros hj hb. cbn [List.rev]. refine (trans (tenv_app _ _ _ _ _ _ j) _).
    rw skipn_repeat. destruct j as [|j]; cbn in hj.
    - injection hj as ->. destruct d as [na b ty s]; cbn in hb |- *. subst b.
      destruct (m - _); reflexivity.
    - destruct d0 as [na [b|] ty s]; cbn; apply IH; assumption.
  Qed.

  (** Every projection [make_projections] emits denotes [∅] when the value
      of its record is [∅] and its branch reads an assumption at [∅]. *)
  Lemma make_projections_empty v γ ci (c : term) pp pi pu pctx bctx ctx pre ctx_args :
    ctx = pre ++ ctx_args ->
    interp g v γ c ≡ ∅ ->
    (forall j d, nth_error ctx j = Some d -> d.(decl_body) = None ->
       ctx_env #|bctx| (g.(g_branch) ci.(ci_ind) 0 pu v (map (interp g v γ) pp) ∅) γ j ≡ ∅) ->
    all_in (fun x => x ≡ ∅)
      (map (interp g v γ) (make_projections ci c pp pi pu pctx bctx ctx ctx_args)).
  Proof.
    intros hctx hc hH. induction ctx_args as [|d rest IH] in pre, hctx |- *; cbn; [exact ttS|].
    have IH' := IH (pre ++ [d]) ltac:(now rw -app_assoc).
    destruct d as [na [b|] ty s]; cbn; [exact IH'|].
    split; [|exact IH'].
    destruct (Sort.is_propositional s); [reflexivity|].
    refine (trans (fequal (fun x => case_sel x
              [ctx_env #|bctx| (g_branch g (ci_ind ci) 0 pu v (map (interp g v γ) pp) x) γ
                 (#|ctx| - S #|rest|)]) hc) _).
    refine (trans (case_sel_empty _ _) _).
    apply (hH _ {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}); [|reflexivity].
    rw hctx nth_error_app2; [rw length_app; cbn; lia|].
    replace (#|pre ++ _ :: rest| - S #|rest| - #|pre|) with 0 by (rw length_app; cbn; lia).
    reflexivity.
  Qed.

  Lemma all_in_rev (P : ZFSet -> SProp) l : all_in P l -> all_in P (List.rev l).
  Proof.
    induction l as [|a l IH]; cbn; [easy|]. intros [h1 h2].
    have h := IH h2. clear IH h2. induction (List.rev l) as [|b l' IH']; cbn in *.
    - split; [exact h1|exact ttS].
    - split; [exact (fstS h)|exact (IH' (sndS h))].
  Qed.

  Lemma sound_iota_irrel Γ  ci mdecl idecl cdecl indices c p ps brs br :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
    Pty Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
                        p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 cbty.1) in
    Pcu Γ  (tCase ci p c brs) (iota_red 0 p (get_proj c) br) (case_type predctx p indices c).
  Proof.
    intros predctx ptm hd hirr hall [_ [hc]] hsc hbt hk0 hbr0 cbty ci_br get_proj.
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctor_closed hcl hk0) as [hca _].
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk0) as [br' [hbr' [heq [hwfl [[_ hbody] [_ hbrty]]]]]].
    rw hbr0 in hbr'. injection hbr' as <-.
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    have hass : context_assumptions br.(bcontext) = context_assumptions cdecl.(cstr_args).
    { rw (eq_context_upto_names_context_assumptions _ _ heq). apply cstr_branch_context_assumptions. }
    have hip := hirr_prop _ _ _ hd hirr.
    have hs0 : Sort.is_propositional Sort.type0 = false by reflexivity.
    have hbnl : #|forget_types br.(bcontext)| = #|cdecl.(cstr_args)| by (unfold forget_types; now len).
    have hctxeq : cbty.1 = case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl
      by apply case_branch_type_fst.
    have hctxl : #|cbty.1| = #|cdecl.(cstr_args)|.
    { rw hctxeq. unfold case_branch_context, case_branch_context_gen.
      rw MRList.map2_length. unfold pre_case_branch_context_gen.
      rw inst_case_context_length cstr_branch_context_length. lia. }
    have hctxa : context_assumptions cbty.1 = context_assumptions cdecl.(cstr_args).
    { have e := body_shape_case_branch_context ci.(ci_ind) mdecl p _ cdecl hbnl.
      rw -hctxeq in e. clear -e. revert e. generalize (cstr_args cdecl) as Δ'. generalize cbty.1 as Δ.
      induction Δ as [|d Δ IH]; destruct Δ' as [|d' Δ']; cbn; intros e; try discriminate; auto.
      injection e as e1 e2. rw (IH _ e2).
      destruct (decl_body d), (decl_body d'); cbn in *; congruence. }
    constructor. intros v γ hv hγ.
    set (pv := map (interp g v γ) (pparams p)).
    set (cv := interp g v γ c).
    pose proof (hc v γ hv hγ) as hcm. cbn [interp] in hcm. rw map_app in hcm.
    pose proof (fstS (sndS (hind_sub _ _ _ _ v _ cv hd (allowed_informative _ _ (hall Sort.type0)) hv hcm))) as hcm'.
    apply ind_sem_elim in hcm'; [|unfold pv; rw length_map; exact hpp].
    destruct hcm' as [k [bs [hcv hfit]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl'|] eqn:hk;
      [|destruct hfit].
    have hk' := hsingle_ctors _ _ _ Sort.type0 k cdecl' hd hip hs0 (hall _) hk. subst k.
    rw hk0 in hk. injection hk as <-.
    destruct hfit as [hbl [hbs _]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
    have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
    have hall0 := hsingle_args _ _ _ Sort.type0 cdecl (puinst p) v pv bs hd hip hs0 (hall _) hk0 hcons hv
                    hpvl hpf hbl' hbs.
    assert (hcv0 : cv ≡ ∅) by (unfold ctor_val in hcv; rw hip in hcv; exact hcv).
    set (m := context_assumptions cdecl.(cstr_args)).
    have hrep := all_empty_repeat _ _ hbl' hall0.
    (* the projections *)
    have hpl : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext).
    { unfold get_proj. rw skipn_0 List.length_rev make_projections_length hctxa hass. reflexivity. }
    assert (hproj : map (interp g v γ) (skipn 0 (get_proj c)) ≡ repeat ∅ m).
    { rw skipn_0. unfold get_proj. rw List.map_rev.
      apply sym, all_empty_repeat; [rw List.length_rev length_map make_projections_length hctxa; reflexivity|].
      apply all_in_rev.
      apply (make_projections_empty v γ ci_br c _ _ _ _ _ cbty.1 [] cbty.1 eq_refl hcv0).
      intros j d hj hb. unfold ctx_env.
      have hjl : j < #|cbty.1| by (now apply nth_error_Some_length in hj).
      rw cstr_branch_context_length. rw (proj2 (Nat.ltb_lt j #|cstr_args cdecl|) ltac:(lia)).
      apply (fequal (fun l => nth j l ∅)) in hrep.
      refine (trans (fequal (fun l => nth j l ∅) (hbranch _ _ _ _ _ _ _ _ hd cdecl hk0)) _).
      unfold branch_sem. rw hk0. unfold branch_bs. rw hip. rw nth_map_seq; [lia|].
      rw hctxeq in hj.
      destruct (nth_error_body_shape _ _ _ _ (body_shape_case_branch_context _ _ _ _ _ hbnl) hj hb)
        as [d' [hj' hb']].
      exact (tenv_repeat_empty _ _ _ _ _ _ hj' hb'). }
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hTE := icbc_branch_env v γ ci.(ci_ind) mdecl idecl p br 0 cdecl s bs hd hk0 hcs heq.
    refine (trans _ (sym (iota_red_sem v γ 0 p (get_proj c) br hpl))).
    refine (trans _ (sym (interp_ext _ _ _ _ _ (fun i => trans (fequal (fun l => tenv g v _ γ l i) (trans hproj hrep)) (hTE i))))).
    rw interp_tCase.
    destruct (Sort.is_propositional (psort p)) eqn:hps.
    - have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br 0 cdecl s bs hd hk0 hcs heq hwfl hv hγ hbs.
      destruct hbody as [_ [hb]]. destruct hbrty as [_ [hty]].
      have hmem := hb v E hv hsatE. have hT := hty v E hv hsatE.
      cbn in hT. rw -sort_eq interp_sort_prop // in hT.
      exact (sym (in_prop_empty _ _ hT hmem)).
    - apply (case_select v γ ci p brs mdecl idecl 0 cdecl br bs pv cv ps hd hk0 hbr0 hbcl hbl'
               ltac:(now rw -sort_eq) allowed_elim hcons hv hpvl hpf hbs hcv).
  Qed.

  (** ** Projections, and no fixpoints

      A projection reads a field of a record's value.  The declaration of a
      record says how its projections' types are its fields' types, read
      with the earlier fields as projections; what [g] has to provide is
      that a field that is a proof is the one proof. *)

  Context (hproj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)))).
  Context (hfield_prop : forall ind mdecl idecl cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    nth j bs ∅ ≡ ∅).

  Lemma filter_ass_length Δ : #|filter is_ass Δ| = context_assumptions Δ.
  Proof. induction Δ as [|[na [b|] ty s] Δ IH]; cbn; [reflexivity|exact IH|now rw IH]. Qed.

  Lemma asorts_length Δ : #|asorts Δ| = context_assumptions Δ.
  Proof. unfold asorts. now rw List.length_rev length_map filter_ass_length. Qed.

  (** A field's sort, in the smashed context of the record's fields and
      parameters. *)
  Lemma smash_field_sort (Δ Γp : context) k decl :
    k < context_assumptions Δ ->
    nth_error (smash_context [] (Δ ++ Γp)) (context_assumptions Δ - S k) = Some decl ->
    decl.(decl_sort) = nth k (asorts Δ) Sort.type0.
  Proof.
    intros hk h.
    have e := f_equal (fun l => nth_error l (context_assumptions Δ - S k)) (smash_sorts (Δ ++ Γp)).
    cbn in e. rw nth_error_map h filter_app map_app nth_error_app1 in e;
      [rw length_map filter_ass_length; lia|].
    unfold asorts. rw (nth_indep _ _ decl.(decl_sort)); [rw List.length_rev length_map filter_ass_length; lia|].
    rw rev_nth; [rw length_map filter_ass_length; lia|].
    rw length_map filter_ass_length.
    replace (context_assumptions Δ - S k) with (context_assumptions Δ - S k) in e by reflexivity.
    symmetry. apply nth_error_nth. rw nth_error_map in e |- *. cbn in e.
    destruct (nth_error (filter is_ass Δ) _) as [d|] eqn:hd; cbn in e |- *; [|discriminate].
    injection e as e. now rw e.
  Qed.

  Lemma proj_sort_eq ind mdecl idecl cdecl j pdecl :
    on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ->
    nth_error idecl.(ind_projs) j = Some pdecl ->
    j < context_assumptions cdecl.(cstr_args) /\ pdecl.(proj_sort) = nth j (asorts cdecl.(cstr_args)) Sort.type0.
  Proof.
    intros hop hj. destruct hop as [_ _ _ _ hall hprojs].
    have hjl : j < context_assumptions cdecl.(cstr_args) by (apply nth_error_Some_length in hj; lia).
    split; [exact hjl|].
    have hon := unbox (Alli_nth_error _ _ _ _ _ _ hprojs hj). cbn in hon. unfold on_projection in hon.
    destruct (nth_error (smash_context [] (cstr_args cdecl ++ ind_params mdecl)) _) as [decl|] eqn:hd; [|destruct hon].
    destruct hon as [_ _ hs _]. rw hs. exact (smash_field_sort _ _ _ _ hjl hd).
  Qed.

  Lemma proj_shape p mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    idecl.(ind_ctors) = [cdecl] /\ p.(proj_arg) < context_assumptions cdecl.(cstr_args) /\
    (Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional pdecl.(proj_sort)).
  Proof.
    intros [[hd hk] [hp _]].
    have hne : idecl.(ind_projs) <> [] by (intros e; rw e in hp; destruct (proj_arg p); discriminate).
    destruct (hproj_rec _ _ _ hd hne) as [c [hcs [hop hpi]]].
    rw hcs in hk. cbn in hk. injection hk as ->.
    destruct (proj_sort_eq _ _ _ _ _ _ hop hp) as [hl hs].
    split; [exact hcs|]. split; [exact hl|].
    intros hip. rw hs. have h := hpi hip. eapply forallb_forall in h; [exact h|].
    apply nth_In. rw asorts_length. exact hl.
  Qed.

  Lemma interp_lift1 g' w k t E :
    interp g' w E (lift 1 k t) ≡ interp g' w (fun i => if i <? k then E i else E (1 + i)) t.
  Proof.
    rw lift_rename. refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext. intros i.
    unfold lift_renaming. destruct (Nat.leb_spec k i), (Nat.ltb_spec i k); try lia; reflexivity.
  Qed.

  Lemma nth_projs ind npars u params sorts k i :
    i < k -> nth i (projs ind npars u params sorts k) (tRel 0) =
      tProj (mkProjection ind npars (k - S i)) u params
        (match nth_error sorts (k - S i) with Some s => s | None => Sort.type0 end) (tRel 0).
  Proof.
    induction k as [|k IH] in i |- *; [lia|]. intros hi. destruct i as [|i].
    - cbn [projs nth]. now replace (S k - 1) with k by lia.
    - cbn [projs nth]. rw (IH i ltac:(lia)). now replace (S k - S (S i)) with (k - S i) by lia.
  Qed.

  (** The value of a relevant record and its fields. *)
  Lemma proj_dnth idecl k bs :
    Sort.is_propositional idecl.(ind_sort) = false -> k < #|bs| ->
    dnth k (psnd (ctor_val idecl 0 bs)) ≡ nth k bs ∅.
  Proof.
    intros hrel hk. unfold ctor_val. rw hrel.
    refine (trans (fequal (dnth k) (psnd_pair _ _)) _). exact (dnth_enc _ _ hk).
  Qed.

  Lemma proj_field p mdecl idecl cdecl pdecl u v pv bs E :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    E 0 ≡ ctor_val idecl 0 bs -> (forall i, i < #|pv| -> E (S i) ≡ nth i (List.rev pv) ∅) ->
    nth p.(proj_arg) bs ∅ ∈ interp g v E pdecl.(proj_type)@[u] ∧
    (Sort.is_propositional pdecl.(proj_sort) -> nth p.(proj_arg) bs ∅ ≡ ∅).
  Proof.
    intros hdp hu hv hpv hp hbl hbs hE0 hEp.
    pose proof hdp as [[hd hk0] [hpi _]].
    have hne : idecl.(ind_projs) <> [] by (intros e; rw e in hpi; destruct (proj_arg p); discriminate).
    destruct (hproj_rec _ _ _ hd hne) as [c [hcs [hop hpropind]]].
    rw hcs in hk0. cbn in hk0. injection hk0 as <-.
    set (k := proj_arg p) in *.
    set (w := subst_instance_valuation u v) in *.
    have hcl := hclosed _ _ _ hd.
    destruct (ctor_closed hcl (eq_trans (f_equal (fun l => nth_error l 0) hcs) eq_refl)) as [hca _].
    destruct (proj_sort_eq _ _ _ _ _ _ hop hpi) as [hkl hks].
    have hfp := hfield_prop _ _ _ c u v pv bs hd hne (f_equal (fun l => nth_error l 0) hcs) hu hv hpv hp hbl hbs.
    split; [|intros hps; apply hfp; [lia|now rw -hks]].
    (* the projection's type *)
    pose proof hop as [_ _ _ _ hall hprojs].
    have hon := unbox (Alli_nth_error _ _ _ _ _ _ hprojs hpi). cbn in hon. unfold on_projection in hon.
    destruct (nth_error (smash_context [] (cstr_args c ++ ind_params mdecl)) (context_assumptions (cstr_args c) - S k))
      as [decl|] eqn:hdecl; [|destruct hon].
    destruct hon as [_ hty _ _]. rw hty.
    refine (transpS (fun X => _ ∈ X) (sym (interp_subst_instance _ _ _ _ _ hg)) _). fold w.
    refine (transpS (fun X => _ ∈ X) (sym (interp_subst _ _ _ _ _ _)) _).
    refine (transpS (fun X => _ ∈ X) (sym (interp_lift1 _ _ _ _ _)) _).
    (* the smashed telescope of the parameters and the fields *)
    set (S0 := smash_context [] (cstr_args c ++ ind_params mdecl)).
    set (γ0 := fun i => E (S #|pv| + i)).
    have hS0l : #|S0| = context_assumptions (cstr_args c) + context_assumptions (ind_params mdecl).
    { unfold S0. rw smash_context_length context_assumptions_app. cbn. lia. }
    assert (hts : tsat g w (List.rev S0) γ0 (pv ++ bs)).
    { destruct (smash_tsat g w (cstr_args c ++ ind_params mdecl)) as [hsm]. apply (sndS (hsm _ _)).
      rw List.rev_app_distr. apply (sndS (tsat_app _ _ _ _ _ _)).
      have hca' : context_assumptions (List.rev (ind_params mdecl)) = #|pv| by (rw context_assumptions_rev; lia).
      destruct (tclosed_sem g w _ 0 (List.rev (ind_params mdecl)) junk γ0 pv (ic_params _ _ _ hcl)
                  (fun i hi => match Nat.nlt_0_r i hi with end)) as [hpp hpe].
      split.
      - apply (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca'))). exact (fstS hpp hp).
      - rw hca' skipn_all_app.
        refine (fstS (fstS (tclosed_sem g w _ _ _ _ _ bs hca _)) hbs).
        intros i hi. refine (trans (hpe i ltac:(rw List.length_rev; lia)) _).
        apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca') i). }
    have hass : Forall (fun d => d.(decl_body) = None) (List.rev S0) by (apply Forall_rev, smash_assumptions).
    have hpos : nth_error (List.rev S0) (#|pv| + k) = Some decl.
    { rw -hdecl. rw (nth_error_rev S0 (context_assumptions (cstr_args c) - S k)); [lia|].
      f_equal. lia. }
    have hm := tsat_ass_nth g w (List.rev S0) γ0 (pv ++ bs) hass
                 ltac:(rw length_app List.length_rev; lia) hts _ _ hpos.
    rw app_nth2_plus in hm.
    refine (transpS (fun X => _ ∈ X) _ hm). apply interp_ext. intros i.
    unfold subst_env. rw projs_length.
    destruct (Nat.ltb_spec i (#|pv| + k)) as [h1|h1]; destruct (Nat.ltb_spec i k) as [h2|h2].
    - (* an earlier field, read as its projection *)
      rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l _)) Nat.sub_0_r.
      rw (proj2 (Nat.ltb_lt _ _) h2). rw (nth_projs _ _ _ _ _ _ _ h2). cbn [interp].
      rw app_nth2; [lia|]. replace (#|pv| + k - S i - #|pv|) with (k - S i) by lia.
      rw nth_error_map.
      destruct (nth_error (ind_projs idecl) (k - S i)) as [pd|] eqn:hpd.
      2:{ apply nth_error_None in hpd. lia. }
      cbn. destruct (proj_sort_eq _ _ _ _ _ _ hop hpd) as [_ hsd]. rw hsd.
      destruct (Sort.is_propositional (nth (k - S i) (asorts (cstr_args c)) Sort.type0)) eqn:es.
      + apply hfp; [lia|exact es].
      + destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
        * exfalso.
          have hin : In (nth (k - S i) (asorts (cstr_args c)) Sort.type0) (asorts (cstr_args c))
            by (apply nth_In; rw asorts_length; lia).
          have h' := proj1 (forallb_forall _ _) (hpropind eq_refl) _ hin.
          rw h' in es. discriminate.
        * apply sym. refine (trans (fequal (fun y => dnth _ (psnd y)) hE0) _).
          apply proj_dnth; [exact hip|lia].
    - (* a parameter *)
      rw (proj2 (Nat.ltb_ge (1 + i) 0) (Nat.le_0_l _)) Nat.sub_0_r.
      rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : k <= 1 + i)).
      rw app_nth1; [lia|]. replace (1 + i - k) with (S (i - k)) by lia.
      apply sym. refine (trans (hEp (i - k) ltac:(lia)) _).
      rw rev_nth; [lia|]. replace (#|pv| - S (i - k)) with (#|pv| + k - S i) by lia. reflexivity.
    - lia.
    - (* above the telescope *)
      rw (proj2 (Nat.ltb_ge (1 + i) 0) (Nat.le_0_l _)) Nat.sub_0_r.
      rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : k <= 1 + i)).
      unfold γ0. replace (S #|pv| + (i - (#|pv| + k))) with (1 + i - k) by lia. reflexivity.
  Qed.

  (** ** Blocks of fixpoints

      What the model asks of a block of fixpoints: given the premises of
      [type_Fix], with their soundness, it has a unique solution. *)
  Definition fix_prems (Γ : context) (mfix : mfixpoint) : Type :=
    (All_local_env (lift_typing1 TPΓ) Γ ×
     fix_guard Σ Γ mfix ×
     All (on_def_type (lift_typing1 TPΓ) Γ) mfix ×
     All (on_def_body (lift_typing1 TPΓ) (fix_context mfix) Γ) mfix ×
     wf_fixpoint Σ mfix ×
     All (fun ob => TPX Γ (ob_lambda ob) (ob_pi ob) × TPX Γ (ob_pi ob) (tSort (ob_pi_sort ob)))
       (guard_obligations Σ mfix))%type.

  Context (hfix : forall Γ mfix, fix_prems Γ mfix ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))))).

  (** Blocks of cofixpoints: the model has none (the fragment [wfm] excludes
      [tCoFix]).  What it asks: the premises of [type_CoFix] never hold. *)
  Definition cofix_prems (Γ : context) (mfix : mfixpoint) : Type :=
    (All_local_env (lift_typing1 TPΓ) Γ ×
     cofix_guard Σ Γ mfix ×
     All (on_def_type (lift_typing1 TPΓ) Γ) mfix ×
     All (on_def_body (lift_typing1 TPΓ) (fix_context mfix) Γ) mfix ×
     wf_cofixpoint Σ mfix)%type.

  Context (hcofix : forall Γ mfix, cofix_prems Γ mfix -> False).

  Lemma nth_fix_tys v γ mfix k d :
    nth_error mfix k = Some d -> nth k (fix_tys g v γ mfix) ∅ = interp g v γ d.(dtype).
  Proof.
    intros h. have hk := nth_error_Some_length h. unfold fix_tys.
    rw (nth_indep _ ∅ (interp g v γ d.(dtype))); [rw length_map; exact hk|].
    rw (map_nth (fun d => interp g v γ d.(dtype))) (nth_error_nth _ _ _ h). reflexivity.
  Qed.

  Lemma nth_fix_bods v γ mfix k d vals :
    nth_error mfix k = Some d ->
    nth k (fix_bods g v γ mfix) (fun _ => ∅) vals = interp g v (ctx_env #|mfix| vals γ) d.(dbody).
  Proof.
    intros h. have hk := nth_error_Some_length h. unfold fix_bods.
    rw (nth_indep _ (fun _ => ∅) (fun vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody)));
      [rw length_map; exact hk|].
    rw (map_nth (fun d vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody))) (nth_error_nth _ _ _ h).
    reflexivity.
  Qed.

  (** The values of a solution satisfy the context of the block. *)
  Lemma sat_ass_fix_context_box v γ mfix : forall l, #|l| = #|mfix| ->
    Box ((forall k, k < #|mfix| -> nth k l ∅ ∈ nth k (fix_tys g v γ mfix) ∅) ->
         sat_ass g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix)).
  Proof.
    unfold fix_context, fix_tys.
    induction mfix as [|d mfix IH] using rev_ind; intros l hl; [constructor; intros _; exact ttS|].
    destruct l as [|x l _] using rev_ind.
    { cbn in hl. rw length_app in hl. cbn in hl. lia. }
    rw !length_app in hl. cbn in hl.
    destruct (IH l ltac:(lia)) as [IH'].
    constructor. intros h.
    rw mapi_app List.rev_app_distr. cbn [mapi_rec List.rev app].
    rw !List.rev_app_distr. cbn [List.rev app].
    rw length_app. cbn [length].
    split.
    - apply (sat_ass_ext _ _ _ (ctx_env #|mfix| (List.rev l) γ)).
      { intros i. unfold ctx_env.
        destruct (Nat.ltb_spec i #|mfix|), (Nat.ltb_spec (S i) (#|mfix| + 1)); try lia.
        - reflexivity.
        - now replace (S i - (#|mfix| + 1)) with (i - #|mfix|) by lia. }
      apply IH'. intros k hk.
      specialize (h k ltac:(rw length_app; cbn; lia)).
      rw app_nth1 in h; [lia|]. rw map_app app_nth1 in h; [rw length_map; lia|]. exact h.
    - cbn. specialize (h #|mfix| ltac:(rw length_app; cbn; lia)).
      rw app_nth2 in h; [lia|]. rw map_app app_nth2 in h; [rw length_map; lia|].
      have hl' : #|l| = #|mfix| by lia.
      rw length_map hl' Nat.sub_diag in h. cbn in h. rw Nat.add_0_r.
      refine (transpS (fun X => _ ∈ X) (sym (interp_lift0 _ _ _ _ _)) _).
      assert (e0 : ctx_env (#|mfix| + 1) (x :: List.rev l) γ 0 ≡ x)
        by (unfold ctx_env; destruct (Nat.ltb_spec 0 (#|mfix| + 1)); [reflexivity|lia]).
      refine (transpS (fun y => y ∈ _) (sym e0) _).
      refine (transpS (fun X => _ ∈ X) (interp_ext _ _ _ γ _ _) h).
      intros i. unfold ctx_env.
      destruct (Nat.ltb_spec (S (#|mfix| + i)) (#|mfix| + 1)); [lia|].
      now replace (S (#|mfix| + i) - (#|mfix| + 1)) with i by lia.
  Qed.

  Lemma sat_ass_fix_context v γ mfix l :
    #|l| = #|mfix| ->
    (forall k, k < #|mfix| -> nth k l ∅ ∈ nth k (fix_tys g v γ mfix) ∅) ->
    sat_ass g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix).
  Proof. intros hl. destruct (sat_ass_fix_context_box v γ mfix l hl) as [h]. exact h. Qed.

  Lemma fix_sol_sat Γ mfix v γ l :
    All_local_env (lift_typing1 TPΓ) (Γ ,,, fix_context mfix) ->
    satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix) l ->
    sat_ctx g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix ++ Γ).
  Proof.
    intros hw hv hγ [hl hs]. apply (eqS_nat_elim _ _ _ hl). intros hl'.
    destruct (wfl_sat Γ (fix_context mfix) hw) as [h]. apply (h v _ hv).
    - refine (sat_ctx_ext v Γ γ _ _ hγ). intros i. unfold ctx_env. rw fix_context_length.
      destruct (Nat.ltb_spec (#|mfix| + i) #|mfix|); [lia|].
      now replace (#|mfix| + i - #|mfix|) with i by lia.
    - apply sat_ass_fix_context; [exact hl'|]. intros k hk. exact (fstS (hs k hk)).
  Qed.

  (** ** The typed replacement property, rule by rule

      For each typing rule: [PabsT0] of the conclusion from [PabsT0] (and
      [Pty]) of the premises.  [model_sound] assembles them. *)

  (** *** The rules whose conclusion is not an application *)

  Ltac pabs_intro :=
    constructor; intros v hv nloc nfix nih call BaseRel n1 hh hcs k body Eo Ea e ha hsat.

  Ltac pabs_atom :=
    match goal with e : FixShape.abstract _ _ _ _ _ _ ?body = Some _, hcs : CallSyn _ _ _ _ _ |- _ =>
      let hp := fresh "hp" in let htag := fresh "htag" in
      destruct (abs_atom _ _ _ _ _ _ _ _ hcs e eq_refl ltac:(discriminate)) as [hp htag];
      destruct body; try discriminate htag; cbn [FixShape.abstract] in e; obinds e;
      injection e; intros; subst
    end.

  Lemma pabs_rel Γ n : PabsT0 Γ (tRel n).
  Proof.
    pabs_intro.
    destruct (abstract_spine _ _ _ _ _ _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                                  [i [args [args' [et [hf [hl ec]]]]]]].
    - rw app_nil_r in er.
      have ha' : args' = [] by (apply (mkApps_nil_of_noapp h'); rw -er //).
      subst args'. inversion hl. subst args body. cbn [mkApps] in er |- *. subst h'.
      destruct (abstract_plain_rel _ _ _ _ _ _ _ hp eh) as [i [-> [hf ev]]].
      destruct hh as [_ [hloc [hout _]]].
      rw -ev. exact (agree_var g v nloc nfix nih BaseRel hloc hout k Eo Ea i ha hf).
    - subst body. rw app_nil_r in ec. destruct hh as [_ [_ [_ hsite]]].
      refine (trans (hsite _ _ _ _ _ _ _ ec hl ha ttS (All_nil)) _).
      have hi : k + nloc + nfix - 1 - (k + nloc + nfix - 1 - i) = i.
      { move: hf. rw /is_fixvar. move=> /andb_prop [/Nat.leb_le h1 /Nat.ltb_lt h2]. lia. }
      rw hi. reflexivity.
  Qed.

  Lemma pabs_sort Γ s : PabsT0 Γ (tSort s).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_const Γ c u : PabsT0 Γ (tConst c u).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_native Γ ind value : PabsT0 Γ (tNat ind value).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_prim Γ p : PabsT0 Γ (tPrim p).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_cofix Γ mfix idx : PabsT0 Γ (tCoFix mfix idx).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_up Γ s s' A : PabsT0 Γ A -> PabsT0 Γ (tUp s s' A).
  Proof. intros [hA]. pabs_intro. pabs_atom. cbn [interp]. eapply hA; eassumption. Qed.

  Lemma pabs_str Γ n p x : PabsT0 Γ x -> PabsT0 Γ (tStr n p x).
  Proof. intros [hx]. pabs_intro. pabs_atom. cbn [interp]. eapply hx; eassumption. Qed.

  Lemma pabs_upA Γ T s' f : PabsT0 Γ f -> PabsT0 Γ (tUpA T s' f).
  Proof. intros [hf]. pabs_intro. pabs_atom. cbn [interp]. eapply hf; eassumption. Qed.

  Lemma sat_ctx_vass v γ Γ na s A a : sat_ctx g v γ Γ -> a ∈ interp g v γ A ->
    sat_ctx g v (scons a γ) (Γ ,, vass na s A).
  Proof. intros h ha. split; [exact h|split; [exact ha|exact ttS]]. Qed.

  Lemma sat_ctx_vdef v γ Γ na s b B : sat_ctx g v γ Γ -> interp g v γ b ∈ interp g v γ B ->
    sat_ctx g v (scons (interp g v γ b) γ) (Γ ,, vdef na s b B).
  Proof. intros h hb. split; [exact h|split; [exact hb|reflexivity]]. Qed.

  Lemma pabs_prod Γ na sA sB A B : PabsT0 Γ A -> PabsT0 (Γ ,, vass na sA A) B ->
    PabsT0 Γ (tProd na sA sB A B).
  Proof.
    intros [hA] [hB]. pabs_intro. pabs_atom.
    have eA := hA v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo ha hsat.
    assert (eB : ∀ a ∈ interp g v Ea A, interp g v (scons a Ea) B ≡ interp g v (scons a Eo) body2).
    { intros a hin. exact (hB v hv nloc nfix nih call BaseRel n1 hh hcs (S k) _ _ _ eo0
                             (agree_up _ _ _ _ a a (eqS_refl a) ha) (sat_ctx_vass _ _ _ _ _ _ _ hsat hin)). }
    cbn [interp]. destruct Sort.is_propositional.
    - apply propPi_ext; [exact eA|exact eB].
    - apply setPi_ext; [exact eA|exact eB].
  Qed.

  Lemma pabs_lambda Γ na sA sB A B b : PabsT0 Γ A -> PabsT0 (Γ ,, vass na sA A) b ->
    PabsT0 Γ (tLambda na sA sB A B b).
  Proof.
    intros [hA] [hb]. pabs_intro. pabs_atom.
    cbn [interp]. destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext.
    - exact (hA v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo ha hsat).
    - intros a hin. exact (hb v hv nloc nfix nih call BaseRel n1 hh hcs (S k) _ _ _ eo1
                             (agree_up _ _ _ _ a a (eqS_refl a) ha) (sat_ctx_vass _ _ _ _ _ _ _ hsat hin)).
  Qed.

  Lemma pabs_letin Γ na s b B t T : Pty Γ b B -> PabsT0 Γ b -> PabsT0 (Γ ,, vdef na s b B) t ->
    PabsT0 Γ (tLetIn na s b B t T).
  Proof.
    intros [_ [hmem _]] [hb] [ht]. pabs_intro. pabs_atom.
    cbn [interp].
    have eb := hb v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo ha hsat.
    exact (ht v hv nloc nfix nih call BaseRel n1 hh hcs (S k) _ _ _ eo1
             (agree_up _ _ _ _ _ _ eb ha) (sat_ctx_vdef _ _ _ _ _ _ _ hsat (hmem v Ea hv hsat))).
  Qed.

  Lemma pabs_list Γ v nloc nfix nih call BaseRel n1 k Eo Ea l l' :
    satisfies v (global_ext_constraints Σ) -> AbsHyps v nloc nfix nih call BaseRel ->
    CallSyn nloc nfix nih call n1 -> All (PabsT0 Γ) l' ->
    map_option_out (map (FixShape.abstract nloc nfix nih call k []) l) = Some l' ->
    AgreeE BaseRel k Eo Ea -> sat_ctx g v Ea Γ -> map (interp g v Ea) l' ≡ map (interp g v Eo) l.
  Proof.
    intros hv hh hcs hl e ha hsat. apply map_interp_All2.
    have h2 := map_option_out_map_inv _ _ _ e. clear e.
    induction h2 as [|a b l l' hab _ IH]; [constructor|].
    inversion hl as [|? ? [hb] hl']; subst. constructor; [|exact (IH hl')].
    constructor. exact (hb v hv nloc nfix nih call BaseRel n1 hh hcs k a Eo Ea hab ha hsat).
  Qed.

  Lemma pabs_ind Γ ind u args : All (PabsT0 Γ) args -> PabsT0 Γ (tInd ind u args).
  Proof.
    intros hl. pabs_intro. pabs_atom. cbn [interp]. apply fequal.
    exact (pabs_list _ _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs hl eo ha hsat).
  Qed.

  Lemma pabs_construct Γ ind c u args : All (PabsT0 Γ) args -> PabsT0 Γ (tConstruct ind c u args).
  Proof.
    intros hl. pabs_intro. pabs_atom. cbn [interp]. apply fequal.
    exact (pabs_list _ _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs hl eo ha hsat).
  Qed.

  Lemma pabs_proj Γ p u pars s c : PabsT0 Γ c -> PabsT0 Γ (tProj p u pars s c).
  Proof.
    intros [hc]. pabs_intro. pabs_atom. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth _ (psnd x)) (hc v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo0 ha hsat)).
  Qed.

  (** *** The arguments of a spine *)

  Lemma pargs_app Γ na sA sB A B f a : PArgs Γ f -> Pty Γ a A -> PabsT0 Γ a ->
    PArgs Γ (tApp na sA sB A B f a).
  Proof.
    intros hf ha hpa. unfold PArgs. cbn [spine_annots]. apply All_app_inv; [exact hf|].
    constructor; [split; [exact ha|exact hpa]|constructor].
  Qed.

  Lemma pargs_noapp Γ t : isApp t = false -> PArgs Γ t.
  Proof. intros h. unfold PArgs. rw spine_annots_noapp //. Qed.

  (** *** The application rule *)

  (** The arguments of a spine are in their domains. *)
  Lemma args_in_of v γ Γ l : satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    All (fun a => Pty Γ a.(aa_arg) a.(aa_dom) × PabsT0 Γ a.(aa_arg)) l -> ArgsIn g v γ l.
  Proof.
    intros hv hsat hl. induction hl as [|a l [[_ [hmem _]] _] _ IH]; [exact ttS|].
    split; [exact (hmem v γ hv hsat)|exact IH].
  Qed.

  (** The arguments of a spine denote what their preimages do. *)
  Lemma args_abs_of v nloc nfix nih call BaseRel n1 k Eo Ea Γ l :
    satisfies v (global_ext_constraints Σ) -> AbsHyps v nloc nfix nih call BaseRel ->
    CallSyn nloc nfix nih call n1 -> AgreeE BaseRel k Eo Ea -> sat_ctx g v Ea Γ ->
    All (fun a => Pty Γ a.(aa_arg) a.(aa_dom) × PabsT0 Γ a.(aa_arg)) l ->
    All (fun a => Box (forall b, FixShape.abstract nloc nfix nih call k [] b = Some a.(aa_arg) ->
                         interp g v Ea a.(aa_arg) ≡ interp g v Eo b)) l.
  Proof.
    intros hv hh hcs ha hsat hl. eapply All_impl; [exact hl|]. intros a [_ [hp]].
    constructor. intros b e. exact (hp v hv nloc nfix nih call BaseRel n1 hh hcs k b Eo Ea e ha hsat).
  Qed.

  Lemma pabs_app Γ na sA sB A B f a : PabsT0 Γ f -> PArgs Γ f -> PabsT0 Γ a -> Pty Γ a A ->
    PabsT0 Γ (tApp na sA sB A B f a).
  Proof.
    intros hpf hargs hpa hta.
    have hargs' := pargs_app Γ na sA sB A B f a hargs hta hpa.
    destruct hpf as [hf], hpa as [ha']. pabs_intro.
    destruct (abstract_spine _ _ _ _ _ _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                                  [i [args [args' [et [hfv [hl ec]]]]]]].
    - (* a kept head: the function and the argument separately *)
      rw app_nil_r in er. subst body.
      have hcase : args' = [] \/ exists l x, args' = l ++ [x].
      { destruct args' as [|x l _] using rev_ind; [left; reflexivity|right; exists l, x; reflexivity]. }
      destruct hcase as [->|[args'' [a' ->]]]. 2: rename args'' into args'.
      { exfalso. cbn [mkApps] in er. have hn := abstract_plain_noapp _ _ _ _ _ _ _ hp eh.
        rw -er in hn. discriminate hn. }
      destruct (All2_app_inv_r _ _ _ _ _ _ hl) as [args0 [l1 [-> [hl0 hl1]]]].
      inversion hl1 as [|aa ? ? ? haa hnil]; subst. inversion hnil; subst.
      rw mkApps_app in er. cbn [mkApps mkApp] in er. injection er as en esA esB eA eB ef ea.
      subst. rw mkApps_app. cbn [mkApps mkApp interp].
      destruct haa as [_ [_ [-> [_ [_ hab]]]]].
      destruct Sort.is_propositional; [reflexivity|]. apply fequal2.
      + refine (hf v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea _ ha hsat).
        rw (abstract_mkApps _ _ _ _ _ _ _ _ _ hl0) (abstract_head _ _ _ _ _ _ _ hp) eh /= app_nil_r //.
      + exact (ha' v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea hab ha hsat).
    - (* a call: the call-site hypothesis *)
      subst body. rw app_nil_r in ec.
      refine (trans (sndS (sndS (sndS hh)) _ _ _ _ _ _ _ ec hl ha (args_in_of _ _ _ _ hv hsat hargs')
                       (args_abs_of _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs ha hsat hargs')) _).
      have hi : k + nloc + nfix - 1 - (k + nloc + nfix - 1 - i) = i.
      { move: hfv. rw /is_fixvar. move=> /andb_prop [/Nat.leb_le h1 /Nat.ltb_lt h2]. lia. }
      rw hi. reflexivity.
  Qed.

  (** *** Peeling abstractions *)

  Lemma ctxsat_nil Γ : Box (CtxSat Γ []).
  Proof. constructor. intros v E _ h _. exact h. Qed.

  Lemma sat_ass_snoc_inv v E Δ d : sat_ass g v E (Δ ++ [d]) ->
    sat_ass g v E Δ ∧ sat_ass g v (fun i => E (#|Δ| + i)) [d].
  Proof.
    induction Δ as [|d' Δ IH] in E |- *; cbn; [intros h; split; [exact ttS|exact h]|].
    intros [h1 h2]. destruct (IH _ h1) as [h3 h4]. split; [split; [exact h3|exact h2]|exact h4].
  Qed.

  (** A binder [d] whose values, as a telescope, satisfy [Γ ,, d]. *)
  Lemma ctxsat_snoc Γ Δ d :
    Box (forall v γ a, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           sat_ass g v (scons a γ) [d] -> sat_ctx g v (scons a γ) (Γ ,, d)) ->
    Box (CtxSat (Γ ,, d) Δ) -> Box (CtxSat Γ (Δ ++ [d])).
  Proof.
    intros [hd] [h]. constructor. intros v E hv hΓ hΔ.
    destruct (sat_ass_snoc_inv v E Δ d hΔ) as [h1 h2].
    rw length_app in hΓ. cbn [length] in hΓ.
    assert (hΓ' : sat_ctx g v (fun n => E (#|Δ| + S n)) Γ).
    { refine (sat_ctx_ext _ _ _ _ _ hΓ). intros n. now replace (#|Δ| + 1 + n) with (#|Δ| + S n) by lia. }
    have hd' := hd v (fun n => E (#|Δ| + S n)) (E (#|Δ| + 0)) hv hΓ'
                  (sat_ass_ext g v [d] _ _ (fun i => ltac:(destruct i; reflexivity)) h2).
    assert (hd'' : sat_ctx g v (fun n => E (#|Δ| + n)) (Γ ,, d)).
    { refine (sat_ctx_ext _ _ _ _ _ hd'). intros [|n]; reflexivity. }
    rw app_context_assoc. exact (h v E hv hd'' h1).
  Qed.

  Lemma pabsT_atom Γ t : (forall Δ d T s t0, t <> it_mkLambda_or_LetIn (Δ ++ [d]) T s t0) ->
    PabsT0 Γ t -> PabsT Γ t.
  Proof.
    intros hn h Δ T s t0 et. destruct Δ as [|d Δ _] using rev_ind; [cbn in et; subst t; exact (h, ctxsat_nil Γ)|].
    exfalso. exact (hn _ _ _ _ _ et).
  Qed.

  Lemma not_it_mkLambda_or_LetIn_snoc t Δ d T s t0 : isLambda t = false -> (forall na sB b B t1 T1, t <> tLetIn na sB b B t1 T1) ->
    t <> it_mkLambda_or_LetIn (Δ ++ [d]) T s t0.
  Proof.
    intros hl hlet et. destruct (it_mkLambda_or_LetIn_snoc_inv Δ d T s t0) as [[_ e]|[b [_ e]]];
      rw e in et; subst t; [discriminate hl|exact (hlet _ _ _ _ _ _ eq_refl)].
  Qed.

  Lemma pabsT_lambda Γ na sA sB A B b : PabsT0 Γ (tLambda na sA sB A B b) -> PabsT (Γ ,, vass na sA A) b ->
    PabsT Γ (tLambda na sA sB A B b).
  Proof.
    intros h hb Δ T s t0 et. destruct Δ as [|d Δ _] using rev_ind; [cbn in et; rw -et; exact (h, ctxsat_nil Γ)|].
    destruct (it_mkLambda_or_LetIn_snoc_inv Δ d T s t0) as [[hd e]|[b' [hd e]]]; rw e in et; [|discriminate et].
    injection et as en es esB eA eB eb.
    have -> : d = vass na sA A by (destruct d; cbn in *; subst; reflexivity).
    destruct (hb Δ T s t0 eb) as [h1 h2]. rw app_context_assoc. split; [exact h1|].
    refine (ctxsat_snoc _ _ _ _ h2). constructor. intros v γ a _ hγ [_ ha]. exact (sat_ctx_vass _ _ _ _ _ _ _ hγ ha).
  Qed.

  Lemma pabsT_letin Γ na s b B t T : Pty Γ b B -> PabsT0 Γ (tLetIn na s b B t T) -> PabsT (Γ ,, vdef na s b B) t ->
    PabsT Γ (tLetIn na s b B t T).
  Proof.
    intros hb h ht Δ T' s' t0 et. destruct Δ as [|d Δ _] using rev_ind; [cbn in et; rw -et; exact (h, ctxsat_nil Γ)|].
    destruct (it_mkLambda_or_LetIn_snoc_inv Δ d T' s' t0) as [[hd e]|[b' [hd e]]]; rw e in et; [discriminate et|].
    injection et as en es eb eB et' eT.
    have -> : d = vdef na s b B by (destruct d; cbn in *; subst; reflexivity).
    destruct (ht Δ T' s' t0 et') as [h1 h2]. rw app_context_assoc. split; [exact h1|].
    refine (ctxsat_snoc _ _ _ _ h2). destruct hb as [_ hb]. destruct (box2_fst hb) as [hb'].
    constructor. intros v γ a hv hγ [_ ha]. cbn in ha.
    split; [exact hγ|split; [|exact ha]].
    exact (transpS (fun x => x ∈ _) (sym ha) (hb' v γ hv hγ)).
  Qed.

  (** *** Matches and blocks of fixpoints *)

  (** A match: both sides take the branch of the scrutinee's constructor,
      whose environment satisfies the branch's context. *)
  Lemma pabs_case Γ ci p c brs indices ps mdecl idecl :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Pty Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) -> PabsT0 Γ c ->
    All (PabsT0 Γ) p.(pparams) ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    (forall k cdecl br, nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error brs k = Some br ->
       PabsT0 (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).1) br.(bbody)) ->
    PabsT0 Γ (tCase ci p c brs).
  Proof.
    intros predctx ptm hd [_ [hc _]] [hpc] hpars hsc hbt hbrs.
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hsub].
    pabs_intro.
    destruct (abs_atom _ _ _ _ _ _ _ _ hcs e eq_refl ltac:(discriminate)) as [hp htag].
    destruct body; try discriminate htag. cbn [FixShape.abstract] in e. obinds e.
    injection e as eci ep ec ebrs. subst indn c brs.
    have hpl : pparams p = l by rw -ep.
    have hpsort : psort p0 = psort p by rw -ep.
    have hpu : puinst p0 = puinst p by rw -ep.
    rw !interp_tCase hpsort.
    destruct (Sort.is_propositional (psort p)) eqn:hps; [reflexivity|].
    rw -hpl in eo.
    have epv := pabs_list _ _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs hpars eo ha hsat.
    have ecv := hpc v hv nloc nfix nih call BaseRel n1 hh hcs k body Eo Ea eo2 ha hsat.
    refine (trans _ (case_val_args g v Eo _ _ brs0 _ _ _ _ epv ecv)).
    (* the scrutinee is a constructor's value *)
    pose proof (hc v Ea hv hsat) as hcm. cbn [interp] in hcm. rw map_app in hcm.
    pose proof (fstS (sndS (hind_sub _ _ _ _ v _ _ hd (allowed_informative _ _ allowed_elim) hv hcm))) as hcm'.
    apply ind_sem_elim in hcm'; [|rw length_map; exact hpp].
    destruct hcm' as [kk [bs [hcv hfit]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) kk) as [cdecl|] eqn:hk; [|destruct hfit].
    destruct hfit as [hbl [hbs _]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br [hbr [heq [hwfl _]]]].
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    destruct (All2_nth_error_Some_r _ _ (map_option_out_map_inv _ _ _ eo3) hbr) as [br0 [hbr0 ebr]].
    destruct (FixShape.abstract _ _ _ _ _ _ (bbody br0)) as [b'|] eqn:eb; cbn in ebr; [|discriminate].
    injection ebr as ebr.
    have hbc : bcontext br = bcontext br0 by rw -ebr.
    have hbb : bbody br = b' by rw -ebr.
    have hpf := case_params_fit Γ _ mdecl idecl p indices v Ea hd ind_inst hpp hv hsat.
    have hpvl : #|map (interp g v Ea) (pparams p)| = context_assumptions mdecl.(ind_params) by (rw length_map; lia).
    have hps' : Sort.is_propositional ps = false by (rw -sort_eq; exact hps).
    (* both sides take that branch *)
    refine (trans (case_select v Ea _ _ _ mdecl idecl kk cdecl _ bs
                     _ _ ps hd hk hbr hbcl hbl' hps' allowed_elim hcons hv hpvl hpf hbs hcv) _).
    have hcons0 := hcons. have hpf0 := hpf. have hbs0 := hbs. rw -hpu in hcons0 hpf0 hbs0.
    refine (sym (trans (case_select v Eo _ p0 _ mdecl idecl kk cdecl _ bs
                     _ _ ps hd hk hbr0 ltac:(rw -hbc; exact hbcl) hbl' hps' allowed_elim hcons0 hv hpvl hpf0 hbs0 hcv) _)).
    apply sym. rw hpu.
    destruct (hbrs kk cdecl _ hk hbr) as [hb].
    rw hbb. rw hbb in hb.
    refine (hb v hv nloc nfix nih call BaseRel n1 hh hcs (#|bcontext br0| + k) (bbody br0) _ _ eb _ _).
    - unfold branch_env. rw -hbc hbcl. apply (agree_ctx _ (fstS hh)); [reflexivity|exact ha].
    - exact (branch_env_sat v Ea Γ _ mdecl idecl _ _ kk cdecl s bs hd hk hsub heq hwfl hv hsat hbs).
  Qed.
  (** The values of a block's functions in their types satisfy the
      block's context. *)
  Lemma fix_mem_sat Γ mfix v γ l :
    All_local_env (lift_typing1 TPΓ) (Γ ,,, fix_context mfix) ->
    satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    #|l| = #|mfix| -> (forall k, k < #|mfix| -> nth k l ∅ ∈ nth k (fix_tys g v γ mfix) ∅) ->
    sat_ctx g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix ++ Γ).
  Proof.
    intros hw hv hγ hl hs.
    destruct (wfl_sat Γ (fix_context mfix) hw) as [h]. apply (h v _ hv).
    - refine (sat_ctx_ext v Γ γ _ _ hγ). intros i. unfold ctx_env. rw fix_context_length.
      destruct (Nat.ltb_spec (#|mfix| + i) #|mfix|); [lia|].
      now replace (#|mfix| + i - #|mfix|) with i by lia.
    - exact (sat_ass_fix_context v γ mfix l hl hs).
  Qed.

  (** A block of fixpoints: the types agree, and the bodies agree at
      values of the functions in their types, which satisfy the block's
      context; only those values matter for the solution. *)
  Lemma pabs_fix Γ mfix n :
    All_local_env (lift_typing1 TPΓ) (Γ ,,, fix_context mfix) ->
    All (fun d => PabsT0 Γ d.(dtype)) mfix ->
    All (fun d => PabsT0 (Γ ,,, fix_context mfix) d.(dbody)) mfix ->
    PabsT0 Γ (tFix mfix n).
  Proof.
    intros hw hty hbo. pabs_intro.
    destruct (abs_atom _ _ _ _ _ _ _ _ hcs e eq_refl ltac:(discriminate)) as [hp htag].
    destruct body; try discriminate htag. cbn [FixShape.abstract] in e. obinds e.
    injection e as emfix en. subst.
    have hall := map_option_out_map_inv _ _ _ eo.
    have hlen := All2_length hall.
    rw !interp_tFix -hlen.
    apply fix_val_ext_typed.
    - (* the types *)
      unfold fix_tys. rw -!(map_map dtype (interp g v _)). apply map_interp_All2.
      apply All2_map. clear eo hlen hw hbo hp htag.
      induction hall as [|d0 d ms ms' hd _ IH]; [constructor|].
      inversion hty as [|? ? [hd'] hty']; subst. constructor; [|exact (IH hty')].
      destruct (FixShape.abstract _ _ _ _ _ _ (dtype d0)) as [ty|] eqn:ety; cbn in hd; [|discriminate].
      destruct (FixShape.abstract _ _ _ _ _ _ (dbody d0)); cbn in hd; [|discriminate].
      injection hd as <-. constructor. exact (hd' v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea ety ha hsat).
    - (* the bodies *)
      intros l hl hin kk hk. apply (eqS_nat_elim _ _ _ hl). intros hl'.
      destruct (nth_error mfix kk) as [d|] eqn:hdk; [|exfalso; apply nth_error_None in hdk; lia].
      destruct (All2_nth_error_Some_r _ _ hall hdk) as [d0 [hd0k hd]].
      destruct (FixShape.abstract _ _ _ _ _ _ (dtype d0)); cbn in hd; [|discriminate].
      destruct (FixShape.abstract _ _ _ _ _ _ (dbody d0)) as [bo|] eqn:ebo; cbn in hd; [|discriminate].
      injection hd as <-.
      rw (nth_fix_bods v Ea mfix kk _ _ hdk) (nth_fix_bods v Eo mfix0 kk _ _ hd0k).
      destruct (All_nth_error _ _ _ _ _ hbo hdk) as [hb]. cbn [dbody] in hb |- *.
      rw hlen in ebo |- *.
      refine (hb v hv nloc nfix nih call BaseRel n1 hh hcs (#|mfix| + k) _ _ _ ebo _ _).
      + apply (agree_ctx _ (fstS hh)); [reflexivity|exact ha].
      + rw hlen in hl' hin. exact (fix_mem_sat Γ mfix v Ea l hw hv hsat hl' hin).
  Qed.

  Context (huniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m').
  Context (hfree : PrimitiveFree Σ).

  Lemma declared_projection_uniq p mdecl idecl cdecl pdecl mdecl' idecl' cdecl' pdecl' :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    declared_projection Σ p mdecl' idecl' cdecl' pdecl' ->
    mdecl = mdecl' /\ idecl = idecl' /\ cdecl = cdecl' /\ pdecl = pdecl'.
  Proof.
    intros [[[hm hi] hc] [hp _]] [[[hm' hi'] hc'] [hp' _]].
    have e := huniq _ _ _ hm hm'. subst mdecl'.
    rw hi in hi'. injection hi' as <-. rw hc in hc'. injection hc' as <-.
    rw hp in hp'. injection hp' as <-. now repeat split.
  Qed.

  Lemma compare_sort_prop u (s s' : sort) :
    eq_sort Σ  (subst_instance_sort u s) s' -> Sort.is_propositional s = Sort.is_propositional s'.
  Proof. intros h. rw -(is_propositional_subst_instance u s). exact (eq_sort_propositional _ _ _ h). Qed.



  (** ** Conversion and the membership of its left side

      [conv_Case] has no typing premise for its scrutinee, and the branch a
      match selects is only known for a scrutinee in the inductive's carrier.
      A conversion's induction hypothesis therefore also says that its left
      side inhabits the type the conversion is at. *)

  Definition Mem (Γ : context) (t T : term) : Type :=
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ t ∈ interp g v γ T).

  Definition Pcm (Γ : context)  (t u A : term) : Type :=
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ t ∈ interp g v γ A ∧ interp g v γ t ≡ interp g v γ u).

  Lemma pcm_mem {Γ  t u A} : Pcm Γ  t u A -> Mem Γ t A.
  Proof. intros [h]. constructor. intros v γ hv hγ. exact (fstS (h v γ hv hγ)). Qed.

  Lemma pcm_eq {Γ  t u A} : Pcm Γ  t u A -> Pcu Γ  t u A.
  Proof. intros [h]. constructor. intros v γ hv hγ. exact (sndS (h v γ hv hγ)). Qed.

  Lemma pcm_intro {Γ  t u A} : Mem Γ t A -> Pcu Γ  t u A -> Pcm Γ  t u A.
  Proof.
    intros [h1] [h2]. constructor. intros v γ hv hγ.
    split; [exact (h1 v γ hv hγ)|exact (h2 v γ hv hγ)].
  Qed.

  Lemma pcm_rhs {Γ  t u A} : Mem Γ u A -> Pcu Γ  t u A -> Pcm Γ  t u A.
  Proof.
    intros [h1] [h2]. constructor. intros v γ hv hγ. split; [|exact (h2 v γ hv hγ)].
    exact (transpS (fun x => x ∈ _) (sym (h2 v γ hv hγ)) (h1 v γ hv hγ)).
  Qed.

  Lemma proj_mem Γ p c u mdecl idecl cdecl pdecl args s :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
    #|args| = mdecl.(ind_npars) ->
    Mem Γ c (tInd p.(proj_ind) u args) ->
    Mem Γ (tProj p u args s c) (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
  Proof.
    intros hdp hu hs hl [hc]. destruct (proj_shape _ _ _ _ _ hdp) as [hcs [hk hps]].
    pose proof hdp as [[hd _] _].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    constructor. intros v γ hv hγ.
    set (x := interp g v γ c). set (vals := map (interp g v γ) args).
    have hinf : ind_informative idecl by (left; rw hcs; discriminate).
    destruct (hind_sub _ _ _ _ v _ x hd hinf hv (hc v γ hv hγ)) as [[_ hp] [hx _]].
    have hvl : #|vals| = mdecl.(ind_npars) by (unfold vals; rw length_map; exact hl).
    assert (hx' : x ∈ ind_sem g mdecl idecl u v (vals ++ [])) by (rw app_nil_r; exact hx).
    destruct (ind_sem_elim g mdecl idecl u v vals [] x hvl hx') as [k [bs [ex hfit]]].
    unfold ctor_fits in hfit. rw hcs in hfit.
    destruct k as [|k]; [|destruct k; destruct hfit]. cbn in hfit. destruct hfit as [hbl [hbs _]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    rw firstn_all2 in hp; [rw ?length_map; lia|].
    set (E := ctx_env #|c :: List.rev args| (map (interp g v γ) (c :: List.rev args)) γ).
    assert (hE0 : E 0 ≡ ctor_val idecl 0 bs) by exact ex.
    assert (hEp : forall i, i < #|vals| -> E (S i) ≡ nth i (List.rev vals) ∅).
    { intros i hi. unfold E, ctx_env. cbn [length]. rw List.length_rev.
      rw (proj2 (Nat.ltb_lt _ _) (ltac:(unfold vals in hi; rw length_map in hi; lia) : S i < S #|args|)).
      cbn. unfold vals. rw -map_rev. rw (nth_indep _ _ (interp g v γ (tRel 0))); [rw length_map List.length_rev; unfold vals in hi; rw length_map in hi; lia|].
      rw map_nth. reflexivity. }
    destruct (proj_field p mdecl idecl cdecl pdecl u v vals bs E hdp hu hv ltac:(lia) hp hbl' hbs hE0 hEp) as [hmem hprop].
    refine (transpS (fun X => _ ∈ X) (sym (interp_subst_list g v _ _ γ)) _). fold E.
    cbn [interp]. destruct (Sort.is_propositional s) eqn:es.
    - rw -(compare_sort_prop _ _ _ hs) in es.
      exact (transpS (fun y => y ∈ _) (hprop es) hmem).
    - rw -(compare_sort_prop _ _ _ hs) in es.
      have hrel : Sort.is_propositional idecl.(ind_sort) = false.
      { destruct (Sort.is_propositional idecl.(ind_sort)) eqn:hip; [|reflexivity]. now rw (hps eq_refl) in es. }
      refine (transpS (fun y => y ∈ _) (sym _) hmem).
      refine (trans (fequal (fun y => dnth (proj_arg p) (psnd y)) ex) _).
      apply proj_dnth; [exact hrel|lia].
  Qed.

  Abbreviation CPΓ := (fun Δ t u A => (convSpec0 typing Σ Δ  t u A × Pcm Δ  t u A)%type).

  Lemma conv_ctx_inst_left {R : context -> term -> term -> term -> Type}
      {Q : context -> term -> term -> Type} {Γ args args' T} :
    conv_ctx_inst R Γ args args' T -> (forall t u A, R Γ t u A -> Q Γ t A) -> ctx_inst Q Γ args T.
  Proof.
    induction 1 as [|na s t i i' inst inst' Δ r _ IH|na s b t inst inst' Δ _ IH]; intros h.
    - constructor.
    - constructor; [exact (h _ _ _ r)|exact (IH h)].
    - constructor. exact (IH h).
  Qed.

  Lemma mem_tsat Γ args T :
    ctx_inst (fun Δ t A => Mem Δ t A) Γ args T ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v T γ (map (interp g v γ) args)).
  Proof.
    intros h. constructor. intros v γ hv hγ.
    apply (ctx_inst_tsat g v (fun γ => sat_ctx g v γ Γ) Γ args T); [|exact hγ].
    eapply ctx_inst_impl; [exact h|]. intros t U [hs]. constructor.
    intros γ' hγ'. exact (hs v γ' hv hγ').
  Qed.

  Lemma conv_ctx_inst_sem Γ args args' T :
    conv_ctx_inst CPΓ Γ args args' T ->
    (#|args| = context_assumptions T) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v T γ (map (interp g v γ) args)) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           map (interp g v γ) args ≡ map (interp g v γ) args').
  Proof.
    intros h.
    have hl := @conv_ctx_inst_left _ (fun Δ t A => Mem Δ t A) _ _ _ _ h (fun t u A r => pcm_mem r.2).
    split; [exact (ctx_inst_length hl)|split; [exact (mem_tsat _ _ _ hl)|]].
    apply (conv_ctx_inst_eq _ _ _ T). eapply conv_ctx_inst_impl; [exact h|].
    intros t u A [r hr]. exact (r, pcm_eq hr).
  Qed.

  Lemma inst_agree_cmp v u u' :
    satisfies v (global_ext_constraints Σ) ->
    cmp_universe_instance (eq_universe Σ ) u u' -> inst_agree u u' v v.
  Proof. intros hv e. split; [reflexivity|]. exact (instance_val _ v u u' hv e). Qed.

  (** ** Congruence of a match *)

  Lemma case_val_cong v γ ci (p p' : predicate term) brs pv pv' cv cv' :
    inst_agree p.(puinst) p'.(puinst) v v -> pv ≡ pv' -> cv ≡ cv' ->
    case_val g v γ ci p brs pv cv ≡ case_val g v γ ci p' brs pv' cv'.
  Proof.
    intros hu hp hc.
    refine (transpS (fun x => case_val g v γ ci p brs pv cv ≡ case_val g v γ ci p' brs x cv') hp _).
    refine (transpS (fun x => case_val g v γ ci p brs pv cv ≡ case_val g v γ ci p' brs pv x) hc _).
    unfold case_val. apply fequal. apply mapi_eqS.
    induction brs as [|br brs IH]; constructor; [|exact IH].
    constructor. intros k. apply interp_ext. intros i. unfold ctx_env.
    destruct (i <? #|bcontext br|); [|reflexivity].
    apply (fequal (fun l => nth i l ∅)). destruct hg as [_ [_ [_ hb]]].
    exact (hb _ _ _ _ v v pv cv hu).
  Qed.

  Lemma all3_nth {A B C} {P : A -> B -> C -> Type} {l1 l2 l3 n x} :
    All3 P l1 l2 l3 -> nth_error l1 n = Some x ->
    ∑ y z, (nth_error l2 n = Some y) × (nth_error l3 n = Some z) × P x y z.
  Proof.
    induction 1 as [|a b c l1 l2 l3 h _ IH] in n |- *; destruct n; cbn; intros e; try discriminate.
    - injection e as <-. exact (b; (c; (eq_refl, (eq_refl, h)))).
    - exact (IH _ e).
  Qed.

  Lemma sat_ctx_same_shape v E Δ Δ' Γ :
    All2 same_shape Δ Δ' -> sat_ctx g v E (Δ ++ Γ) -> sat_ctx g v E (Δ' ++ Γ).
  Proof.
    induction 1 as [|d d' Δ Δ' [hb ht] _ IH] in E |- *; cbn; [intros h; exact h|].
    intros [h1 [h2 h3]]. split; [exact (IH _ h1)|]. rw -hb -ht. split; [exact h2|exact h3].
  Qed.

  Lemma same_shape_via Δ Δ' X :
    All2 same_shape Δ X -> All2 same_shape Δ' X -> All2 same_shape Δ Δ'.
  Proof.
    induction 1 as [|d x Δ X [hb ht] _ IH] in Δ' |- *; intros h.
    - inversion h. constructor.
    - inversion h as [|d' x' Δ'' X' [hb' ht'] h']. subst.
      constructor; [split; congruence|exact (IH _ h')].
  Qed.

  Lemma branch_ctx_same_shape ci mdecl idecl p br ptm k cdecl :
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ->
    All2 same_shape (case_branch_type ci mdecl idecl p br ptm k cdecl).1
      (inst_case_branch_context p br).
  Proof.
    intros heq. rw case_branch_type_fst.
    have hbl : #|forget_types br.(bcontext)| =
               #|inst_case_context p.(pparams) p.(puinst) (cstr_branch_context ci mdecl cdecl)|.
    { unfold forget_types. rw length_map inst_case_context_length. exact (All2_length heq). }
    have h1 := map2_set_binder_name_same_shape _ _ hbl.
    have h2 := same_shape_inst_case_context p.(pparams) p.(puinst) _ _ (eq_upto_names_same_shape _ _ heq).
    apply All2_rev in h1, h2. rw !List.rev_involutive in h1 h2.
    exact (same_shape_via _ _ _ h1 h2).
  Qed.

  Lemma case_cong Γ  ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    eq_sort Σ  ps ps' ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p' ps' mdecl idecl indices' (case_predicate_context ci.(ci_ind) mdecl idecl p') ->
    conv_predicate CPΓ (eq_universe Σ ) Γ p p'
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ps ->
    Pcm Γ  c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    conv_branches CPΓ Γ p brs brs' typs ->
    Pcu Γ  (tCase ci p c brs) (tCase ci p' c' brs') (case_type predctx p indices c).
  Proof.
    intros predctx ptm hd eps hsc hbt hsc' [hpars [hu _]] [hc] hbrs.
    destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                     not_cofinite no_eta indices_eq sort_eq].
    destruct hsc' as [_ wf_pred' _ _ _ _ _ _ _ _ _ sort_eq'].
    destruct hbt as [wf_brs brs_ty].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
    have hpp' : #|p'.(pparams)| = mdecl.(ind_npars) by apply wf_pred'.
    destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
    destruct (conv_ctx_inst_sem _ _ _ _ hpars) as [_ [_ [hpe]]].
    constructor. intros v γ hv hγ. rw !interp_tCase sort_eq sort_eq'.
    rw -(eq_sort_propositional _ _ _ eps).
    destruct (Sort.is_propositional ps) eqn:hps; [reflexivity|].
    set (pv := map (interp g v γ) (pparams p)).
    set (cv := interp g v γ c).
    assert (hpv : pv ≡ map (interp g v γ) (pparams p')).
    { have e1 : firstn mdecl.(ind_npars) (map (interp g v γ) (pparams p ++ pindices p)) = pv.
      { unfold pv. rw map_app firstn_app_left; [len; lia|reflexivity]. }
      have e2 : firstn mdecl.(ind_npars) (map (interp g v γ) (pparams p' ++ pindices p')) =
                map (interp g v γ) (pparams p').
      { rw map_app firstn_app_left; [len; lia|reflexivity]. }
      rw -e1 -e2. exact (fequal (firstn _) (hpe v γ hv hγ)). }
    destruct (hc v γ hv hγ) as [hcm hce].
    refine (trans _ (case_val_cong v γ ci p p' brs' pv _ cv _
                       (inst_agree_cmp v _ _ hv (unbox hu)) hpv hce)).
    cbn [interp] in hcm. rw map_app in hcm.
    pose proof (fstS (sndS (hind_sub _ _ _ _ v _ cv hd (allowed_informative _ _ allowed_elim) hv hcm))) as hcm'.
    apply ind_sem_elim in hcm'; [|unfold pv; rw length_map; exact hpp].
    destruct hcm' as [k [bs [hcv hfit]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
      [|destruct hfit].
    destruct hfit as [hbl [hbs _]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br [hbr [heq [hwfl _]]]].
    destruct (all3_nth hbrs hbr) as [br' [ty [hbr' [_ [heq' [_ [hb]]]]]]].
    have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
      by (rw (All2_length heq); apply cstr_branch_context_length).
    have hbcl' : #|br'.(bcontext)| = #|cdecl.(cstr_args)| by (rw -(All2_length heq'); exact hbcl).
    have hpf := case_params_fit Γ _ mdecl idecl p indices v γ hd ind_inst hpp hv hγ.
    have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
    refine (trans (case_select v γ ci p brs mdecl idecl k cdecl br bs pv cv ps hd hk hbr hbcl hbl'
                     hps allowed_elim hcons hv hpvl hpf hbs hcv) _).
    refine (trans _ (sym (case_select v γ ci p brs' mdecl idecl k cdecl br' bs pv cv ps hd hk hbr'
                            hbcl' hbl' hps allowed_elim hcons hv hpvl hpf hbs hcv))).
    set (E := branch_env v mdecl cdecl (puinst p) pv bs γ).
    have hsatE := branch_env_sat v γ Γ ci mdecl idecl p br k cdecl s bs hd hk hcs heq hwfl hv hγ hbs.
    have hsat := sat_ctx_same_shape v E _ _ Γ (branch_ctx_same_shape _ _ _ p br _ k cdecl heq) hsatE.
    exact (sndS (hb v E hv hsat)).
  Qed.

  (** ** Record η *)

  Lemma list_eqS_nth (l l' : list ZFSet) :
    #|l| = #|l'| -> (forall i, i < #|l| -> nth i l ∅ ≡ nth i l' ∅) -> l ≡ l'.
  Proof.
    induction l as [|a l IH] in l' |- *; destruct l' as [|a' l']; cbn; intros hl h; try lia; [reflexivity|].
    refine (fequal2 (fun x y => x :: y) (h 0 ltac:(lia)) (IH l' ltac:(lia) _)).
    intros i hi. exact (h (S i) ltac:(lia)).
  Qed.

  Lemma nth_mapi_rec_eq {A} (f : nat -> A -> ZFSet) (l : list A) n i a :
    nth_error l i = Some a -> nth i (mapi_rec f l n) ∅ = f (n + i) a.
  Proof.
    induction l as [|b l IH] in n, i |- *; [destruct i; discriminate|].
    destruct i as [|i]; cbn; intros h.
    - injection h as ->. now rw Nat.add_0_r.
    - rw (IH (S n) i h). f_equal. lia.
  Qed.

  (** The η-expansion of a value of a record is that value. *)
  Lemma eta_val ind mdecl idecl cdecl univ args t v γ :
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    satisfies v (global_ext_constraints Σ) ->
    interp g v γ t ∈ interp g v γ (tInd ind univ args) ->
    interp g v γ (record_eta ind mdecl idecl cdecl univ args t) ≡ interp g v γ t.
  Proof.
    intros [hd hk] he hv ht.
    assert (hc : ind_ctors idecl = [cdecl] /\ ind_indices idecl = [] /\
                 #|ind_projs idecl| = context_assumptions cdecl.(cstr_args)).
    { revert he hk. unfold eta_record.
      destruct (ind_ctors idecl) as [|c0 [|c1 cs]]; cbn; try (intros he; discriminate he).
      destruct (ind_indices idecl); [|intros he; discriminate he].
      intros he hk. injection hk as <-. split; [reflexivity|]. split; [reflexivity|]. now apply Nat.eqb_eq. }
    destruct hc as [hc [hidx hpl]].
    have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
    destruct (ctor_closed hcl hk) as [_ [_ hil]]. rw hidx in hil. cbn in hil.
    set (x := interp g v γ t). set (vals := map (interp g v γ) args).
    have hinf : ind_informative idecl by (left; rw hc; discriminate).
    assert (ht' : x ∈ g.(g_ind) ind univ v vals) by exact ht.
    destruct (hind_sub _ _ _ _ v _ x hd hinf hv ht') as [[hle _] [hx hpo]].
    destruct (Nat.leb_spec mdecl.(ind_npars) #|vals|) as [hle'|]; [|destruct hle].
    have hfl : #|firstn mdecl.(ind_npars) vals| = mdecl.(ind_npars) by (rw length_firstn; lia).
    assert (hx' : x ∈ ind_sem g mdecl idecl univ v (firstn mdecl.(ind_npars) vals ++ skipn mdecl.(ind_npars) vals))
      by (rw firstn_skipn; exact hx).
    destruct (ind_sem_elim g mdecl idecl univ v _ _ x hfl hx') as [k [bs [ex hfit]]].
    unfold ctor_fits in hfit. rw hc in hfit.
    destruct k as [|k]; [|destruct k; destruct hfit]. cbn in hfit. destruct hfit as [hbl [_ hiv]].
    apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
    destruct (cstr_indices cdecl) eqn:hci; [|discriminate hil].
    unfold cindices in hiv. rw hci in hiv. cbn in hiv.
    have hvl := fequal (@length ZFSet) hiv. cbn in hvl. rw length_skipn in hvl.
    apply (eqS_nat_elim _ _ _ hvl). intros hvl'.
    have hnv : #|vals| = mdecl.(ind_npars) by lia.
    unfold record_eta. cbn [interp]. rw map_app.
    refine (trans (hctor _ 0 _ _ univ v _ hd) _). unfold ctor_sem.
    rw skipn_all_app_eq; [unfold vals in hnv; rw length_map in hnv; rw length_map; exact (eq_sym hnv)|].
    refine (trans _ (sym ex)).
    unfold ctor_val. destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip; [reflexivity|].
    apply fequal, fequal. unfold record_projections. rw map_mapi.
    apply list_eqS_nth.
    { rw mapi_length. lia. }
    intros i hi. rw mapi_length in hi.
    destruct (nth_error (ind_projs idecl) i) as [pdecl|] eqn:hpi; [|apply nth_error_None in hpi; lia].
    unfold mapi. rw (nth_mapi_rec_eq _ _ 0 i pdecl hpi). cbn [interp].
    rw is_propositional_subst_instance.
    assert (hdx : dnth i (psnd x) ≡ nth i bs ∅).
    { refine (trans (fequal (fun y => dnth i (psnd y)) ex) _). apply proj_dnth; [exact hip|lia]. }
    destruct (Sort.is_propositional (proj_sort pdecl)) eqn:hps.
    - unfold projs_ok in hpo. rw hip in hpo. exact (trans (sym (hpo i pdecl hpi hps)) hdx).
    - exact hdx.
  Qed.

  Lemma eta_record_eq Γ  ind mdecl idecl cdecl univ args t u :
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    Mem Γ t (tInd ind univ args) -> Mem Γ u (tInd ind univ args) ->
    Pcm Γ  (record_eta ind mdecl idecl cdecl univ args t) (record_eta ind mdecl idecl cdecl univ args u)
      (tInd ind univ args) ->
    Pcu Γ  t u (tInd ind univ args).
  Proof.
    intros hdc he [ht] [hu] [he'].
    constructor. intros v γ hv hγ.
    refine (trans (sym (eta_val _ _ _ _ _ _ _ v γ hdc he hv (ht v γ hv hγ))) _).
    refine (trans (sndS (he' v γ hv hγ)) _).
    exact (eta_val _ _ _ _ _ _ _ v γ hdc he hv (hu v γ hv hγ)).
  Qed.

  (** ** The premises of the soundness induction

      The induction proves [PtyX]; the lemmas on matches, blocks of fixpoints
      and telescopes take the premises with [Pty] only. *)

  Lemma tpx_tp {Δ t T} : TPX Δ t T -> TPΓ Δ t T.
  Proof. intros [h [hp _]]. exact (h, hp). Qed.

  Lemma ptyx_pabs0 {Γ t T} : PtyX Γ t T -> PabsT0 Γ t.
  Proof. intros [_ [h _]]. exact (h [] (tRel 0) Sort.sProp t eq_refl).1. Qed.

  Lemma wfl_tp {Γ} : All_local_env (lift_typing1 TPX) Γ -> All_local_env (lift_typing1 TPΓ) Γ.
  Proof.
    intros h. eapply All_local_env_impl; [exact h|]. intros Δ j hj.
    eapply lift_typing_impl; [exact hj|]. intros t T. exact tpx_tp.
  Qed.

  Lemma ctx_inst_tp {Γ args Δ} : ctx_inst TPX Γ args Δ -> ctx_inst TPΓ Γ args Δ.
  Proof. intros h. exact (ctx_inst_impl _ _ _ _ _ h (fun t T => tpx_tp)). Qed.

  Lemma ctx_inst_pabs {Γ args Δ} : ctx_inst TPX Γ args Δ -> All (PabsT0 Γ) args.
  Proof.
    induction 1 as [|na s t i inst Δ hi _ IH|na s b t inst Δ _ IH]; [constructor| |exact IH].
    constructor; [exact (ptyx_pabs0 hi.2)|exact IH].
  Qed.

  Lemma sc_tp {Γ ci p ps mdecl idecl indices predctx} :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPX) Δ) (fun _ => TPX)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl indices predctx.
  Proof.
    intros [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
            not_cofinite no_eta indices_eq sort_eq].
    constructor; try assumption; [exact (wfl_tp wf_pctx)|exact (ctx_inst_tp ind_inst)].
  Qed.

  Lemma sc_pabs {Γ ci p ps mdecl idecl indices predctx} :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPX) Δ) (fun _ => TPX)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    All (PabsT0 Γ) p.(pparams).
  Proof. intros [_ _ _ _ _ _ _ ind_inst _ _ _ _]. exact (fst (All_app (ctx_inst_pabs ind_inst))). Qed.

  Lemma bt_tp {Γ ci p ps mdecl idecl ptm brs} :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPX) Δ) (fun _ => TPX)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
      Σ Γ ci p ps mdecl idecl ptm brs.
  Proof.
    intros [wf_brs brs_ty]. constructor; [exact wf_brs|].
    eapply All2i_impl; [exact brs_ty|]. intros k cdecl br [heq h]. cbn zeta in h |- *.
    destruct h as [hw [hb hty]]. exact (heq, (wfl_tp hw, (tpx_tp hb, tpx_tp hty))).
  Qed.

  Lemma bt_pabs {Γ ci p ps mdecl idecl ptm brs} :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPX) Δ) (fun _ => TPX)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    forall k cdecl br, nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error brs k = Some br ->
      PabsT0 (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).1) br.(bbody).
  Proof.
    intros [_ brs_ty] k cdecl br hk hbr.
    destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br' [hbr' [_ [_ [hb _]]]]].
    rw hbr in hbr'. injection hbr' as <-. exact (ptyx_pabs0 hb.2).
  Qed.

  Lemma def_types_tp {Γ mfix} :
    All (on_def_type (lift_typing1 TPX) Γ) mfix -> All (on_def_type (lift_typing1 TPΓ) Γ) mfix.
  Proof.
    intros h. eapply All_impl; [exact h|]. intros d hd.
    eapply lift_typing_impl; [exact hd|]. intros t T. exact tpx_tp.
  Qed.

  Lemma def_bodies_tp {Γ mfix} :
    All (on_def_body (lift_typing1 TPX) (fix_context mfix) Γ) mfix ->
    All (on_def_body (lift_typing1 TPΓ) (fix_context mfix) Γ) mfix.
  Proof.
    intros h. eapply All_impl; [exact h|]. intros d hd.
    eapply lift_typing_impl; [exact hd|]. intros t T. exact tpx_tp.
  Qed.

  Lemma def_types_pabs {Γ mfix} :
    All (on_def_type (lift_typing1 TPX) Γ) mfix -> All (fun d => PabsT0 Γ d.(dtype)) mfix.
  Proof. intros h. eapply All_impl; [exact h|]. intros d hd. exact (ptyx_pabs0 hd.2.π2.1.2). Qed.

  Lemma def_bodies_pabs {Γ mfix} :
    All (on_def_body (lift_typing1 TPX) (fix_context mfix) Γ) mfix ->
    All (fun d => PabsT0 (Γ ,,, fix_context mfix) d.(dbody)) mfix.
  Proof. intros h. eapply All_impl; [exact h|]. intros d hd. exact (ptyx_pabs0 hd.1.2). Qed.

  (** A rule whose conclusion is not an abstraction or an application. *)
  Lemma pabsT_of_atom Γ t : isLambda t = false -> (forall na sB b B t1 T1, t <> tLetIn na sB b B t1 T1) ->
    PabsT0 Γ t -> PabsT Γ t.
  Proof.
    intros hl hlet. apply pabsT_atom. intros Δ d T s t0.
    exact (not_it_mkLambda_or_LetIn_snoc t Δ d T s t0 hl hlet).
  Qed.

  Lemma ptyx_intro Γ t T : Pty Γ t T -> PabsT Γ t -> PArgs Γ t -> PHd Γ t T -> PtyX Γ t T.
  Proof. intros hp ha hr hh. exact (hp, (ha, (hr, hh))). Qed.

  Lemma ptyx_atom Γ t T : isLambda t = false -> (forall na sB b B t1 T1, t <> tLetIn na sB b B t1 T1) ->
    isApp t = false -> Pty Γ t T -> PabsT0 Γ t -> PtyX Γ t T.
  Proof. intros hl hlet ha hp h. exact (hp, (pabsT_of_atom Γ t hl hlet h, (pargs_noapp Γ t ha, phd_noapp Γ t T ha))). Qed.

  Ltac ptyx_atom_tac := apply ptyx_atom; [reflexivity|intros ? ? ? ? ? ? ?; discriminate|reflexivity| |].

  (** ** The arity lift *)

  (** The lift along an arity denotes its body (TO_REVIEW note 112).  The
      raised arity recomputes its codomain sorts, never to a propositional
      one, so the arity is included in the raised one as soon as none of its
      stored codomain sorts is propositional, which is the side condition
      [arity_relevant] of [type_UpA].  The codomains fit the levels of both
      products by [headok], whatever the order of the two levels. *)
  Lemma arity_up_sort_nonprop B s' : Sort.is_propositional (arity_up_sort B s') = false.
  Proof.
    induction B; cbn [arity_up_sort]; try (destruct s'; reflexivity).
    rw sort_of_product_propositional. exact IHB2.
  Qed.

  Lemma interp_up_at v γ X s' t : interp g v γ (up_at X s' t) = interp g v γ t.
  Proof. destruct X; reflexivity. Qed.

  Lemma arity_up_incl v s s' : satisfies v (global_ext_constraints Σ) ->
    leq_sort (global_ext_constraints Σ) s s' ->
    forall B γ, arity_relevant B -> arity_concl B = Some s ->
      headok g v γ B -> headok g v γ (arity_up B s') ->
      interp g v γ B ⊂ interp g v γ (arity_up B s').
  Proof.
    intros hv hle. induction B; intros γ hrel hc hB hU; cbn [arity_relevant] in hrel; try discriminate hrel.
    - cbn [arity_concl] in hc. injection hc as ->. cbn [arity_up interp].
      intros X hX. exact (interp_sort_leq _ v _ _ X hv hle hX).
    - cbn [arity_concl] in hc. apply andb_prop in hrel as [hs hrel]. apply negb_true_iff in hs.
      cbn [arity_up] in hU |- *. cbn [headok] in hB, hU. cbn [interp].
      rw hs (arity_up_sort_nonprop B2 s').
      apply setPi_incl.
      + intros a ha. exact (IHB2 _ hrel hc (sndS (sndS hB a ha)) (sndS (sndS hU a ha))).
      + intros a ha. exact (product_cod_incl v _ _ _ hs (fstS (sndS hB a ha))).
      + intros a ha. exact (product_cod_incl v _ _ _ (arity_up_sort_nonprop B2 s') (fstS (sndS hU a ha))).
  Qed.

  (** The parameters of a typed occurrence fit the block's telescope, as
      in [ind_mem]. *)
  Lemma ind_pars_fit ind u args mdecl idecl v γ :
    declared_inductive Σ ind mdecl idecl ->
    #|args| = context_assumptions (List.rev (ind_telescope mdecl idecl u)) ->
    tsat g v (List.rev (ind_telescope mdecl idecl u)) γ (map (interp g v γ) args) ->
    pars_fit g mdecl (subst_instance_valuation u v) (map (interp g v γ) args).
  Proof.
    intros hd hlen hs. have hcl := hclosed _ _ _ hd.
    set (av := map (interp g v γ) args) in *.
    destruct (ind_telescope_split v u mdecl idecl γ av (ic_npars _ _ _ hcl) hs) as [hp _].
    have hlen' : mdecl.(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen (ic_npars _ _ _ hcl).
      unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
      rw context_assumptions_app. lia. }
    split; [|exact (params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hp)].
    destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia].
  Qed.


  (** ** The commutation of a lift with a variance block (note 118)

      The model reading of the rule [conv_up_Ind] planned in note 118:
      a lift is the identity, so the rule says that two instances of
      a block which agree outside its irrelevant positions denote the
      same set at the same arguments.  The hypothesis [hvar] is the
      field [em_var] of the environment models. *)

  Context (hvar : forall ind mdecl idecl vr u u' v args, declared_inductive Σ ind mdecl idecl ->
       mdecl.(ind_variance) = Some vr ->
       consistent_instance_ext Σ mdecl.(ind_universes) u ->
       consistent_instance_ext Σ mdecl.(ind_universes) u' ->
       satisfies v (global_ext_constraints Σ) ->
       irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
       pars_fit g mdecl (subst_instance_valuation u v) args ->
       pars_fit g mdecl (subst_instance_valuation u' v) args ->
       g.(g_ind) ind u v args ≡ g.(g_ind) ind u' v args).


  Lemma irr_agree_cmp_variance v vr (u u' : Instance.t) :
    satisfies v (global_ext_constraints Σ) ->
    cmp_universe_instance_variance (eq_universe Σ) vr u u' ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v).
  Proof.
    intros hv h. split; [reflexivity|]. cbn.
    induction h as [|x y z vr0 u0 u0' hxyz h IH]; intros n hn.
    - now destruct n.
    - destruct n as [|n]; cbn.
      + unfold irrelevant_positions in hn. cbn in hn.
        destruct x; cbn in hxyz; [discriminate| |]; exact (hxyz v hv).
      + exact (IH n hn).
  Qed.

  Lemma up_ind_sem
    Γ i u u' args args' mdecl idecl vr s' :
    declared_inductive Σ i mdecl idecl ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) vr u u' ->
    #|args| = context_assumptions (List.rev (ind_telescope mdecl idecl u)) ->
    #|args'| = context_assumptions (List.rev (ind_telescope mdecl idecl u')) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      tsat g v (List.rev (ind_telescope mdecl idecl u)) γ (map (interp g v γ) args)) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      tsat g v (List.rev (ind_telescope mdecl idecl u')) γ (map (interp g v γ) args')) ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      map (interp g v γ) args ≡ map (interp g v γ) args') ->
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u idecl.(ind_sort)) s' ->
    Pcm Γ (tUp (subst_instance_sort u idecl.(ind_sort)) s' (tInd i u args)) (tInd i u' args') (tSort s').
  Proof.
    intros hd hvr hu hu' hc hl hl' [hs] [hs'] [he] hle.
    destruct (ind_mem Γ i u args mdecl idecl hd hu hl (box hs)) as [hm].
    constructor. intros v γ hv hγ. split.
    - cbn [interp]. exact (interp_sort_leq _ v _ s' _ hv hle (hm v γ hv hγ)).
    - cbn [interp].
      have hp := ind_pars_fit i u args mdecl idecl v γ hd hl (hs v γ hv hγ).
      have hp' := ind_pars_fit i u' args' mdecl idecl v γ hd hl' (hs' v γ hv hγ).
      have hp'' := transpS (fun l => pars_fit g mdecl (subst_instance_valuation u' v) l)
                     (sym (he v γ hv hγ)) hp'.
      refine (trans (hvar i mdecl idecl vr u u' v _ hd hvr hu hu' hv
                       (irr_agree_cmp_variance v vr u u' hv hc) hp hp'') _).
      exact (fequal (g.(g_ind) i u' v) (he v γ hv hγ)).
  Qed.

  Lemma up_shape_interp v γ args args' :
    All2 up_shape args args' -> map (interp g v γ) args ≡ map (interp g v γ) args'.
  Proof.
    induction 1 as [|a a' l l' hs _ IH]; cbn; [reflexivity|].
    refine (fequal2 (fun x y => x :: y) _ IH). destruct hs; reflexivity.
  Qed.

  (** ** Soundness *)

  Theorem model_sound :
    (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> PtyX Γ t T) ×
    (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Γ  t u A).
  Proof.
    apply (typing_convSpec0_ind Σ PtyX Pcm).
    - (* type_Rel *)
      intros Γ n decl _ hn. ptyx_atom_tac; [|exact (pabs_rel Γ n)]. split.
      + cbn. apply Nat.ltb_lt. now apply nth_error_Some_length in hn.
      + refine (box2 _ (fun _ _ _ _ => ttS)). intros v γ hv hγ.
        destruct (sat_ctx_nth g v Γ γ n decl hγ hn) as [h _]. cbn.
        exact (transpS (fun X => γ n ∈ X) (sym (interp_lift0 _ _ _ _ _)) h).
    - (* type_Sort *)
      intros Γ s _ _. ptyx_atom_tac; [|exact (pabs_sort Γ s)]. split; [reflexivity|]. refine (box2 _ (fun _ _ _ _ => ttS)). intros v γ _ _. cbn.
      unfold interp_sort. rw to_csort_super.
      destruct (Sort.to_csort v s); [apply prop_in_univ|apply prop_in_univ|].
      apply ZFuniv_hierarchy.
    - (* type_Prod *)
      intros Γ na A B s1 s2 hA _ XB. pose proof XB as [[hwB [hB hBk]] _].
      destruct (lift_sort hA) as [[_ XA] _]. pose proof XA as [[hwA [hA' hAk]] _].
      ptyx_atom_tac; [|exact (pabs_prod _ _ _ _ _ _ (ptyx_pabs0 XA) (ptyx_pabs0 XB))].
      assert (hext : forall v γ a, sat_ctx g v γ Γ -> a ∈ interp g v γ A ->
                       sat_ctx g v (scons a γ) (Γ ,, vass na s1 A)).
      { intros v γ a hγ ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
      split; [cbn; now rw hwA hwB|]. refine (box2 _ _); intros v γ hv hγ.
      + apply product_sorted.
        * exact (hA' v γ hv hγ).
        * intros a ha. exact (hB v (scons a γ) hv (hext v γ a hγ ha)).
      + split; [exact (hAk v γ hv hγ)|]. intros a ha.
        split; [exact (hB v _ hv (hext v γ a hγ ha))|exact (hBk v _ hv (hext v γ a hγ ha))].
    - (* type_Lambda *)
      intros Γ na A t B s1 s2 hA _ XB _ Xt. pose proof XB as [[hwB [hB]] _]. pose proof Xt as [[hwt [ht]] _].
      destruct (lift_sort hA) as [[_ XA] _]. pose proof XA as [[hwA [hA']] _].
      apply ptyx_intro; [|exact (pabsT_lambda _ _ _ _ _ _ _ (pabs_lambda _ _ _ _ _ _ _ (ptyx_pabs0 XA) (ptyx_pabs0 Xt)) Xt.2.1)
                         |apply pargs_noapp; reflexivity|apply phd_noapp; reflexivity].
      split; [cbn; now rw hwA hwB hwt|]. refine (box2 _ (fun _ _ _ _ => ttS)). intros v γ hv hγ. cbn.
      assert (hext : forall a, a ∈ interp g v γ A -> sat_ctx g v (scons a γ) (Γ ,, vass na s1 A)).
      { intros a ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
      destruct (Sort.is_propositional s2) eqn:hs2.
      + apply empty_in_propPi. intros a ha.
        pose proof (hB v _ hv (hext a ha)) as hBa.
        pose proof (ht v _ hv (hext a ha)) as hta.
        rw interp_tSort (interp_sort_prop v s2 hs2) in hBa.
        exact (transpS (fun X => X ∈ _) (in_prop_empty _ _ hBa hta) hta).
      + apply lam_in_pi.
        * intros a ha. apply lvl_product_cod; [exact hs2|]. exact (hB v _ hv (hext a ha)).
        * intros a ha. exact (ht v _ hv (hext a ha)).
    - (* type_LetIn *)
      intros Γ na b B t A s sA hb _ XA _ Xt. pose proof XA as [[hwA [hA]] _]. pose proof Xt as [[hwt [ht htk]] _].
      destruct (lift_sort hb) as [[_ [[hwB _] _]] [_ Xb]]. pose proof Xb as [[hwb [hb']] _].
      apply ptyx_intro; [|exact (pabsT_letin _ _ _ _ _ _ _ Xb.1 (pabs_letin _ _ _ _ _ _ _ Xb.1 (ptyx_pabs0 Xb) (ptyx_pabs0 Xt)) Xt.2.1)
                         |apply pargs_noapp; reflexivity|apply phd_noapp; reflexivity].
      assert (hext : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
                       sat_ctx g v (scons (interp g v γ b) γ) (Γ ,, vdef na s b B)).
      { intros v γ hv hγ. cbn. split; [exact hγ|split; [exact (hb' v γ hv hγ)|reflexivity]]. }
      split; [cbn; now rw hwb hwB hwt hwA|]. refine (box2 _ _); intros v γ hv hγ; cbn.
      + refine (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) _).
        exact (ht v _ hv (hext v γ hv hγ)).
      + exact (htk v _ hv (hext v γ hv hγ)).
    - (* type_App *)
      intros Γ t na A B sA sB u hA _ XB _ Xt _ Xu.
      pose proof XB as [[hwB [hB]] _]. pose proof Xt as [[hwt [ht htk]] _]. pose proof Xu as [[hwu [hu]] _].
      destruct (lift_sort hA) as [[_ [[hwA _] _]] _].
      apply ptyx_intro.
      2: { apply pabsT_of_atom; [reflexivity|intros ? ? ? ? ? ? ?; discriminate|].
           exact (pabs_app _ _ _ _ _ _ _ _ (ptyx_pabs0 Xt) Xt.2.2.1 (ptyx_pabs0 Xu) Xu.1). }
      2: exact (pargs_app _ _ _ _ _ _ _ _ Xt.2.2.1 Xu.1 (ptyx_pabs0 Xu)).
      2: { destruct Xt as [_ [_ [_ [hht]]]]. constructor. intros v γ hv hγ. cbn [spine_ok top_ok].
           split; [split; [exact (ht v γ hv hγ)|split; [exact (hu v γ hv hγ)|exact (fstS (hht v γ hv hγ))]]|].
           refine (transpS (fun X => X ∈ _) (sym (interp_subst0 _ _ _ _ _)) _).
           assert (hs : sat_ctx g v (scons (interp g v γ u) γ) (Γ ,, vass na sA A)).
           { cbn. split; [exact hγ|split; [exact (hu v γ hv hγ)|exact ttS]]. }
           pose proof (hB v _ hv hs) as e. cbn in e. exact e. }
      split; [cbn; now rw hwA hwB hwt hwu|]. refine (box2 _ (fun v γ hv hγ => htk v γ hv hγ)). intros v γ hv hγ. cbn.
      refine (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) _).
      pose proof (ht v γ hv hγ) as htv. pose proof (hu v γ hv hγ) as huv. cbn in htv.
      destruct (Sort.is_propositional sB).
      + exact (propPi_app _ _ _ _ htv huv).
      + exact (app_in_pi _ _ _ _ _ htv huv).
    - (* type_Const *)
      intros Γ cst u decl _ hd hu. ptyx_atom_tac; [|exact (pabs_const Γ cst u)]. split; [cbn; exact (declared_name_In _ _ _ hd)|].
      refine (box2 _ (fun _ _ _ _ => ttS)). intros v γ hv _. exact (hconst cst decl u v γ hd hu hv).
    - (* type_Ind *)
      intros Γ ind u args mdecl idecl _ hd hu hinst.
      ptyx_atom_tac; [exact (sound_tInd Γ ind u args mdecl idecl hd hu (ctx_inst_tp hinst))|].
      exact (pabs_ind _ _ _ _ (ctx_inst_pabs hinst)).
    - (* type_Construct *)
      intros Γ ind i u args mdecl idecl cdecl _ hd hu hinst.
      ptyx_atom_tac; [exact (sound_tConstruct Γ ind i u args mdecl idecl cdecl hd hu (ctx_inst_tp hinst))|].
      exact (pabs_construct _ _ _ _ _ (ctx_inst_pabs hinst)).
    - (* type_Case *)
      intros Γ ci p c brs indices ps mdecl idecl predctx ptm hd _ _ _ Xc hsc hbt _ [hct _].
      pose proof Xc as [[hwc hc] _].
      have hpars := sc_pabs hsc. have hbrs := bt_pabs hbt. apply sc_tp in hsc. apply bt_tp in hbt.
      ptyx_atom_tac; [|exact (pabs_case Γ ci p c brs indices ps mdecl idecl hd Xc.1 (ptyx_pabs0 Xc) hpars hsc hbt hbrs)].
      split.
      + have hwb := case_branches_wfm Γ ci mdecl idecl p ps brs hbt.
        destruct hsc as [_ _ _ _ _ _ _ ind_inst _ _ _ _].
        destruct (ctx_inst_sem _ _ _ ind_inst) as [hwi _].
        cbn. rw (declared_name_In _ _ _ (proj1 hd)) hwc.
        rw forallb_app in hwi. apply andb_prop in hwi. destruct hwi as [-> _]. now rw hwb.
      + exact (box2_of (case_mem Γ ci p c brs indices ps mdecl idecl hd (box2_fst hc) hsc hbt hct) (fun _ _ _ _ => ttS)).
    - (* type_Proj *)
      intros Γ p c u mdecl idecl cdecl pdecl args s hdp hu _ Xc hl _ _ _ hs.
      pose proof Xc as [[hwc hc] _].
      ptyx_atom_tac; [|exact (pabs_proj _ _ _ _ _ _ (ptyx_pabs0 Xc))].
      split.
      + cbn. rw (declared_name_In _ _ _ (proj1 (proj1 (proj1 hdp)))) hwc. reflexivity.
      + exact (box2_of (proj_mem Γ p c u mdecl idecl cdecl pdecl args s hdp hu hs hl (box2_fst hc)) (fun _ _ _ _ => ttS)).
    - (* type_Fix *)
      intros Γ mfix n decl hwf hgd hn hty hbod hwfl hwff hobs.
      have hpty := def_types_pabs hty. have hpbod := def_bodies_pabs hbod.
      apply wfl_tp in hwf, hwfl. apply def_types_tp in hty. apply def_bodies_tp in hbod.
      destruct (hfix Γ mfix (hwf, (hgd, (hty, (hbod, (hwff, hobs)))))) as [hfu].
      ptyx_atom_tac; [|exact (pabs_fix Γ mfix n hwfl hpty hpbod)].
      split.
      + cbn. apply All_forallb. eapply All_impl; [exact (All_mix hty hbod)|].
        intros d [ht hb]. apply andb_true_intro. split; [exact ht.2.π2.1.2.1|].
        have h := hb.1.2.1. rw app_context_length fix_context_length in h. exact h.
      + have hi := nth_error_Some_length hn.
        refine (box2 _ _); intros v γ hv hγ; destruct (hfu v γ hv hγ) as [l hu].
        * rw interp_tFix. refine (transpS (fun x => x ∈ _) (sym (fix_val_eq _ _ _ n _ hu hi)) _).
          rw -(nth_fix_tys v γ mfix n decl hn). exact (fstS (sndS (fstS hu) n hi)).
        * exists l. exact hu.
    - (* type_CoFix *)
      intros Γ mfix n decl hwf hgd hn hty hbod hwfl hwff. exfalso.
      apply wfl_tp in hwf. apply def_types_tp in hty. apply def_bodies_tp in hbod.
      exact (hcofix Γ mfix (hwf, (hgd, (hty, (hbod, hwff))))).
    - (* type_Prim *)
      intros. exfalso. match goal with h : primitive_constant _ _ = Some _ |- _ =>
        rw (primitive_free_constant _ _ hfree) in h; discriminate h end.
    - (* type_Conv *)
      intros Γ t A B s _ Xt _ _ _ [hAB]. pose proof Xt as [[hwt [ht htk]] _].
      apply ptyx_intro; [|exact Xt.2.1|exact Xt.2.2.1|].
      2: { destruct Xt as [_ [_ [_ [hht]]]]. constructor. intros v γ hv hγ.
           destruct (hht v γ hv hγ) as [h1 h2]. split; [exact h1|].
           destruct t; cbn in h2 |- *; try exact ttS.
           exact (transpS (fun X => X ∈ _) (sndS (hAB v γ hv hγ)) h2). }
      split; [exact hwt|].
      refine (box2 _ htk). intros v γ hv hγ.
      exact (transpS (fun X => _ ∈ X) (sndS (hAB v γ hv hγ)) (ht v γ hv hγ)).
    - (* type_Up *)
      intros Γ A s s' _ XA _ hle. ptyx_atom_tac; [|exact (pabs_up _ _ _ _ (ptyx_pabs0 XA))].
      destruct XA as [[hw [hA hk]] _]. split; [exact hw|].
      refine (box2 _ _); intros v γ hv hγ; [|exact (hk v γ hv hγ)].
      exact (interp_sort_leq _ v s s' _ hv hle (hA v γ hv hγ)).
    - (* type_Raise *)
      intros Γ t A s s' _ Xt _ _ _ _. exact Xt.
    - (* type_Lower *)
      intros Γ t A s s' _ Xt _ _ _ _. exact Xt.
    - (* type_UpA *)
      intros Γ na sA sB A B s s' sT sU f _ _ Xf _ XT hc hrel _ hle _ XU.
      ptyx_atom_tac; [|exact (pabs_upA _ _ _ _ (ptyx_pabs0 Xf))].
      destruct Xf as [[hwf [hf hfk]] _]. destruct XT as [[hwT [_ hTk]] _]. destruct XU as [[_ [_ hUk]] _].
      split; [exact (proj2 (andb_true_iff _ _) (conj hwT hwf))|].
      refine (box2 _ _); intros v γ hv hγ; [|exact (hfk v γ hv hγ)].
      exact (arity_up_incl v s s' hv hle (tProd na sA sB A B) γ hrel hc (hTk v γ hv hγ) (hUk v γ hv hγ)
               _ (hf v γ hv hγ)).
    - (* type_Nat *)
      intros Γ key value md view _ found.
      ptyx_atom_tac; [exact (sound_native Γ key value md view found)|apply pabs_native].
    - (* type_Str: a literal is interpreted as its expansion *)
      intros Γ n p e _ _ Xe _ _.
      ptyx_atom_tac; [|exact (pabs_str _ n p _ (ptyx_pabs0 Xe))].
      destruct Xe as [[hw [he _]] _]. split; [exact hw|].
      refine (box2 _ _); intros v γ hv hγ; [exact (he v γ hv hγ)|exact ttS].
    - (* conv_Trans *)
      intros Γ  t u w A _ _ [h1] _ [h2]. constructor. intros v γ hv hγ.
      destruct (h1 v γ hv hγ) as [m1 e1].
      split; [exact m1|exact (trans e1 (sndS (h2 v γ hv hγ)))].
    - (* conv_Sym *)
      intros Γ  t u A _ [h]. constructor. intros v γ hv hγ.
      destruct (h v γ hv hγ) as [m e].
      split; [exact (transpS (fun x => x ∈ _) e m)|exact (sym e)].
    - (* conv_Refl *)
      intros Γ  t A _ [[_ [h]] _]. constructor. intros v γ hv hγ.
      split; [exact (h v γ hv hγ)|reflexivity].
    - (* conv_Conv *)
      intros Γ  t u A B s _ [h] _ _ _ [hAB]. constructor. intros v γ hv hγ.
      destruct (h v γ hv hγ) as [m e].
      split; [exact (transpS (fun X => _ ∈ X) (sndS (hAB v γ hv hγ)) m)|exact e].
    - (* conv_Ind *)
      intros Γ  i u u' args args' mdecl idecl _ hd hu _ e hargs.
      destruct (conv_ctx_inst_sem _ _ _ _ hargs) as [hl [hs [he]]].
      apply pcm_intro; [exact (ind_mem Γ i u args mdecl idecl hd hu hl hs)|].
      constructor. intros v γ hv hγ. cbn [interp].
      destruct hg as [_ [hi _]].
      refine (trans (hi i u u' v v _ (inst_agree_cmp v u u' hv e)) _).
      exact (fequal (g.(g_ind) i u' v) (he v γ hv hγ)).
    - (* conv_Construct *)
      intros Γ  i k u u' args args' mdecl idecl cdecl _ hd hu _ e hargs.
      destruct (conv_ctx_inst_sem _ _ _ _ hargs) as [hl [hs [he]]].
      apply pcm_intro; [exact (ctor_mem Γ i k u args mdecl idecl cdecl hd hu hl hs)|].
      constructor. intros v γ hv hγ. cbn [interp].
      destruct hg as [_ [_ [hk _]]].
      refine (trans (hk i k u u' v v _ (inst_agree_cmp v u u' hv e)) _).
      exact (fequal (g.(g_ctor) i k u' v) (he v γ hv hγ)).
    - (* conv_Sort *)
      intros Γ  s s' _ _ _ e. apply pcm_rhs.
      + constructor. intros v γ _ _. cbn.
        unfold interp_sort. rw to_csort_super.
        destruct (Sort.to_csort v s'); [apply prop_in_univ|apply prop_in_univ|].
        apply ZFuniv_hierarchy.
      + constructor. intros v γ hv _. cbn.
        unfold interp_sort. now rw (to_csort_eq _ v s s' hv e).
    - (* conv_Const *)
      intros Γ  c decl u u' _ hd hu _ e. apply pcm_intro.
      + constructor. intros v γ hv _. exact (hconst c decl u v γ hd hu hv).
      + constructor. intros v γ hv _. cbn.
        apply hg. split; [reflexivity|]. exact (instance_val _ v u u' hv e).
    - (* conv_App *)
      intros Γ  na na' t t' u u' A A' B B' sA sA' sB sB' _ _ _ esB _ _ _ _ _ _ _ [ht] _ [hu].
      constructor. intros v γ hv hγ.
      destruct (ht v γ hv hγ) as [htm hte]. destruct (hu v γ hv hγ) as [hum hue].
      split.
      + cbn. refine (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) _).
        cbn in htm. destruct (Sort.is_propositional sB).
        * exact (propPi_app _ _ _ _ htm hum).
        * exact (app_in_pi _ _ _ _ _ htm hum).
      + cbn. rw -(eq_sort_propositional _ _ _ esB).
        destruct Sort.is_propositional; [reflexivity|].
        exact (fequal2 app hte hue).
    - (* conv_Lambda *)
      intros Γ  na na' ty ty' codom codom' s s' s2 s2' t t' _ _ _ es2 _ hty _ [hty'] _ [hcod] _ [ht].
      constructor. intros v γ hv hγ.
      assert (hext : forall a, a ∈ interp g v γ ty -> sat_ctx g v (scons a γ) (Γ ,, vass na s ty)).
      { intros a ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
      split.
      + cbn. destruct (Sort.is_propositional s2) eqn:hs2.
        * apply empty_in_propPi. intros a ha.
          pose proof (fstS (hcod v _ hv (hext a ha))) as hBa.
          pose proof (fstS (ht v _ hv (hext a ha))) as hta.
          rw interp_tSort (interp_sort_prop v s2 hs2) in hBa.
          exact (transpS (fun X => X ∈ _) (in_prop_empty _ _ hBa hta) hta).
        * apply lam_in_pi.
          -- intros a ha. apply lvl_product_cod; [exact hs2|]. exact (fstS (hcod v _ hv (hext a ha))).
          -- intros a ha. exact (fstS (ht v _ hv (hext a ha))).
      + cbn. rw -(eq_sort_propositional _ _ _ es2).
        destruct Sort.is_propositional; [reflexivity|].
        apply lam_ext; [exact (sndS (hty' v γ hv hγ))|].
        intros a ha. exact (sndS (ht v (scons a γ) hv (hext a ha))).
    - (* conv_Prod *)
      intros Γ  na na' a a' b b' s1 s1' s2 s2' _ es1 _ es2 _ ha _ [haa] _ [hbb].
      destruct (lift_sort ha) as [[_ [[_ [ha']] _]] _].
      constructor. intros v γ hv hγ.
      assert (hext : forall x, x ∈ interp g v γ a -> sat_ctx g v (scons x γ) (Γ ,, vass na s1 a)).
      { intros x hx. cbn. split; [exact hγ|split; [exact hx|exact ttS]]. }
      split.
      + apply product_sorted.
        * exact (ha' v γ hv hγ).
        * intros x hx. exact (fstS (hbb v (scons x γ) hv (hext x hx))).
      + cbn. rw -(eq_sort_propositional _ _ _ es2) (lvl_product_eq _ v s1 s2 s1' s2' hv es1 es2).
        assert (hb : ∀ x ∈ interp g v γ a,
                   interp g v (scons x γ) b ≡ interp g v (scons x γ) b').
        { intros x hx. exact (sndS (hbb v (scons x γ) hv (hext x hx))). }
        destruct Sort.is_propositional.
        * apply propPi_ext; [exact (sndS (haa v γ hv hγ))|exact hb].
        * apply setPi_ext; [exact (sndS (haa v γ hv hγ))|exact hb].
    - (* conv_LetIn *)
      intros Γ  na na' t t' ty ty' codom codom' s s' s2 u u' _ _ _ ht _ [htt] _ _ _ _ _ [huu].
      destruct (lift_sort ht) as [_ [_ [[_ [htv]] _]]].
      constructor. intros v γ hv hγ.
      assert (hsat : sat_ctx g v (scons (interp g v γ t) γ) (Γ ,, vdef na s t ty)).
      { cbn. split; [exact hγ|split; [exact (htv v γ hv hγ)|reflexivity]]. }
      destruct (huu v _ hv hsat) as [hum hue].
      split.
      + cbn. exact (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) hum).
      + cbn. refine (trans hue _).
        apply interp_ext. intros [|n]; [exact (sndS (htt v γ hv hγ))|reflexivity].
    - (* conv_Case *)
      intros Γ  ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl predctx ptm
        predctx' ptm' hd eps _ _ hsc hbt _ [hct _] _ _ hsc' _ hpred _ hc hbrs _ _.
      apply sc_tp in hsc, hsc'. apply bt_tp in hbt.
      apply pcm_intro; [exact (case_mem Γ ci p c brs indices ps mdecl idecl hd (pcm_mem hc) hsc hbt hct)|].
      exact (case_cong Γ  ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
               hd eps hsc hbt hsc' hpred hc hbrs).
    - (* conv_Proj *)
      intros Γ  p c c' u u' mdecl idecl cdecl pdecl args args' s s' hdp hss' _ _ hu _ hl _ _ _ _ hc hs.
      apply pcm_intro; [exact (proj_mem Γ p c u mdecl idecl cdecl pdecl args s hdp hu hs hl (pcm_mem hc))|].
      destruct (pcm_eq hc) as [he]. constructor. intros v γ hv hγ. cbn [interp].
      rw (eq_sort_propositional _ _ _ hss').
      destruct (Sort.is_propositional s'); [reflexivity|].
      exact (fequal (fun y => dnth (proj_arg p) (psnd y)) (he v γ hv hγ)).
    - (* conv_Fix *)
      intros Γ  mfix mfix' idx decl hn hwf hgd hgd' hty hbod hty' hbod' hwfl _ hwff hwff' hcm hobs hobs'.
      apply wfl_tp in hwf, hwfl. apply def_types_tp in hty, hty'. apply def_bodies_tp in hbod, hbod'.
      destruct (hfix Γ mfix (hwf, (hgd, (hty, (hbod, (hwff, hobs)))))) as [hfu].
      destruct (hfix Γ mfix' (hwf, (hgd', (hty', (hbod', (hwff', hobs')))))) as [hfu'].
      have hlen := All2_length hcm.
      have hi := nth_error_Some_length hn.
      constructor. intros v γ hv hγ.
      destruct (hfu v γ hv hγ) as [l hu]. destruct (hfu' v γ hv hγ) as [l' hu'].
      pose proof hu as [hsl _]. pose proof hsl as [hl hs]. apply (eqS_nat_elim _ _ _ hl). intros hl'.
      split.
      + rw interp_tFix. refine (transpS (fun x => x ∈ _) (sym (fix_val_eq _ _ _ idx _ hu hi)) _).
        rw -(nth_fix_tys v γ mfix idx decl hn). exact (fstS (hs idx hi)).
      + have hE := fix_sol_sat Γ mfix v γ l hwfl hv hγ hsl.
        assert (hsol' : fix_sol #|mfix'| (fix_tys g v γ mfix') (fix_bods g v γ mfix') l).
        { split; [rw -hlen; exact hl|]. intros k hk.
          destruct (nth_error mfix' k) as [d'|] eqn:hd'; [|apply nth_error_None in hd'; lia].
          destruct (All2_nth_error_Some_r _ _ hcm hd') as [d [hd [[_ [ht]] [[_ [hb]] _]]]].
          have hk' : k < #|mfix| by lia.
          split.
          - rw (nth_fix_tys v γ mfix' k d' hd').
            refine (transpS (fun X => _ ∈ X) (sndS (ht v γ hv hγ)) _).
            rw -(nth_fix_tys v γ mfix k d hd). exact (fstS (hs k hk')).
          - rw (nth_fix_bods v γ mfix' k d' _ hd'). refine (trans (sndS (hs k hk')) _).
            rw (nth_fix_bods v γ mfix k d _ hd) -hlen. exact (sndS (hb v _ hv hE)). }
        have e := sndS hu' l hsol'.
        rw !interp_tFix. refine (trans (fix_val_eq _ _ _ idx _ hu hi) _).
        refine (trans _ (sym (fix_val_eq _ _ _ idx _ hu' ltac:(lia)))).
        exact (fequal (fun l => nth idx l ∅) (sym e)).
    - (* conv_CoFix *)
      intros Γ mfix mfix' idx decl hn hwf hgd hgd' hty hbod hty' hbod' hwfl hwfl' hwff hwff' hm. exfalso.
      apply wfl_tp in hwf. apply def_types_tp in hty. apply def_bodies_tp in hbod.
      exact (hcofix Γ mfix (hwf, (hgd, (hty, (hbod, hwff))))).
    - (* conv_Prim *)
      intros. exfalso. match goal with h : primitive_constant _ _ = Some _ |- _ =>
        rw (primitive_free_constant _ _ hfree) in h; discriminate h end.
    - (* conv_beta *)
      intros Γ  na A t a B sA sB na' A' B' sA' sB' _ _ [[_ [hB]] _] _ [[_ [ht]] _] _ [[_ [ha]] _]
        _ [[_ [hl]] _].
      apply pcm_rhs.
      + constructor. intros v γ hv hγ.
        refine (transp2S (fun x X => x ∈ X) (sym (interp_subst0 _ _ _ _ _))
                  (sym (interp_subst0 _ _ _ _ _)) _).
        apply ht; [exact hv|]. cbn. split; [exact hγ|split; [exact (ha v γ hv hγ)|exact ttS]].
      + constructor. intros v γ hv hγ. cbn.
        refine (trans _ (sym (interp_subst0 _ _ _ _ _))).
        pose proof (ha v γ hv hγ) as hav.
        assert (hext : sat_ctx g v (scons (interp g v γ a) γ) (Γ ,, vass na sA A)).
        { cbn. split; [exact hγ|split; [exact hav|exact ttS]]. }
        destruct (Sort.is_propositional sB) eqn:hsB.
        * pose proof (hB v _ hv hext) as hBa. rw interp_tSort (interp_sort_prop v sB hsB) in hBa.
          exact (sym (in_prop_empty _ _ hBa (ht v _ hv hext))).
        * (* The annotations of the abstraction are its own: its domain
             contains the argument because it is typed at the product. *)
          pose proof (hl v γ hv hγ) as hL.
          destruct (Sort.is_propositional sB') eqn:hsB'.
          -- have hd := dead_node g v γ na sA sB A B (interp g v γ (tLambda na' sA' sB' A' B' t)) _
               ltac:(cbn [interp]; rw hsB'; reflexivity) hL hav.
             rw hsB in hd. discriminate hd.
          -- assert (hL' : lam (interp g v γ A') (fun x => interp g v (scons x γ) t)
                             ∈ interp g v γ (tProd na sA sB A B)).
             { cbn [interp] in hL |- *. rw hsB' in hL. exact hL. }
             exact (app_lam _ _ _ (lam_node_dom g v γ na sA sB A B _ _ _ hsB hL' hav)).
    - (* conv_zeta *)
      intros Γ  na A t a B sA sB hab _ [[_ [ht]] _] _ _.
      destruct (lift_sort hab) as [_ [_ [[_ [ha]] _]]].
      apply pcm_rhs.
      + constructor. intros v γ hv hγ.
        refine (transp2S (fun x X => x ∈ X) (sym (interp_subst0 _ _ _ _ _))
                  (sym (interp_subst0 _ _ _ _ _)) _).
        apply ht; [exact hv|]. cbn. split; [exact hγ|split; [exact (ha v γ hv hγ)|reflexivity]].
      + constructor. intros v γ hv hγ. cbn. exact (sym (interp_subst0 _ _ _ _ _)).
    - (* conv_rel *)
      intros Γ  i body decl _ hn hb. apply pcm_intro.
      + constructor. intros v γ hv hγ.
        destruct (sat_ctx_nth g v Γ γ i decl hγ hn) as [h _]. cbn.
        exact (transpS (fun X => γ i ∈ X) (sym (interp_lift0 _ _ _ _ _)) h).
      + constructor. intros v γ hv hγ. cbn.
        destruct (sat_ctx_nth g v Γ γ i decl hγ hn) as [_ h]. rw hb in h.
        exact (trans h (sym (interp_lift0 _ _ _ _ _))).
    - (* conv_iota_rel *)
      intros Γ  ci mdecl idecl cdecl c u args p ps brs br indices predctx ptm hd _ _ _ [[_ hcm] _] _
        hk hinst heqty _ _ hsc hbt _ [hct _] hbr hlen.
      apply ctx_inst_tp in hinst. apply sc_tp in hsc. apply bt_tp in hbt.
      apply pcm_intro.
      + exact (case_mem Γ ci p _ brs indices ps mdecl idecl hd (box2_fst hcm) hsc hbt hct).
      + exact (sound_iota_rel Γ  ci mdecl idecl cdecl c u args p ps brs br indices
                 hd hk hinst heqty hsc hbt hbr hlen).
    - (* conv_iota_irrel *)
      intros Γ  ci mdecl idecl cdecl indices c p ps brs br s predctx ptm hd hirr hall _ _ [hc _] _ _ _
        hsc hbt _ [hct _] hk0 hbr0 cbty _ _ ci_br get_proj.
      apply sc_tp in hsc. apply bt_tp in hbt.
      apply pcm_intro.
      + exact (case_mem Γ ci p c brs indices ps mdecl idecl hd (box2_fst hc.2) hsc hbt hct).
      + exact (sound_iota_irrel Γ  ci mdecl idecl cdecl indices c p ps brs br
                 hd hirr hall hc hsc hbt hk0 hbr0).
    - (* conv_fix *)
      intros Γ  mfix idx args narg fn arg Targ T _ [[_ [hm hk]] _] hunf; intros.
      apply pcm_intro; [exact (box hm)|].
      constructor. intros v γ hv hγ.
      have hh := hk v γ hv hγ. rw headok_mkApps in hh. cbn in hh. destruct hh as [l hu].
      unfold unfold_fix in hunf. destruct (nth_error mfix idx) as [d|] eqn:hd; [|discriminate].
      injection hunf as <- <-.
      apply interp_mkApps_cong.
      have hi : idx < #|mfix| by (apply nth_error_Some_length in hd; exact hd).
      pose proof hu as [[hl hsol] _].
      apply (eqS_nat_elim _ _ _ hl). intros hl'.
      rw interp_tFix. refine (trans (fix_val_eq _ _ _ idx _ hu hi) _).
      refine (trans _ (sym (interp_subst_list g v _ _ γ))).
      destruct (hsol idx hi) as [_ heq]. refine (trans heq _).
      unfold fix_bods. rw (nth_indep _ (fun _ => ∅) (fun vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody)));
        [rw length_map; exact hi|].
      rw (map_nth (fun d vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody))) (nth_error_nth _ _ _ hd).
      rw fix_subst_length. apply interp_ext. intros i. unfold ctx_env.
      destruct (i <? #|mfix|); [|reflexivity].
      exact (fequal (fun l => nth i l ∅) (sym (map_interp_fix_subst g v γ mfix l hu hl'))).
    - (* conv_cofix_proj *)
      intros Γ  p u pars sp mfix idx args narg fn T _ [[hw _] _]. exfalso.
      cbn in hw. rtoProp. pose proof (wfm_mkApps _ _ _ _ H0) as h. discriminate h.
    - (* conv_delta *)
      intros Γ  c decl body hd u _ [[_ hm] _] hb. apply pcm_intro; [exact (box2_fst hm)|].
      constructor. intros v γ hv _. cbn.
      exact (hdelta c decl body u v γ hd hb).
    - (* conv_proj *)
      intros Γ  p u pars sp mdecl idecl cdecl pdecl args u' arg T htp [[_ hmp] _] _ _ hn hdp hinst heq.
      apply ctx_inst_tp in hinst.
      apply pcm_intro; [exact (box2_fst hmp)|].
      destruct (proj_inv _ _ _ _ _ _ _ _ htp) as [md [id [cd [pd [hdp' [hu hs]]]]]].
      destruct (declared_projection_uniq _ _ _ _ _ _ _ _ _ hdp hdp') as [<- [<- [<- <-]]].
      destruct (proj_shape _ _ _ _ _ hdp) as [hcs [hk hps]].
      pose proof hdp as [[hd hk0] [_ hnpe]].
      have hcl := hclosed _ _ _ hd. have hnp := ic_npars _ _ _ hcl.
      destruct (ctor_closed hcl hk0) as [hca _].
      destruct (ctx_inst_sem _ _ _ hinst) as [_ [hsi]].
      have hlen := ctx_inst_length hinst.
      constructor. intros v γ hv hγ.
      set (vals := map (interp g v γ) args).
      set (n := mdecl.(ind_npars)).
      have hvl : #|vals| = n + context_assumptions cdecl.(cstr_args).
      { unfold vals, n. rw length_map hlen cstr_telescope_eq context_assumptions_rev
          context_assumptions_subst_instance /app_context context_assumptions_app. lia. }
      pose proof (hsi v γ hv hγ) as hsat0. rw cstr_telescope_eq in hsat0.
      destruct (tele_split v u mdecl _ γ vals hnp hsat0) as [hpars0 hargs].
      have hpf := params_fit _ mdecl γ _ (ic_params _ _ _ hcl) hpars0.
      destruct (cstr_env_agree v u mdecl cdecl γ vals hnp ltac:(lia) (ic_params _ _ _ hcl) hca) as [_ hiff].
      have hbs := fstS hiff hargs.
      have hbl : #|skipn n vals| = context_assumptions cdecl.(cstr_args) by (rw length_skipn; lia).
      have hpvl : #|firstn n vals| = context_assumptions mdecl.(ind_params) by (rw length_firstn; lia).
      assert (harg : nth (n + proj_arg p) vals ∅ ≡ interp g v γ arg).
      { unfold vals, n. rw hnpe. rw (nth_indep _ _ (interp g v γ arg)).
        { rw length_map. apply nth_error_Some_length in hn. exact hn. }
        rw map_nth (nth_error_nth _ _ _ hn). reflexivity. }
      have hnk : nth (proj_arg p) (skipn n vals) ∅ = nth (n + proj_arg p) vals ∅ by apply nth_skipn.
      cbn [interp]. destruct (Sort.is_propositional sp) eqn:es.
      + rw -(compare_sort_prop _ _ _ hs) in es.
        destruct (proj_field p mdecl idecl cdecl pdecl u v (firstn n vals) (skipn n vals)
                    (scons (ctor_val idecl 0 (skipn n vals)) (fun i => nth i (List.rev (firstn n vals)) ∅))
                    hdp hu hv hpvl hpf hbl hbs (eqS_refl _) (fun i _ => eqS_refl _)) as [_ hprop].
        refine (trans (sym (hprop es)) _). rw hnk. exact harg.
      + rw -(compare_sort_prop _ _ _ hs) in es.
        have hrel : Sort.is_propositional idecl.(ind_sort) = false.
        { destruct (Sort.is_propositional idecl.(ind_sort)) eqn:hip; [|reflexivity]. now rw (hps eq_refl) in es. }
        refine (trans (fequal (fun y => dnth (proj_arg p) (psnd y)) (hctor _ 0 _ _ u' v _ hd)) _).
        unfold ctor_sem. fold n.
        refine (trans (proj_dnth idecl (proj_arg p) (skipn n vals) hrel ltac:(lia)) _). rw hnk. exact harg.
    - (* conv_quot_lift *)
      intros Γ  lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
        hl hk hm hmk hnode hfa hm3 _ Xq _ _ Xt _ Xu.
      pose proof Xt as [[_ [ht]] [_ [_ [hht]]]]. pose proof Xu as [[_ [hu]] [_ [_ [hhu]]]].
      pose proof Xq as [_ [_ [_ [hhq]]]].
      apply pcm_intro; [exact (box ht)|]. constructor. intros v γ hv hγ.
      pose proof (ht v γ hv hγ) as htv. pose proof (hu v γ hv hγ) as huv.
      pose proof (hht v γ hv hγ) as [hsp htop]. pose proof (hhu v γ hv hγ) as [hspu htopu].
      change (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) with
        (mkApps (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) args) in *.
      destruct (nonprop_nodes [n1; n2; n3; n4; n5; n6]) eqn:hnp.
      2: exact (close_prop v γ _ T _ (dead_spine_some v γ _ _ _ hnp hsp) htop htv huv).
      change (mkApps n4.(aa_arg) (fa :: args)) with (mkApps (mkApp fa n4.(aa_arg)) args) in *.
      destruct (Sort.is_propositional fa.(aa_scod)) eqn:hfp.
      { exact (sym (close_prop v γ _ T _ (dead_spine v γ (mkApp fa n4.(aa_arg)) args hfp hspu) htopu huv htv)). }
      apply interp_mkApps_cong.
      destruct (hquot_ty lift decl QuotLift hl hk) as [q [m [e hT]]].
      destruct (spine_pi_lam v γ (subst_instance_valuation u v) [n1; n2; n3; n4; n5; n6]
        (tConst lift u) decl.(cst_type) (fun _ => ∅) (quot_sem QuotLift)
        ltac:(rw hT; reflexivity) hnp (spine_ok_head _ _ _ _ hsp) (hquot lift decl QuotLift u v hl hk))
        as [hv6 htl].
      destruct (hquot_lift lift decl u v hl hk _ _ _ _ _ _ htl) as [[a0 [ha0 ex]] hresp].
      refine (trans hv6 _). clear hv6. cbn [quot_sem args_env scons].
      refine (sym (trans (interp_node _ _ _ _ _ _ _ _ _ _ hfp) _)). rw hfa.
      (* the matched argument is the [Quot.mk] spine, the class of [a] *)
      destruct (hhq v γ hv hγ) as [hspq _]. rw hnode in hspq ex |- *.
      destruct (nonprop_nodes [m1; m2; m3]) eqn:hnm.
      2: { have hd := dead_spine_some v γ (tConst mk u') [m1; m2; m3] [] hnm hspq. cbn in hd.
           rw hm3 in hd. discriminate hd. }
      destruct (hquot_ty mk decl' QuotMk hm hmk) as [q' [m' [e' hT']]].
      destruct (spine_pi_lam v γ (subst_instance_valuation u' v) [m1; m2; m3]
        (tConst mk u') decl'.(cst_type) (fun _ => ∅) (quot_sem QuotMk)
        ltac:(rw hT'; reflexivity) hnm hspq (hquot mk decl' QuotMk u' v hm hmk)) as [emk htm].
      rw hT' in htm.
      have ha' : interp g v γ m3.(aa_arg) ∈ interp g v γ m1.(aa_arg) := fstS (sndS (sndS htm)).
      have emk' : interp g v γ (mkApps (tConst mk u') [m1; m2; m3]) ≡
        qcls (interp g v γ m1.(aa_arg)) (interp g v γ m2.(aa_arg)) (interp g v γ m3.(aa_arg)) := emk.
      have hin := transpS (fun X => interp g v γ m3.(aa_arg) ∈ X) (trans (sym emk') ex) (qcls_self _ _ _ ha').
      destruct (qcls_inv _ _ _ _ hin) as [_ hqa].
      refine (sym (trans (fequal (fun X => ⋃ (repl X _)) ex) _)).
      refine (trans (qlift_cls _ _ (app _) a0 hresp ha0) _).
      exact (sym (qcls_const _ _ (app _) a0 _ hresp ha0 hqa)).
    - (* conv_quot_ind *)
      intros Γ  ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
        hi hk _ _ _ _ _ _ _ _ Xt _ Xu.
      pose proof Xt as [[_ [ht]] [_ [_ [hht]]]]. pose proof Xu as [[_ [hu]] _].
      apply pcm_intro; [exact (box ht)|]. constructor. intros v γ hv hγ.
      pose proof (hht v γ hv hγ) as [hsp htop].
      change (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)) with
        (mkApps (mkApp n1 (tConst ind u)) (n2 :: n3 :: n4 :: n5 :: args)) in *.
      refine (close_prop v γ _ T _ (dead_spine v γ _ _ _ hsp) htop (ht v γ hv hγ) (hu v γ hv hγ)).
      pose proof (spine_ok_head _ _ _ _ hsp) as h. cbn [spine_ok mkApp] in h.
      destruct (hquot_ty ind decl QuotInd hi hk) as [q [m [e hT]]].
      have e0 := hquot ind decl QuotInd u v hi hk. rw hT in e0.
      refine (dead_node _ _ _ _ _ _ _ _ _ _ (trans e0 _) (fstS h) (fstS (sndS h))).
      cbn. reflexivity.
    - (* conv_PI *)
      intros Γ  t u A _ [[_ [ht]] _] _ [[_ [hu]] _] [s [[_ [[_ [hA]] _]] hrel]].
      apply pcm_intro; [exact (box ht)|].
      constructor. intros v γ hv hγ.
      pose proof (hA v γ hv hγ) as hAv. cbn in hAv.
      rw (interp_sort_prop v s (irrelevant_propositional s (unbox hrel))) in hAv.
      apply ZFinpower in hAv.
      exact (oneS_unique _ _ _ hAv (ht v γ hv hγ) (hu v γ hv hγ)).
    - (* conv_η_fun *)
      intros Γ  na t u A B sA sB hA _ _ _ [[_ [ht]] _] _ [[_ [hu]] _] _ [happ].
      apply pcm_intro; [exact (box ht)|].
      constructor. intros v γ hv hγ.
      pose proof (ht v γ hv hγ) as htv. pose proof (hu v γ hv hγ) as huv. cbn in htv, huv.
      destruct (Sort.is_propositional sB) eqn:hsB.
      + exact (oneS_unique _ _ _ (propPi_sub _ _) htv huv).
      + apply (pi_funext _ _ _ _ _ htv huv). intros a ha.
        assert (hsat : sat_ctx g v (scons a γ) (Γ ,, vass na sA A)).
        { cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
        pose proof (sndS (happ v (scons a γ) hv hsat)) as e. cbn in e. rw hsB in e.
        refine (trans _ (trans e _)).
        * exact (fequal (fun X => app X a) (sym (interp_lift0 _ _ _ _ _))).
        * exact (fequal (fun X => app X a) (interp_lift0 _ _ _ _ _)).
    - (* conv_η_record *)
      intros Γ  t u ind mdecl idecl cdecl univ args hdc he _ [[_ ht] _] _ [[_ hu] _] _ heta.
      apply pcm_intro; [exact (box2_fst ht)|].
      exact (eta_record_eq Γ  ind mdecl idecl cdecl univ args t u hdc he (box2_fst ht) (box2_fst hu) heta).
    - (* conv_Raise *)
      intros Γ  t u A s s' _ h _ _ _ _. exact h.
    - (* conv_Lower *)
      intros Γ  t u A s s' _ h _ _ _ _. exact h.
    - (* conv_Up *)
      intros Γ  A A' s s' t t' _ _ _ _ _ _ hle _ _ [h]. constructor. intros v γ hv hγ.
      destruct (h v γ hv hγ) as [m e]. cbn [interp] in m |- *.
      split; [exact (interp_sort_leq _ v s s' _ hv hle m)|exact e].
    - (* conv_up_refl *)
      intros Γ  A s s' _ XA _ e. destruct XA as [[_ [hA _]] _]. constructor. intros v γ hv hγ.
      split; [|reflexivity]. pose proof (hA v γ hv hγ) as m. cbn [interp] in m |- *.
      unfold interp_sort in m |- *. rw -(to_csort_eq _ v s s' hv e). exact m.
    - (* conv_up_up *)
      intros Γ  A s s' s'' _ XA _ _ h1 h2. destruct XA as [[_ [hA _]] _]. constructor.
      intros v γ hv hγ. split; [|reflexivity]. cbn [interp].
      exact (interp_sort_leq _ v s' s'' _ hv h2 (interp_sort_leq _ v s s' _ hv h1 (hA v γ hv hγ))).
    - (* conv_up_Prod *)
      intros Γ  na A B sA sB s' hA _ XB _ hle. pose proof XB as [[_ [hB _]] _].
      destruct (lift_sort hA) as [[_ XA] _]. pose proof XA as [[_ [hA' _]] _].
      assert (hext : forall v γ a, sat_ctx g v γ Γ -> a ∈ interp g v γ A ->
                       sat_ctx g v (scons a γ) (Γ ,, vass na sA A)).
      { intros v γ a hγ ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
      constructor. intros v γ hv hγ. split.
      + cbn [interp]. refine (interp_sort_leq _ v _ s' _ hv hle _). apply product_sorted.
        * exact (hA' v γ hv hγ).
        * intros a ha. exact (hB v (scons a γ) hv (hext v γ a hγ ha)).
      + cbn [interp]. pose proof (sort_of_product_up _ sA sB s' hle) as [hle' _].
        rw -(leq_sort_propositional _ _ _ hle').
        destruct (Sort.is_propositional sB) eqn:hs; [reflexivity|].
        apply setPi_level; [exact (lvl_product_up _ v sA sB s' hv hle)|].
        intros a ha. exact (product_cod_incl v sA sB _ hs (hB v (scons a γ) hv (hext v γ a hγ ha))).
    - (* conv_up_dom *)
      intros Γ  na A B s1 s1' s2 hA _ XB _ _ _ _ hle. pose proof XB as [[_ [hB _]] _].
      destruct (lift_sort hA) as [[_ XA] _]. pose proof XA as [[_ [hA' _]] _].
      assert (hext : forall v γ a, sat_ctx g v γ Γ -> a ∈ interp g v γ A ->
                       sat_ctx g v (scons a γ) (Γ ,, vass na s1 A)).
      { intros v γ a hγ ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
      constructor. intros v γ hv hγ. split.
      + cbn [interp]. apply product_sorted.
        * exact (interp_sort_leq _ v s1 s1' _ hv hle (hA' v γ hv hγ)).
        * intros a ha. exact (hB v (scons a γ) hv (hext v γ a hγ ha)).
      + cbn [interp]. destruct (Sort.is_propositional s2) eqn:hs; [reflexivity|].
        apply sym, setPi_level; [exact (lvl_product_dom_leq _ v s1 s1' s2 hv hle)|].
        intros a ha. exact (product_cod_incl v s1 s2 _ hs (hB v (scons a γ) hv (hext v γ a hγ ha))).
    - (* conv_case_up *)
      intros Γ  ci p c brs s' T _ hle _ X1 _ _. destruct X1 as [[_ [h1 _]] _].
      constructor. intros v γ hv hγ. split; [exact (h1 v γ hv hγ)|].
      rw !interp_tCase. cbn [lift_predicate psort].
      rw -(leq_sort_propositional _ _ _ hle). reflexivity.
    - (* conv_fix_up *)
      intros Γ  mfix mfix' idx T _ X1 _ _ hm. destruct X1 as [[_ [h1 _]] _].
      constructor. intros v γ hv hγ. split; [exact (h1 v γ hv hγ)|].
      cbn [interp]. rw (All2_length hm).
      assert (ebod : forall n, map (fun d vals => interp g v (ctx_env n vals γ) d.(dbody)) mfix' =
                     map (fun d vals => interp g v (ctx_env n vals γ) d.(dbody)) mfix).
      { clear -hm. intros n. induction hm as [|d d' l l' [_ [[eb] _]] _ IH]; [reflexivity|].
        cbn. rw IH eb. reflexivity. }
      rw ebod. apply fix_val_ext; [|intros; reflexivity].
      clear -hm hv hγ. induction hm as [|d d' l l' [[_ [h]] _] _ IH]; [reflexivity|].
      cbn. destruct (h v γ hv hγ) as [_ e]. cbn [interp] in e.
      exact (fequal2 (@cons ZFSet) e IH).
    - (* conv_cofix_up *)
      intros Γ  mfix mfix' idx T _ X1 _ _ _. destruct X1 as [[_ [h1 _]] _].
      constructor. intros v γ hv hγ. split; [exact (h1 v γ hv hγ)|reflexivity].
    - (* conv_UpA *)
      intros Γ T T' s' t' f f' sU _ X1 _ _ _ _ _ _ [hf]. destruct X1 as [[_ [h1 _]] _].
      constructor. intros v γ hv hγ. split; [exact (h1 v γ hv hγ)|exact (sndS (hf v γ hv hγ))].
    - (* conv_upA_beta: the lift node stores a codomain sort that is not
         propositional ([arity_relevant], by inversion of its typing), so the
         right endpoint is the application of the body.  When the stored sort
         of the left node is propositional, the type is a proposition and both
         endpoints are its one proof. *)
      intros Γ na sA sB A B na' sA' sB' A' B' s s' f a _ _ XB _ Xa _ hty Xl _ Xr.
      pose proof (typing_tUpA_relevant hty) as hrel. cbn [arity_relevant] in hrel.
      apply andb_prop in hrel as [hs' _]. apply negb_true_iff in hs'.
      destruct XB as [[_ [hB _]] _]. destruct Xa as [[_ [ha _]] _]. destruct Xr as [[_ [hr _]] _].
      constructor. intros v γ hv hγ.
      pose proof (hr v γ hv hγ) as hrv. rw interp_up_at in hrv. cbn [interp] in hrv. rw hs' in hrv.
      assert (e : interp g v γ (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a) ≡
                  app (interp g v γ f) (interp g v γ a)).
      { cbn [interp]. destruct (Sort.is_propositional sB) eqn:hs; [|reflexivity].
        assert (hsat : sat_ctx g v (scons (interp g v γ a) γ) (Γ ,, vass na sA A)).
        { cbn. split; [exact hγ|split; [exact (ha v γ hv hγ)|exact ttS]]. }
        pose proof (hB v _ hv hsat) as hBv. cbn [interp] in hBv. rw (interp_sort_prop v _ hs) in hBv.
        apply ZFinpower in hBv.
        pose proof (transpS (fun X => _ ∈ X) (interp_subst0 _ _ _ _ _) hrv) as hin.
        apply hBv, in_oneS in hin. exact (sym hin). }
      split.
      + exact (transpS (fun X => X ∈ _) (sym e) hrv).
      + refine (trans e _). rw interp_up_at. cbn [interp]. rw hs'. reflexivity.
    - (* conv_up_Ind: [up_ind_sem] *)
      intros Γ i u u' args args' mdecl idecl vr s' _ hd hvr _ hu hu' hc ha ha' hsh _ hle _.
      have hl := ctx_inst_length ha. have hl' := ctx_inst_length ha'.
      destruct (ctx_inst_sem _ _ _ (ctx_inst_tp ha)) as [_ hs].
      destruct (ctx_inst_sem _ _ _ (ctx_inst_tp ha')) as [_ hs'].
      exact (up_ind_sem Γ i u u' args args' mdecl idecl vr s' hd hvr hu hu' hc hl hl' hs hs'
               (box (fun v γ _ _ => up_shape_interp v γ args args' hsh)) hle).
    - (* conv_Construct_irr: the value of a constructor reads neither the
         instance nor the parameters *)
      intros Γ i k u u' pars pars' fields fields' mdecl idecl cdecl vr T _ hd _ _ _ _ hl hl' _ Xt _ _ hargs.
      pose proof Xt as [[_ [ht]] _].
      destruct (conv_ctx_inst_sem _ _ _ _ hargs) as [_ [_ [he]]].
      apply pcm_intro; [exact (box ht)|]. constructor. intros v γ hv hγ. cbn [interp].
      destruct hd as [hd _].
      refine (trans (hctor _ k _ _ u v _ hd) (trans _ (sym (hctor _ k _ _ u' v _ hd)))).
      pose proof (fequal (skipn mdecl.(ind_npars)) (he v γ hv hγ)) as e. rw !map_app in e.
      rw skipn_all_app_eq in e; [now len|]. rw skipn_all_app_eq in e; [now len|].
      unfold ctor_sem. rw !map_app.
      rw skipn_all_app_eq; [now len|]. rw skipn_all_app_eq; [now len|].
      exact (fequal (ctor_val idecl k) e).
    - (* conv_nat_view *)
      intros Γ ind value T _ [[_ [member]] _] _ _.
      constructor. intros v γ hv hγ. split; [exact (member v γ hv hγ)|].
      exact (sym (interp_native_view g v γ ind value)).
    - (* conv_str_view *)
      intros Γ n p e T _ [[_ [member]] _] _ _.
      constructor. intros v γ hv hγ. split; [exact (member v γ hv hγ)|reflexivity].

  Qed.

  Corollary model_sound_pty :
    (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Γ t T) ×
    (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Γ  t u A).
  Proof. split; [intros Γ t T h; exact (model_sound.1 Γ t T h).1|exact model_sound.2]. Qed.


  (** ** Parametricity in the irrelevant levels

      A typed term that passes [irr_free] denotes the same set at two
      valuations that agree outside the irrelevant levels, at an assignment
      of the variables that satisfies the context at both.  The levels the
      check does not read, the annotation sorts, do not change the set: the
      level of a product is a bound its codomain meets at both valuations,
      by soundness at each.  The occurrences [own] accepts are those of the
      block being declared, for which the statement is the hypothesis
      [hown] (TO_REVIEW note 116.4). *)
  Section Parametric.
    Context (irr : nat -> bool) (own : inductive -> Instance.t -> bool).
    Context (hown : own_stmt Σ g irr own).

    Definition Ppar (Γ : context) (t : term) : Prop :=
      Box (forall w w' γ, irr_agree irr w w' ->
        satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
        irr_free irr own t ->
        sat_ctx g w γ Γ -> sat_ctx g w' γ Γ -> interp g w γ t ≡ interp g w' γ t).

    Abbreviation TPP := (fun Δ t (T : term) => ((Σ ;;; Δ |- t : T) × Ppar Δ t)%type).

    Lemma par_mem {Γ t T} : Σ ⨾ Γ ⊢ t : T ->
      forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
        interp g v γ t ∈ interp g v γ T.
    Proof. intros h. destruct (model_sound_pty.1 Γ t T h) as [_ [hm _]]. exact hm. Qed.

    Lemma tpp_tpx {Δ t T} : TPP Δ t T -> TPX Δ t T.
    Proof. intros [h _]. exact (h, model_sound.1 Δ t T h). Qed.

    Lemma wfl_pp {Γ} : All_local_env (lift_typing1 TPP) Γ -> All_local_env (lift_typing1 TPΓ) Γ.
    Proof.
      intros h. apply wfl_tp. eapply All_local_env_impl; [exact h|]. intros Δ j hj.
      eapply lift_typing_impl; [exact hj|]. intros t T. exact tpp_tpx.
    Qed.

    Lemma ctx_inst_pp {Γ args Δ} : ctx_inst TPP Γ args Δ -> ctx_inst TPΓ Γ args Δ.
    Proof. intros h. exact (ctx_inst_tp (ctx_inst_impl _ _ _ _ _ h (fun t T => tpp_tpx))). Qed.

    Lemma ctx_inst_par {Γ args Δ} : ctx_inst TPP Γ args Δ -> All (Ppar Γ) args.
    Proof.
      induction 1 as [|na s t i inst Δ hi _ IH|na s b t inst Δ _ IH]; [constructor| |exact IH].
      constructor; [exact hi.2|exact IH].
    Qed.

    Lemma sc_pp {Γ ci p ps mdecl idecl indices predctx} :
      case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPP) Δ) (fun _ => TPP)
        Σ Γ ci p ps mdecl idecl indices predctx ->
      case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
        Σ Γ ci p ps mdecl idecl indices predctx.
    Proof.
      intros [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
              not_cofinite no_eta indices_eq sort_eq].
      constructor; try assumption; [exact (wfl_pp wf_pctx)|exact (ctx_inst_pp ind_inst)].
    Qed.

    Lemma sc_par {Γ ci p ps mdecl idecl indices predctx} :
      case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPP) Δ) (fun _ => TPP)
        Σ Γ ci p ps mdecl idecl indices predctx ->
      All (Ppar Γ) p.(pparams).
    Proof. intros [_ _ _ _ _ _ _ ind_inst _ _ _ _]. exact (fst (All_app (ctx_inst_par ind_inst))). Qed.

    Lemma bt_pp {Γ ci p ps mdecl idecl ptm brs} :
      case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPP) Δ) (fun _ => TPP)
        Σ Γ ci p ps mdecl idecl ptm brs ->
      case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPΓ) Δ) (fun _ => TPΓ)
        Σ Γ ci p ps mdecl idecl ptm brs.
    Proof.
      intros [wf_brs brs_ty]. constructor; [exact wf_brs|].
      eapply All2i_impl; [exact brs_ty|]. intros k cdecl br [heq h]. cbn zeta in h |- *.
      destruct h as [hw [hb hty]].
      exact (heq, (wfl_pp hw, (tpx_tp (tpp_tpx hb), tpx_tp (tpp_tpx hty)))).
    Qed.

    Lemma bt_par {Γ ci p ps mdecl idecl ptm brs} :
      case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPP) Δ) (fun _ => TPP)
        Σ Γ ci p ps mdecl idecl ptm brs ->
      forall k cdecl br, nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error brs k = Some br ->
        Ppar (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).1) br.(bbody).
    Proof.
      intros [_ brs_ty] k cdecl br hk hbr.
      destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br' [hbr' [_ [_ [hb _]]]]].
      rw hbr in hbr'. injection hbr' as <-. exact hb.2.
    Qed.

    Lemma def_types_pp {Γ mfix} :
      All (on_def_type (lift_typing1 TPP) Γ) mfix -> All (on_def_type (lift_typing1 TPΓ) Γ) mfix.
    Proof.
      intros h. apply def_types_tp. eapply All_impl; [exact h|]. intros d hd.
      eapply lift_typing_impl; [exact hd|]. intros t T. exact tpp_tpx.
    Qed.

    Lemma def_bodies_pp {Γ mfix} :
      All (on_def_body (lift_typing1 TPP) (fix_context mfix) Γ) mfix ->
      All (on_def_body (lift_typing1 TPΓ) (fix_context mfix) Γ) mfix.
    Proof.
      intros h. apply def_bodies_tp. eapply All_impl; [exact h|]. intros d hd.
      eapply lift_typing_impl; [exact hd|]. intros t T. exact tpp_tpx.
    Qed.

    Lemma def_types_par {Γ mfix} :
      All (on_def_type (lift_typing1 TPP) Γ) mfix -> All (fun d => Ppar Γ d.(dtype)) mfix.
    Proof. intros h. eapply All_impl; [exact h|]. intros d hd. exact hd.2.π2.1.2. Qed.

    Lemma def_bodies_par {Γ mfix} :
      All (on_def_body (lift_typing1 TPP) (fix_context mfix) Γ) mfix ->
      All (fun d => Ppar (Γ ,,, fix_context mfix) d.(dbody)) mfix.
    Proof. intros h. eapply All_impl; [exact h|]. intros d hd. exact hd.1.2. Qed.

    Lemma par_args Γ args w w' γ :
      All (Ppar Γ) args -> irr_agree irr w w' ->
      satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
      forallb (irr_free irr own) args ->
      sat_ctx g w γ Γ -> sat_ctx g w' γ Γ ->
      map (interp g w γ) args ≡ map (interp g w' γ) args.
    Proof.
      intros h ha hw hw' hf hγ hγ'.
      induction h as [|t args [ht] _ IH]; cbn; [reflexivity|].
      cbn in hf. apply andb_prop in hf. destruct hf as [hft hfa].
      exact (fequal2 (fun x y => x :: y) (ht w w' γ ha hw hw' hft hγ hγ') (IH hfa)).
    Qed.

    Theorem irr_parametric_aux :
      (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Ppar Γ t) ×
      (forall Γ t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> True).
    Proof.
      apply (typing_convSpec0_ind Σ (fun Γ t _ => Ppar Γ t) (fun _ _ _ _ => True)).
      all: try solve [intros; exact I].
      - (* type_Rel *)
        intros Γ n decl _ hn. constructor. intros. reflexivity.
      - (* type_Sort *)
        intros Γ s _ _. constructor. intros w w' γ ha _ _ hf _ _. cbn in hf |- *.
        rw (interp_sort_irr_free irr w w' s ha hf). reflexivity.
      - (* type_Prod *)
        intros Γ na A B s1 s2 hA hB [XB]. destruct (lift_sort hA) as [[hAty [XA]] _].
        constructor. intros w w' γ ha hw hw' hf hγ hγ'.
        cbn [irr_free] in hf. apply andb_prop in hf. destruct hf as [hfA hfB].
        have eA := XA w w' γ ha hw hw' hfA hγ hγ'.
        assert (hext : forall a, a ∈ interp g w γ A -> sat_ctx g w (scons a γ) (Γ ,, vass na s1 A)).
        { intros a h. exact (sat_ctx_vass w γ Γ na s1 A a hγ h). }
        assert (hext' : forall a, a ∈ interp g w γ A -> sat_ctx g w' (scons a γ) (Γ ,, vass na s1 A)).
        { intros a h. exact (sat_ctx_vass w' γ Γ na s1 A a hγ' (transpS (fun X => a ∈ X) eA h)). }
        assert (eB : forall a, a ∈ interp g w γ A ->
                  interp g w (scons a γ) B ≡ interp g w' (scons a γ) B).
        { intros a h. exact (XB w w' (scons a γ) ha hw hw' hfB (hext a h) (hext' a h)). }
        cbn [interp]. destruct (Sort.is_propositional s2) eqn:hs2.
        + exact (propPi_ext _ _ _ _ eA eB).
        + refine (trans (setPi_ext _ _ _ _ _ eA eB) _).
          assert (hin : forall a, a ∈ interp g w' γ A -> a ∈ interp g w γ A).
          { intros a h. exact (transpS (fun X => a ∈ X) (sym eA) h). }
          assert (hb' : forall a, a ∈ interp g w' γ A ->
                    interp g w' (scons a γ) B ⊂ 𝕍 (lvl w' (Sort.sort_of_product s1 s2))).
          { intros a h. apply product_cod_incl; [exact hs2|].
            exact (par_mem hB w' (scons a γ) hw' (hext' a (hin a h))). }
          assert (hb : forall a, a ∈ interp g w' γ A ->
                    interp g w' (scons a γ) B ⊂ 𝕍 (lvl w (Sort.sort_of_product s1 s2))).
          { intros a h. refine (transpS (fun X => X ⊂ _) (eB a (hin a h)) _).
            apply product_cod_incl; [exact hs2|].
            exact (par_mem hB w (scons a γ) hw (hext a (hin a h))). }
          apply ZFext; apply setPi_incl; try assumption; intros a _ x hx; exact hx.
      - (* type_Lambda *)
        intros Γ na A t B s1 s2 hA _ _ _ [Xt]. destruct (lift_sort hA) as [[hAty [XA]] _].
        constructor. intros w w' γ ha hw hw' hf hγ hγ'.
        cbn [irr_free] in hf. apply andb_prop in hf. destruct hf as [hfA hft].
        have eA := XA w w' γ ha hw hw' hfA hγ hγ'.
        cbn [interp]. destruct (Sort.is_propositional s2); [reflexivity|].
        apply lam_ext; [exact eA|]. intros a h.
        apply (Xt w w' (scons a γ) ha hw hw' hft).
        + exact (sat_ctx_vass w γ Γ na s1 A a hγ h).
        + exact (sat_ctx_vass w' γ Γ na s1 A a hγ' (transpS (fun X => a ∈ X) eA h)).
      - (* type_LetIn *)
        intros Γ na b B t A s sA hb _ _ _ [Xt].
        destruct (lift_sort hb) as [_ [hbty [Xb]]].
        constructor. intros w w' γ ha hw hw' hf hγ hγ'.
        cbn [irr_free] in hf. apply andb_prop in hf. destruct hf as [hf hft].
        apply andb_prop in hf. destruct hf as [hfb hfB].
        have eb := Xb w w' γ ha hw hw' hfb hγ hγ'.
        cbn [interp].
        refine (transpS (fun x => _ ≡ interp g w' (scons x γ) t) eb _).
        apply (Xt w w' _ ha hw hw' hft).
        + exact (sat_ctx_vdef w γ Γ na s b B hγ (par_mem hbty w γ hw hγ)).
        + exact (transpS (fun x => sat_ctx g w' (scons x γ) (Γ ,, vdef na s b B)) (sym eb)
                   (sat_ctx_vdef w' γ Γ na s b B hγ' (par_mem hbty w' γ hw' hγ'))).
      - (* type_App *)
        intros Γ t na A B sA sB u _ _ _ _ [Xt] _ [Xu].
        constructor. intros w w' γ ha hw hw' hf hγ hγ'.
        cbn [irr_free] in hf. apply andb_prop in hf. destruct hf as [hft hfu].
        cbn [interp]. destruct (Sort.is_propositional sB); [reflexivity|].
        exact (fequal2 app (Xt w w' γ ha hw hw' hft hγ hγ') (Xu w w' γ ha hw hw' hfu hγ hγ')).
      - (* type_Const *)
        intros Γ cst u decl _ hd hu. constructor. intros w w' γ ha _ _ hf _ _. cbn in hf |- *.
        destruct hg as [hc _]. exact (hc cst u u w w' (inst_agree_irr_free irr w w' u ha hf)).
      - (* type_Ind *)
        intros Γ ind u args mdecl idecl _ hd hu hinst.
        have hPa := ctx_inst_par hinst. apply ctx_inst_pp in hinst.
        destruct (ctx_inst_sem _ _ _ hinst) as [_ [hs]]. have hlen := ctx_inst_length hinst.
        constructor. intros w w' γ ha hw hw' hf hγ hγ'.
        cbn [irr_free] in hf. apply andb_prop in hf. destruct hf as [hfu hfa].
        have ea := par_args Γ args w w' γ hPa ha hw hw' hfa hγ hγ'.
        cbn [interp].
        refine (transpS (fun x => _ ≡ g.(g_ind) ind u w' x) ea _).
        destruct (own ind u) eqn:ho.
        + apply (hown ind u mdecl idecl w w' _ ho hd hu ha hw hw').
          * exact (ind_pars_fit ind u args mdecl idecl w γ hd hlen (hs w γ hw hγ)).
          * exact (transpS (fun x => pars_fit g mdecl _ x) (sym ea)
                     (ind_pars_fit ind u args mdecl idecl w' γ hd hlen (hs w' γ hw' hγ'))).
        + cbn in hfu. destruct hg as [_ [hi _]].
          exact (hi ind u u w w' _ (inst_agree_irr_free irr w w' u ha hfu)).
      - (* type_Construct *)
        intros Γ ind i u args mdecl idecl cdecl _ hd hu hinst.
        have hPa := ctx_inst_par hinst.
        constructor. intros w w' γ ha hw hw' hf hγ hγ'.
        cbn [irr_free] in hf. apply andb_prop in hf. destruct hf as [hfu hfa].
        have ea := par_args Γ args w w' γ hPa ha hw hw' hfa hγ hγ'.
        cbn [interp].
        refine (transpS (fun x => _ ≡ g.(g_ctor) ind i u w' x) ea _).
        destruct hg as [_ [_ [hk _]]].
        exact (hk ind i u u w w' _ (inst_agree_irr_free irr w w' u ha hfu)).
      - (* type_Case *)
        intros Γ ci p c brs indices ps mdecl idecl predctx ptm hd _ _ hcty [Xc] hsc hbt _ _.
        have hpP := sc_par hsc. have hbP := bt_par hbt. apply sc_pp in hsc. apply bt_pp in hbt.
        destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                         not_cofinite no_eta indices_eq sort_eq].
        destruct hbt as [wf_brs brs_ty].
        have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
        have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
        destruct (ind_inst_params_subst Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                    (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hcs].
        constructor. intros w w' γ ha hw hw' hf hγ hγ'.
        cbn [irr_free] in hf.
        apply andb_prop in hf. destruct hf as [hf hfb].
        apply andb_prop in hf. destruct hf as [hf hfc].
        apply andb_prop in hf. destruct hf as [hf hfr].
        apply andb_prop in hf. destruct hf as [hf hfi].
        apply andb_prop in hf. destruct hf as [hfu hfp].
        rw !interp_tCase sort_eq.
        destruct (Sort.is_propositional ps) eqn:hps; [reflexivity|].
        set (pv := map (interp g w γ) (pparams p)).
        set (cv := interp g w γ c).
        have epv : pv ≡ map (interp g w' γ) (pparams p)
          := par_args Γ (pparams p) w w' γ hpP ha hw hw' hfp hγ hγ'.
        have ecv : cv ≡ interp g w' γ c := Xc w w' γ ha hw hw' hfc hγ hγ'.
        refine (transpS (fun x => _ ≡ case_val g w' γ ci p brs x _) epv _).
        refine (transpS (fun x => _ ≡ case_val g w' γ ci p brs pv x) ecv _).
        have hcm := par_mem hcty w γ hw hγ.
        cbn [interp] in hcm. rw map_app in hcm.
        pose proof (fstS (sndS (hind_sub _ _ _ _ w _ cv hd (allowed_informative _ _ allowed_elim) hw hcm))) as hcm'.
        apply ind_sem_elim in hcm'; [|unfold pv; rw length_map; exact hpp].
        destruct hcm' as [k [bs [hcv hfit]]].
        unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
          [|destruct hfit].
        destruct hfit as [hbl [hbs _]].
        apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
        destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br [hbr [heq [hwfl _]]]].
        have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
          by (rw (All2_length heq); apply cstr_branch_context_length).
        have hpf := case_params_fit Γ _ mdecl idecl p indices w γ hd ind_inst hpp hw hγ.
        have hpvl : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_map; lia).
        set (va := subst_instance_valuation (puinst p) w) in *.
        set (va' := subst_instance_valuation (puinst p) w').
        have hva : vagree va va' := vagree_irr_free_instance irr w w' (puinst p) ha hfu.
        have htp := tagree_vagree g va va' (ptel mdecl) hg hva.
        have htc := tagree_vagree g va va' (ctel cdecl) hg hva.
        have hpf' : tsat g va' (ptel mdecl) junk pv
          := tsat_agree g va g va' _ _ _ _ htp (fun i => eqS_refl _) hpf.
        have hbs' : tsat g va' (ctel cdecl) (penv g va' mdecl pv) bs
          := tsat_agree g va g va' _ _ _ _ htc (penv_agree g va g va' mdecl pv htp) hbs.
        refine (trans (case_select w γ ci p brs mdecl idecl k cdecl br bs pv cv ps hd hk hbr hbcl hbl'
                         hps allowed_elim hcons hw hpvl hpf hbs hcv) _).
        refine (trans _ (sym (case_select w' γ ci p brs mdecl idecl k cdecl br bs pv cv ps hd hk hbr
                                hbcl hbl' hps allowed_elim hcons hw' hpvl hpf' hbs' hcv))).
        set (E := branch_env w mdecl cdecl (puinst p) pv bs γ).
        assert (eE : forall i, E i ≡ branch_env w' mdecl cdecl (puinst p) pv bs γ i).
        { intros i. unfold E, branch_env, ctx_env. destruct (i <? #|cstr_args cdecl|); [|reflexivity].
          apply (fequal (fun l => nth i l ∅)). apply map_eqS_all. intros j.
          exact (tenv_agree g va g va' _ _ _ bs htc (penv_agree g va g va' mdecl pv htp) j). }
        refine (trans _ (interp_ext g w' _ _ _ eE)).
        have hsatE := branch_env_sat w γ Γ ci mdecl idecl p br k cdecl s bs hd hk hcs heq hwfl hw hγ hbs.
        have hsatE' := branch_env_sat w' γ Γ ci mdecl idecl p br k cdecl s bs hd hk hcs heq hwfl hw' hγ'
          (transpS (fun x => tsat g va' (ctel cdecl) (penv g va' mdecl x) bs) epv hbs').
        have eE' := transpS (fun x => forall i, E i ≡ branch_env w' mdecl cdecl (puinst p) x bs γ i) epv eE.
        have hsat' := sat_ctx_ext w' _ _ E (fun i => sym (eE' i)) hsatE'.
        destruct (hbP k cdecl br hk hbr) as [hb].
        pose proof (proj1 (forallb_forall _ _) hfb) as hfb_all; clear hfb; rename hfb_all into hfb.
        exact (hb w w' E ha hw hw' (hfb br (nth_error_In _ _ hbr)) hsatE hsat').
      - (* type_Proj *)
        intros Γ p c u mdecl idecl cdecl pdecl args s hdp hu _ [Xc] hl _ _ _ hs.
        constructor. intros w w' γ ha hw hw' hf hγ hγ'. cbn [irr_free] in hf.
        have e := Xc w w' γ ha hw hw' hf hγ hγ'.
        cbn [interp]. destruct (Sort.is_propositional s); [reflexivity|].
        exact (fequal (fun x => dnth _ (psnd x)) e).
      - (* type_Fix *)
        intros Γ mfix n decl hwf hgd hn hty hbod hwfl hwff hobs.
        have hPty := def_types_par hty. have hPbod := def_bodies_par hbod.
        apply wfl_pp in hwf, hwfl. apply def_types_pp in hty. apply def_bodies_pp in hbod.
        have hobs' := All_impl hobs (fun ob h => (tpp_tpx h.1, tpp_tpx h.2)).
        destruct (hfix Γ mfix (hwf, (hgd, (hty, (hbod, (hwff, hobs')))))) as [hfu].
        have hi := nth_error_Some_length hn.
        constructor. intros w w' γ ha hw hw' hf hγ hγ'. cbn [irr_free] in hf.
        pose proof (proj1 (forallb_forall _ _) hf) as hf_all; clear hf; rename hf_all into hf.
        destruct (hfu w γ hw hγ) as [l hu]. destruct (hfu w' γ hw' hγ') as [l' hu'].
        pose proof hu as [hsl _]. pose proof hsl as [hl hs]. apply (eqS_nat_elim _ _ _ hl). intros hl'.
        assert (hty' : forall k, k < #|mfix| ->
                  nth k (fix_tys g w γ mfix) ∅ ≡ nth k (fix_tys g w' γ mfix) ∅).
        { intros k hk. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
          rw (nth_fix_tys w γ mfix k d hd) (nth_fix_tys w' γ mfix k d hd).
          destruct (All_nth_error _ _ _ _ _ hPty hd) as [h].
          have hfd := hf d (nth_error_In _ _ hd). apply andb_prop in hfd.
          exact (h w w' γ ha hw hw' (proj1 hfd) hγ hγ'). }
        assert (hmem' : forall k, k < #|mfix| -> nth k l ∅ ∈ nth k (fix_tys g w' γ mfix) ∅).
        { intros k hk. exact (transpS (fun X => _ ∈ X) (hty' k hk) (fstS (hs k hk))). }
        have hE := fix_sol_sat Γ mfix w γ l hwfl hw hγ hsl.
        assert (hE' : sat_ctx g w' (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix ++ Γ)).
        { destruct (wfl_sat Γ (fix_context mfix) hwfl) as [h]. apply (h w' _ hw').
          - refine (sat_ctx_ext w' Γ γ _ _ hγ'). intros i. unfold ctx_env. rw fix_context_length.
            destruct (Nat.ltb_spec (#|mfix| + i) #|mfix|); [lia|].
            now replace (#|mfix| + i - #|mfix|) with i by lia.
          - apply sat_ass_fix_context; [exact hl'|exact hmem']. }
        assert (hsol' : fix_sol #|mfix| (fix_tys g w' γ mfix) (fix_bods g w' γ mfix) l).
        { split; [exact hl|]. intros k hk.
          destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
          split; [exact (hmem' k hk)|].
          rw (nth_fix_bods w' γ mfix k d _ hd). refine (trans (sndS (hs k hk)) _).
          rw (nth_fix_bods w γ mfix k d _ hd).
          destruct (All_nth_error _ _ _ _ _ hPbod hd) as [h].
          have hfd := hf d (nth_error_In _ _ hd). apply andb_prop in hfd.
          exact (h w w' _ ha hw hw' (proj2 hfd) hE hE'). }
        have e := sndS hu' l hsol'.
        rw !interp_tFix. refine (trans (fix_val_eq _ _ _ n _ hu hi) _).
        refine (trans _ (sym (fix_val_eq _ _ _ n _ hu' hi))).
        exact (fequal (fun l => nth n l ∅) (sym e)).
      - (* type_CoFix *)
        intros Γ mfix n decl hwf hgd hn hty hbod hwfl hwff. exfalso.
        apply wfl_pp in hwf. apply def_types_pp in hty. apply def_bodies_pp in hbod.
        exact (hcofix Γ mfix (hwf, (hgd, (hty, (hbod, hwff))))).
      - (* type_Prim *)
        intros. exfalso. match goal with h : primitive_constant _ _ = Some _ |- _ =>
          rw (primitive_free_constant _ _ hfree) in h; discriminate h end.
      - (* type_Conv *)
        intros Γ t A B s _ Xt _ _ _ _. exact Xt.
      - (* type_Up *)
        intros Γ A s s' _ XA _ _. exact XA.
      - (* type_Raise *)
        intros Γ t A s s' _ Xt _ _ _ _. exact Xt.
      - (* type_Lower *)
        intros Γ t A s s' _ Xt _ _ _ _. exact Xt.
      - (* type_UpA *)
        intros Γ na sA sB A B s s' sT sU f _ _ Xf. intros. exact Xf.
      - (* type_Nat *)
        intros Γ key value md view _ _.
        constructor. intros w w' γ ha hw hw' hf hγ hγ'. cbn [interp].
        apply interp_native_ext. intros k args.
        destruct hg as [_ [_ [hk _]]].
        exact (hk (mkInd key 0) k [] [] w w' args
          (inst_agree_irr_free irr w w' [] ha eq_refl)).
      - (* type_Str: the literal is its expansion *)
        intros Γ n p e _ _ [Xe] _ _. constructor.
        intros w w' γ ha hw hw' hf hγ hγ'. cbn [interp irr_free] in hf |- *.
        apply andb_true_iff in hf as [_ hf].
        exact (Xe w w' γ ha hw hw' hf hγ hγ').
    Qed.

    Theorem irr_parametric : par_stmt Σ g irr own.
    Proof. intros Γ t T w w' γ h. destruct (irr_parametric_aux.1 Γ t T h) as [hp]. exact (hp w w' γ). Qed.
  End Parametric.

  (** Soundness and parametricity together, for the places that establish
      the hypotheses of this section once. *)
  Definition sound_par : Type :=
    ((forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Γ t T) ×
     (forall Γ t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Γ t u A)) ×
    (forall irr own, own_stmt Σ g irr own -> Box (par_stmt Σ g irr own)).

  Corollary model_sound_par : sound_par.
  Proof. split; [exact model_sound_pty|]. intros irr own hown. constructor. exact (irr_parametric irr own hown). Qed.

End Sound.

(** ** Telescopes at two valuations that agree outside the irrelevant levels *)
Section ParTel.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).
Context (irr : nat -> bool) (own : inductive -> Instance.t -> bool).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).
Context (hpar : par_stmt Σ g irr own).

Lemma par_mem' {Γ t T} : Σ ⨾ Γ ⊢ t : T ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    interp g v γ t ∈ interp g v γ T.
Proof. intros h. destruct (hsnd Γ t T h) as [_ [hm _]]. exact hm. Qed.

(** *** Telescopes

    A telescope whose assumptions' types and whose bodies are typed
    over [Γ]: the two readings of it the model makes, the values that
    fit it and the assignment those values make, are those at the
    other valuation. *)
Fixpoint tyctx (Γ Δ : context) : Type :=
  match Δ with
  | [] => unit
  | d :: Δ' =>
    tyctx Γ Δ' ×
    match d.(decl_body) with
    | Some b => Σ ;;; Γ ,,, Δ' |- b : d.(decl_type)
    | None => ∑ s, Σ ;;; Γ ,,, Δ' |- d.(decl_type) : tSort s
    end
  end.

Lemma tyctx_of_sorts Γ Δ us : sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> tyctx Γ Δ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn; [intros _; exact tt| |].
  - intros [hΔ hj]. split; [exact (IH _ hΔ)|]. exact (snd (lift_sort hj)).
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hj _]]. split; [exact (IH _ hΔ)|].
    exact (_; fst (lift_sort hj)).
Qed.

Lemma tyctx_of_wfl Δ : All_local_env (lift_typing typing Σ) Δ -> tyctx [] Δ.
Proof.
  induction 1 as [|Δ na s t hΔ IH hj|Δ na s b t hΔ IH hj]; cbn; [exact tt| |].
  - split; [exact IH|]. rw app_context_nil_l. exact (_; fst (lift_sort hj)).
  - split; [exact IH|]. rw app_context_nil_l. exact (snd (lift_sort hj)).
Qed.

Lemma tyctx_sat Γ Δ : tyctx Γ Δ ->
  forall v E, satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ass g v E Δ -> sat_ctx g v E (Δ ++ Γ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH]; cbn.
  - intros _ v E _ h _. exact h.
  - intros [hΔ hb] v E hv hΓ [hs hbe].
    have hrest := IH hΔ v (fun n => E (S n)) hv hΓ hs.
    split; [exact hrest|].
    pose proof (par_mem' hb v _ hv hrest) as hmv.
    split; [exact (transpS (fun x => x ∈ _) (sym hbe) hmv)|exact hbe].
  - intros [hΔ _] v E hv hΓ [hs hm].
    split; [exact (IH hΔ v _ hv hΓ hs)|split; [exact hm|exact ttS]].
Qed.

Lemma tyctx_tenv_sat Γ Δ v γ bs :
  tyctx Γ Δ -> satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  tsat g v (List.rev Δ) γ bs -> sat_ctx g v (tenv g v (List.rev Δ) γ bs) (Δ ++ Γ).
Proof.
  intros hΔ hv hγ hs. apply (tyctx_sat Γ Δ hΔ v _ hv); [|exact (tsat_sat_ass g v Δ γ bs hs)].
  apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym.
  have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'.
Qed.

Definition irr_free_bodies (Δ : context) : bool :=
  forallb (fun d => option_default (irr_free irr own) d.(decl_body) true) Δ.

Lemma irr_free_context_bodies Δ : irr_free_context irr own Δ -> irr_free_bodies Δ.
Proof.
  induction Δ as [|d Δ IH]; cbn; [reflexivity|]. intros h. apply andb_prop in h. destruct h as [hd hΔ].
  unfold irr_free_decl in hd. apply andb_prop in hd. destruct hd as [_ hb].
  unfold irr_free_bodies in IH. now rw hb (IH hΔ).
Qed.

(** The assignment a telescope's values make reads the bodies only. *)
Lemma tyctx_tenv Γ Δ w w' γ γ' bs :
  tyctx Γ Δ -> irr_agree irr w w' ->
  satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
  irr_free_bodies Δ -> (forall i, γ i ≡ γ' i) -> sat_ctx g w γ Γ -> sat_ctx g w' γ' Γ ->
  tsat g w (List.rev Δ) γ bs -> tsat g w' (List.rev Δ) γ' bs ->
  forall i, tenv g w (List.rev Δ) γ bs i ≡ tenv g w' (List.rev Δ) γ' bs i.
Proof.
  intros hΔ ha hw hw' hf eγ hγ hγ'. induction Δ as [|d Δ IH]; cbn [List.rev]; [intros _ _; exact eγ|].
  destruct hΔ as [hΔ hd]. cbn in hf. apply andb_prop in hf. destruct hf as [hfd hfΔ].
  intros hs hs'. apply tsat_app in hs, hs'. destruct hs as [hs1 _]. destruct hs' as [hs1' _].
  have eE := IH hΔ hfΔ hs1 hs1'. intros i.
  refine (trans (tenv_app g w _ _ _ _ i) (trans _ (sym (tenv_app g w' _ _ _ _ i)))).
  have hE := tyctx_tenv_sat Γ Δ w γ bs hΔ hw hγ hs1.
  have hE' := sat_ctx_ext g w' _ _ _ (fun i => sym (eE i)) (tyctx_tenv_sat Γ Δ w' γ' bs hΔ hw' hγ' hs1').
  set (E := tenv g w (List.rev Δ) γ bs) in *. set (E' := tenv g w' (List.rev Δ) γ' bs) in *.
  cbn. destruct (decl_body d) as [b|]; cbn in hfd |- *.
  - apply scons_ext; [|exact eE].
    exact (trans (hpar _ b _ w w' E hd ha hw hw' hfd hE hE') (interp_ext g w' b E E' eE)).
  - apply scons_ext; [reflexivity|exact eE].
Qed.

(** The values that fit a telescope whose types pass the check fit it
    at the other valuation. *)
Lemma tyctx_tsat Γ Δ w w' γ γ' bs :
  tyctx Γ Δ -> irr_agree irr w w' ->
  satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
  irr_free_context irr own Δ -> (forall i, γ i ≡ γ' i) -> sat_ctx g w γ Γ -> sat_ctx g w' γ' Γ ->
  tsat g w (List.rev Δ) γ bs -> tsat g w' (List.rev Δ) γ' bs.
Proof.
  intros hΔ ha hw hw' hf eγ hγ hγ'. induction Δ as [|d Δ IH]; cbn [List.rev]; [intros _; exact ttS|].
  destruct hΔ as [hΔ hd]. cbn in hf. apply andb_prop in hf. destruct hf as [hfd hfΔ].
  unfold irr_free_decl in hfd. apply andb_prop in hfd. destruct hfd as [hft _].
  intros hs. apply tsat_app in hs. destruct hs as [hs1 hs2].
  have hs1' := IH hΔ hfΔ hs1. apply tsat_app. split; [exact hs1'|].
  have eE := tyctx_tenv Γ Δ w w' γ γ' bs hΔ ha hw hw' (irr_free_context_bodies Δ hfΔ) eγ hγ hγ' hs1 hs1'.
  have hE := tyctx_tenv_sat Γ Δ w γ bs hΔ hw hγ hs1.
  have hE' := sat_ctx_ext g w' _ _ _ (fun i => sym (eE i)) (tyctx_tenv_sat Γ Δ w' γ' bs hΔ hw' hγ' hs1').
  set (E := tenv g w (List.rev Δ) γ bs) in *. set (E' := tenv g w' (List.rev Δ) γ' bs) in *.
  cbn in hs2 |- *. destruct (decl_body d) as [b|]; [exact ttS|].
  destruct hd as [s hd]. destruct hs2 as [hm _]. split; [|exact ttS].
  refine (transpS (fun X => _ ∈ X) _ hm).
  exact (trans (hpar _ _ _ w w' E hd ha hw hw' hft hE hE') (interp_ext g w' _ E E' eE)).
Qed.

(** The instance of a telescope typed term by term. *)
Lemma ctx_inst_typed_par Γ args Δ w w' γ :
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ args Δ -> irr_agree irr w w' ->
  satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
  forallb (irr_free irr own) args -> sat_ctx g w γ Γ -> sat_ctx g w' γ Γ ->
  map (interp g w γ) args ≡ map (interp g w' γ) args.
Proof.
  intros h ha hw hw' hf hγ hγ'.
  induction h as [|na s t i inst Δ hi _ IH|na s b t inst Δ _ IH]; cbn; [reflexivity| |exact (IH hf)].
  cbn in hf. apply andb_prop in hf. destruct hf as [hft hfa].
  exact (fequal2 (fun x y => x :: y) (hpar _ _ _ w w' γ hi.1 ha hw hw' hft hγ hγ') (IH hfa)).
Qed.

(** A constructor's values that fit its telescope at one valuation fit it at
    the other, at parameters whose assignments agree. *)
Lemma ctor_fits_par mdecl idecl k cdecl cunivs Δi w w' pv iv bs :
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  sorts_local_ctx (lift_typing typing) Σ mdecl.(ind_params) cdecl.(cstr_args) cunivs ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (mdecl.(ind_params) ,,, cdecl.(cstr_args))
    cdecl.(cstr_indices) Δi ->
  irr_agree irr w w' ->
  satisfies w (global_ext_constraints Σ) -> satisfies w' (global_ext_constraints Σ) ->
  irr_free_context irr own cdecl.(cstr_args) -> forallb (irr_free irr own) cdecl.(cstr_indices) ->
  (forall i, penv g w mdecl pv i ≡ penv g w' mdecl pv i) ->
  sat_ctx g w (penv g w mdecl pv) mdecl.(ind_params) ->
  sat_ctx g w' (penv g w' mdecl pv) mdecl.(ind_params) ->
  ctor_fits g w mdecl idecl pv iv k bs -> ctor_fits g w' mdecl idecl pv iv k bs.
Proof.
  intros hk hargs hidx ha hw hw' hfa hfi ep hp hp'. unfold ctor_fits. rw hk.
  intros [hl [hbs hi]]. have hΔ := tyctx_of_sorts _ _ _ hargs.
  have hbs' := tyctx_tsat _ _ w w' _ _ bs hΔ ha hw hw' hfa ep hp hp' hbs.
  split; [exact hl|split; [exact hbs'|]]. refine (trans (sym _) hi).
  have eE := tyctx_tenv _ _ w w' _ _ bs hΔ ha hw hw' (irr_free_context_bodies _ hfa) ep hp hp' hbs hbs'.
  have hE := tyctx_tenv_sat _ _ w _ bs hΔ hw hp hbs.
  have hE' := sat_ctx_ext g w' _ _ _ (fun i => sym (eE i)) (tyctx_tenv_sat _ _ w' _ bs hΔ hw' hp' hbs').
  unfold cindices, ctel.
  refine (trans (ctx_inst_typed_par _ _ _ w w' _ hidx ha hw hw' hfi hE hE') _).
  exact (map_interp_env g w' _ _ _ eE).
Qed.
End ParTel.

(** ** The boundary records

    The hypotheses of [Sound], grouped: [const_interp] (constants and
    quotients), [ind_fix_interp] (every inductive type, its constructors,
    case and projections, and every accepted block of fixpoints has an
    interpretation; the premises of an accepted cofixpoint never hold) and
    [decl_facts] (syntactic facts about the declarations).  No positivity
    criterion and no concrete guard occur; [gc] is the abstract guard class
    [typing] is parametrised by. *)
Section Rec.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).

(** Constants and quotients: the section hypotheses of [Sound] on them. *)
Record const_interp : Type := {
  ci_const : forall c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext Σ cb.(cst_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    g.(g_const) c u v ∈ interp g v γ (subst_instance u cb.(cst_type));
  ci_delta : forall c cb b u v γ, declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    g.(g_const) c u v ≡ interp g v γ (subst_instance u b);
  ci_quot : forall c cb k u v, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    g.(g_const) c u v ≡ quot_val g (subst_instance_valuation u v) k cb.(cst_type);
  ci_quot_ty : forall c cb k, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    exists q m e, cb.(cst_type) = quot_type q m e k;
  ci_quot_lift : forall c cb u v, declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    lift_ok g (subst_instance_valuation u v) cb.(cst_type) }.

(** The owner's record: every inductive type (its type, constructors,
    case, projections) and every accepted (co)fixpoint has an
    interpretation.  No positivity or concrete guard notion occurs; [gc]
    is the abstract guard class [typing] is parametrised by. *)
Record ind_fix_interp : Type := {
  (* inductive types *)
  ri_ind : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args;
  ri_ind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) ->
    x ∈ g.(g_ind) ind u v args ->
    pars_fit g mdecl (subst_instance_valuation u v) args ∧ x ∈ ind_sem g mdecl idecl u v args ∧
    projs_ok idecl x;
  ri_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl -> consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort));
  ri_var : forall ind mdecl idecl vr u u' v args, declared_inductive Σ ind mdecl idecl ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    satisfies v (global_ext_constraints Σ) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    pars_fit g mdecl (subst_instance_valuation u' v) args ->
    g.(g_ind) ind u v args ≡ g.(g_ind) ind u' v args;
  (* constructors and case *)
  ri_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args;
  ri_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv;
  ri_small : forall ind mdecl idecl k cdecl u v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    tsmall g (subst_instance_valuation u v) (lvl (subst_instance_valuation u v) idecl.(ind_sort))
      (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv);
  ri_single_args : forall ind mdecl idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    all_in (fun x => x ≡ ∅) bs;
  (* projections *)
  ri_field_prop : forall ind mdecl idecl cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    nth j bs ∅ ≡ ∅;
  (* accepted fixpoints and cofixpoints *)
  ri_fix : forall Γ mfix, fix_prems Σ g Γ mfix ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))));
  ri_cofix : forall Γ mfix, cofix_prems Σ g Γ mfix -> False }.

(** Syntactic facts about the declarations (they hold of every declaration
    the kernel accepts; no model content, no positivity, no guard). *)
Record decl_facts : Type := {
  df_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  df_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  df_irr_prop : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  df_proj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  df_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  df_free : PrimitiveFree Σ }.

(** Core soundness from the three records: a repackaging of
    [model_sound_par]. *)
Theorem model_sound_rec :
  genv_ok g -> const_interp -> decl_facts -> ind_fix_interp -> sound_par Σ g.
Proof.
  intros hg [] [] [].
  apply (model_sound_par Σ g hg); assumption.
Qed.

End Rec.

End ModelSound.
