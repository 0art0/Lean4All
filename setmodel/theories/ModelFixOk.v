(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICReflect PCUICContextSubst PCUICUnivSubst PCUICSigmaCalculus.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelFix.

(** * The blocks of fixpoints the kernel accepts have unique solutions

    The kernel accepts a block of fixpoints when its definitions have the
    shape of the minor premises of a recursor ([PCUICFixShape]), and asks
    for the typing of each branch with its recursive calls replaced by
    induction hypotheses.  This file reads the shape off the syntax, and
    builds the solution of the block from the soundness of these typings:
    by a recursion on the values of the inductive type ([ModelFix.fix_sol_rec])
    when the definitions are into types, and as the one proof [∅] of each
    definition ([ModelFix.fix_sol_prop]) when they are into propositions. *)

Module ModelFixOk (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Import L.

Set Default Goal Selector "!".

(** ** The products and abstractions of a shape *)

Lemma strip_prods_S m t Δ T : not_up t -> FixShape.strip_prods (S m) t = Some (Δ, T) ->
  ∑ na sA sB A B Δ', (t = tProd na sA sB A B) × (FixShape.strip_prods m B = Some (Δ', T)) ×
    (Δ = Δ' ++ [vass na sA A]).
Proof.
  destruct t; cbn; try discriminate; try contradiction; intros _.
  destruct (FixShape.strip_prods m t2) as [[Δ' T']|] eqn:e; cbn; [|discriminate].
  intros h. injection h as <- <-. eexists _, _, _, _, _, _. split; [reflexivity|]. split; [exact e|reflexivity].
Qed.

Lemma strip_prods_length m t Δ T : FixShape.strip_prods m t = Some (Δ, T) -> #|Δ| = m.
Proof.
  induction m as [|m IH] in t, Δ |- *; [cbn; intros h; now injection h as <- _|].
  up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
  rw length_app (IH _ _ h'). cbn. lia.
Qed.

Lemma strip_prods_add m m' t Δ T Δ' T' :
  FixShape.strip_prods m t = Some (Δ, T) -> FixShape.strip_prods m' T = Some (Δ', T') ->
  FixShape.strip_prods (m + m') t = Some (Δ' ++ Δ, T').
Proof.
  induction m as [|m IH] in t, Δ |- *.
  - cbn. intros h. injection h as <- <-. now rw app_nil_r.
  - up_induct t. intros h h'. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ0 & -> & h0 & ->).
    cbn. rw (IH _ _ h0 h'). cbn. now rw app_assoc.
Qed.

Lemma strip_prods_s_strip m t s Δ T s' :
  FixShape.strip_prods_s m t s = Some (Δ, T, s') -> FixShape.strip_prods m t = Some (Δ, T).
Proof.
  induction m as [|m IH] in t, s, Δ, s' |- *; [cbn; intros h; now injection h as <- <- _|].
  up_induct t. destruct t; cbn; try discriminate; try (exfalso; exact nu).
  destruct (FixShape.strip_prods_s m t2 sB) as [[[Δ0 T0] s0]|] eqn:e; cbn; [|discriminate].
  intros h. injection h as <- <- _. now rw (IH _ _ _ _ e).
Qed.

Lemma strip_lambdas_add m m' t b c :
  FixShape.strip_lambdas m t = Some b -> FixShape.strip_lambdas m' b = Some c ->
  FixShape.strip_lambdas (m + m') t = Some c.
Proof.
  induction m as [|m IH] in t |- *; [cbn; intros h; now injection h as <-|].
  destruct t; cbn; try discriminate. exact (IH _).
Qed.

Lemma peel_lambdas_strip t n c : FixShape.peel_lambdas t = (n, c) -> FixShape.strip_lambdas n t = Some c.
Proof.
  induction t in n, c |- *; cbn; try (intros h; injection h as <- <-; reflexivity).
  intros h. have IH := IHt3 (FixShape.peel_lambdas t3).1 (FixShape.peel_lambdas t3).2.
  destruct (FixShape.peel_lambdas t3) as [n' c']. injection h as <- <-.
  cbn. exact (IH eq_refl).
Qed.

(** What [def_shape] checks of a definition.  The check reads the type of
    the recursive argument through its head lifts: [sf_strip] takes apart the
    first [rarg] products, the next one is [sf_T] up to its head lifts, and
    its domain [sf_X] is the inductive type up to its own head lifts. *)
Record shape_facts (Σ : global_env) (d : def sort term) (sh : FixShape.fix_def_shape) : Type := {
  sf_mdecl : mutual_inductive_body;
  sf_na : aname; sf_sA : sort; sf_args : list term; sf_Δ : context;
  sf_sA0 : sort; sf_X : term; sf_T : term;
  sf_lookup : lookup_env Σ sh.(FixShape.fs_ind).(inductive_mind) = Some (InductiveDecl sf_mdecl);
  sf_tele : sh.(FixShape.fs_tele) = vass sf_na sf_sA (tInd sh.(FixShape.fs_ind) sh.(FixShape.fs_u) sf_args) :: sf_Δ;
  sf_strip : FixShape.strip_prods d.(rarg) d.(dtype) = Some (sf_Δ, sf_T);
  sf_Tup : strip_up sf_T = tProd sf_na sf_sA0 sh.(FixShape.fs_sB) sf_X sh.(FixShape.fs_B);
  sf_Xup : FixShape.strip_up_s sf_X sf_sA0 = (tInd sh.(FixShape.fs_ind) sh.(FixShape.fs_u) sf_args, sf_sA);
  sf_stripB : FixShape.strip_prods (S d.(rarg)) d.(dtype) = Some (vass sf_na sf_sA0 sf_X :: sf_Δ, sh.(FixShape.fs_B));
  sf_rest : FixShape.strip_prods_s #|sh.(FixShape.fs_rest)| sh.(FixShape.fs_B) sh.(FixShape.fs_sB) =
    Some (sh.(FixShape.fs_rest), sh.(FixShape.fs_core), sh.(FixShape.fs_score));
  sf_Δlen : #|sf_Δ| = d.(rarg);
  sf_nup : sh.(FixShape.fs_nup) = FixShape.uniform_prefix sh.(FixShape.fs_ind).(inductive_mind) sf_mdecl;
  sf_npars : sf_mdecl.(ind_npars) <= #|sf_args|;
  sf_nidx : sh.(FixShape.fs_nidx) = #|sf_args| - sh.(FixShape.fs_nup);
  sf_nidxT : sh.(FixShape.fs_nidxT) = #|sf_args| - sf_mdecl.(ind_npars);
  sf_nidx_le : sh.(FixShape.fs_nidx) <= d.(rarg);
  sf_idx : map PCUICInductiveRenaming.strip_lifts (skipn sh.(FixShape.fs_nup) sf_args) = List.rev (map tRel (seq 0 sh.(FixShape.fs_nidx)));
  sf_nfixed : sh.(FixShape.fs_nfixed) = d.(rarg) - sh.(FixShape.fs_nidx);
  sf_fixed : sh.(FixShape.fs_fixed) = skipn sh.(FixShape.fs_nidx) sf_Δ;
  sf_pars : sh.(FixShape.fs_pars) =
    map (lift0 (S #|sh.(FixShape.fs_rest)|)) (firstn sf_mdecl.(ind_npars) sf_args);
  sf_body : FixShape.strip_lambdas (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dbody) =
    Some (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs));
  sf_ci : sh.(FixShape.fs_ci).(ci_ind) = sh.(FixShape.fs_ind) }.

Lemma strip_prods_s_length m t s Δ T s' : FixShape.strip_prods_s m t s = Some (Δ, T, s') -> #|Δ| = m.
Proof. intros h. exact (strip_prods_length _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ h)). Qed.

Section ShapeFacts.
Local Arguments FixShape.strip_lambdas : simpl never.
Local Arguments FixShape.strip_prods_s : simpl never.

Lemma def_shape_facts Σ d sh : FixShape.def_shape Σ d = Some sh -> shape_facts Σ d sh.
Proof.
  unfold FixShape.def_shape, FixShape.def_shape_lk, FixShape.lookup_ind.
  destruct (FixShape.strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:hs; cbn; [|discriminate].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | native_ind native_value ] eqn:hT; try discriminate.
  destruct (FixShape.strip_up_s X sA0) as [X' sA] eqn:hX.
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | native_ind native_value ]; try discriminate.
  destruct (lookup_env Σ (inductive_mind ind)) as [[|mdecl]|] eqn:hl; cbn; try discriminate.
  set (P := FixShape.uniform_prefix (inductive_mind ind) mdecl).
  destruct ((ind_npars mdecl <=? #|args|) && (#|args| - P <=? rarg d) &&
            (map PCUICInductiveRenaming.strip_lifts (skipn P args) == List.rev (map tRel (seq 0 (#|args| - P)))))
    eqn:hc; [|discriminate].
  apply andb_prop in hc as [hc hc3]. apply andb_prop in hc as [hc1 hc2].
  apply Nat.leb_le in hc1, hc2. apply eqb_eq in hc3.
  destruct (FixShape.strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:hb; cbn; [|discriminate].
  destruct (FixShape.peel_lambdas body) as [nrest core] eqn:hp.
  destruct (FixShape.strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:hr; cbn; [|discriminate].
  destruct core as [| | | | | | | | | | | |ci p c brs| | | | | | native_ind native_value ]; try discriminate.
  destruct c as [i| | | | | | | | | | | | | | | | | | native_ind native_value ]; try discriminate.
  destruct ((i =? nrest) && (ci_ind ci == ind)) eqn:hi; [|discriminate].
  apply andb_prop in hi as [hi1 hi2]. apply Nat.eqb_eq in hi1. apply eqb_eq in hi2. subst i.
  destruct (_ && FixShape.sorted_prods _ _ _ && FixShape.indices_ok _ _ _ _ _ _); [|discriminate].
  intros h. injection h as <-.
  have hrl := strip_prods_s_length _ _ _ _ _ _ hr. subst nrest.
  unshelve econstructor; [exact mdecl|exact na|exact sA|exact args|exact Δ|exact sA0|exact X|exact T|..];
    cbn; try reflexivity; try assumption.
  - have h1 : FixShape.strip_prods 1 T = Some ([vass na sA0 X], B) by (cbn; rw hT; reflexivity).
    have h2 := strip_prods_add _ 1 _ _ _ _ _ hs h1.
    now rw Nat.add_1_r in h2.
  - exact (strip_prods_length _ _ _ _ hs).
  - exact (strip_lambdas_add _ _ _ _ _ hb (peel_lambdas_strip _ _ _ hp)).
Qed.
End ShapeFacts.

Lemma sf_nup_le Σ d sh (sf : shape_facts Σ d sh) : sh.(FixShape.fs_nup) <= (sf_mdecl _ _ _ sf).(ind_npars).
Proof. rw (sf_nup _ _ _ sf). apply FixShape.uniform_prefix_le. Qed.

Lemma rev_tRel_seq_skipn a b :
  skipn b (List.rev (map tRel (seq 0 (a + b)))) = List.rev (map tRel (seq 0 a)).
Proof.
  rw seq_app map_app List.rev_app_distr. apply skipn_all_app_eq.
  rw List.length_rev length_map length_seq. reflexivity.
Qed.

(** The arguments of the type of the recursive argument after the
    parameters are the variables of the indices, the innermost of [Δ_idx]. *)
Lemma sf_idxT Σ d sh (sf : shape_facts Σ d sh) :
  map PCUICInductiveRenaming.strip_lifts (skipn (sf_mdecl _ _ _ sf).(ind_npars) (sf_args _ _ _ sf)) =
  List.rev (map tRel (seq 0 sh.(FixShape.fs_nidxT))).
Proof.
  have hle := sf_nup_le _ _ _ sf. have hn := sf_npars _ _ _ sf.
  replace (ind_npars (sf_mdecl _ _ _ sf)) with
    ((ind_npars (sf_mdecl _ _ _ sf) - sh.(FixShape.fs_nup)) + sh.(FixShape.fs_nup)) by lia.
  rw -(List.skipn_skipn _ (FixShape.fs_nup sh)) map_skipn (sf_idx _ _ _ sf).
  replace sh.(FixShape.fs_nidx) with (sh.(FixShape.fs_nidxT) + (ind_npars (sf_mdecl _ _ _ sf) - sh.(FixShape.fs_nup))).
  2:{ rw (sf_nidx _ _ _ sf) (sf_nidxT _ _ _ sf). lia. }
  apply rev_tRel_seq_skipn.
Qed.

(** The lifts at the head of a type do not change its meaning, before or
    after a renaming. *)
Lemma interp_lift_strip_up g v γ n k t :
  interp g v γ (lift n k (strip_up t)) = interp g v γ (lift n k t).
Proof. induction t; try reflexivity. exact IHt. Qed.

(** The same through the lifts of both kinds, which the guard strips from
    the indices it compares with variables (TO_REVIEW note 92). *)
Lemma interp_lift_strip_lifts g v γ n k t :
  interp g v γ (lift n k (PCUICInductiveRenaming.strip_lifts t)) = interp g v γ (lift n k t).
Proof. induction t; try reflexivity; [exact IHt|exact IHt2]. Qed.

(** The domain of the recursive argument means the inductive type. *)
Lemma sf_X_interp Σ d sh (sf : shape_facts Σ d sh) g v γ :
  interp g v γ (sf_X _ _ _ sf) =
  interp g v γ (tInd sh.(FixShape.fs_ind) sh.(FixShape.fs_u) (sf_args _ _ _ sf)).
Proof.
  have e := FixShape.strip_up_s_fst (sf_X _ _ _ sf) (sf_sA0 _ _ _ sf).
  rw (sf_Xup _ _ _ sf) in e. cbn in e. rw e. symmetry. apply interp_strip_up.
Qed.

(** ** The obligations of a block *)

Lemma map_option_out_nth {A B} (f : A -> option B) l l' i a :
  map_option_out (map f l) = Some l' -> nth_error l i = Some a ->
  ∑ b, (f a = Some b) × (nth_error l' i = Some b).
Proof.
  intros h hi. have h2 := map_option_out_map_inv _ _ _ h. clear h.
  induction h2 as [|x y l l' hxy _ IH] in i, hi |- *; [destruct i; discriminate|].
  destruct i as [|i]; cbn in hi |- *.
  - injection hi as <-. exact (y; (hxy, eq_refl)).
  - exact (IH _ hi).
Qed.

Lemma map_option_out_mapi_rec_nth {A B} (f : nat -> A -> option B) l : forall n l' i a,
  map_option_out (mapi_rec f l n) = Some l' -> nth_error l i = Some a ->
  ∑ b, (f (n + i)%nat a = Some b) × (nth_error l' i = Some b).
Proof.
  induction l as [|x l IH]; intros n l' i a h hi; [destruct i; discriminate|].
  cbn in h. destruct (f n x) as [y|] eqn:hy; [|discriminate].
  destruct (map_option_out (mapi_rec f l (S n))) as [l''|] eqn:hl; [|discriminate].
  injection h as <-. destruct i as [|i]; cbn in hi |- *.
  - injection hi as <-. rw Nat.add_0_r. exact (y; (hy, eq_refl)).
  - destruct (IH _ _ _ _ hl hi) as [b [hb hn]]. rw Nat.add_succ_r. exact (b; (hb, hn)).
Qed.

Lemma map_option_out_mapi_nth {A B} (f : nat -> A -> option B) l l' i a :
  map_option_out (mapi f l) = Some l' -> nth_error l i = Some a ->
  ∑ b, (f i a = Some b) × (nth_error l' i = Some b).
Proof. intros h hi. exact (map_option_out_mapi_rec_nth f l 0 l' i a h hi). Qed.

Lemma nth_error_combine {A B} (l1 : list A) (l2 : list B) i a b :
  nth_error l1 i = Some a -> nth_error l2 i = Some b -> nth_error (combine l1 l2) i = Some (a, b).
Proof.
  induction l1 as [|x l1 IH] in l2, i |- *; [destruct i; discriminate|].
  destruct l2 as [|y l2]; [destruct i; discriminate|].
  destruct i as [|i]; cbn; [intros h1 h2; injection h1 as <-; injection h2 as <-; reflexivity|].
  exact (IH _ _).
Qed.

Lemma All_concat_nth {A} (P : A -> Type) (l : list (list A)) i l' :
  All P (concat l) -> nth_error l i = Some l' -> All P l'.
Proof.
  induction l as [|x l IH] in i |- *; [destruct i; discriminate|].
  cbn. intros h. destruct (All_app h) as [h1 h2].
  destruct i as [|i]; cbn; [intros e; injection e as <-; exact h1|exact (IH _ h2)].
Qed.

(** The predicate of the obligations of a definition: the match's, at the
    motive [fun Δ_idx x => B'] of the definition. *)
Definition ob_pred (sh : FixShape.fix_def_shape) (inds' : list term) : predicate term :=
  {| pparams := sh.(FixShape.fs_pars); pindices := inds'; psort := sh.(FixShape.fs_score);
     puinst := sh.(FixShape.fs_p).(puinst); pcontext := sh.(FixShape.fs_p).(pcontext);
     preturn := FixShape.motive_return sh.(FixShape.fs_nidxT) #|sh.(FixShape.fs_rest)| sh.(FixShape.fs_core) |}.

(** What [def_obligations] checks of a definition, and the obligations of its
    branches. *)
Record def_facts (kn : kername) (mdecl : mutual_inductive_body) (nfix : nat)
    (shapes : list FixShape.fix_def_shape) (sh : FixShape.fix_def_shape) (obk : list fix_obligation) : Type := {
  df_idecl : one_inductive_body;
  df_inds : list term;
  df_nth : nth_error mdecl.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some df_idecl;
  df_kelim : df_idecl.(ind_kelim) <> None;
  df_wfp : wf_predicateb mdecl df_idecl sh.(FixShape.fs_p);
  df_wfb : wf_branchesb df_idecl sh.(FixShape.fs_brs);
  df_pars : map_option_out (map (FixShape.abstract (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|) nfix 0
      FixShape.no_call 0 []) sh.(FixShape.fs_p).(pparams)) = Some sh.(FixShape.fs_pars);
  df_u : sh.(FixShape.fs_p).(puinst) = sh.(FixShape.fs_u);
  df_pctx : #|sh.(FixShape.fs_p).(pcontext)| = S sh.(FixShape.fs_nidxT);
  df_psort : Sort.is_propositional sh.(FixShape.fs_p).(psort) = Sort.is_propositional sh.(FixShape.fs_score);
  df_obs : forall c cdecl br, nth_error df_idecl.(ind_ctors) c = Some cdecl ->
    nth_error sh.(FixShape.fs_brs) c = Some br ->
    ∑ ob, (FixShape.branch_obligation kn mdecl df_idecl nfix shapes sh (ob_pred sh df_inds) c cdecl br = Some ob) ×
      (nth_error obk c = Some ob) }.

Lemma def_obligations_facts kn mdecl nfix shapes sh obk :
  FixShape.def_obligations kn mdecl nfix shapes sh = Some obk -> def_facts kn mdecl nfix shapes sh obk.
Proof.
  unfold FixShape.def_obligations.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind (FixShape.fs_ind sh))) as [idecl|] eqn:hi;
    cbn; [|discriminate].
  destruct (match ind_kelim idecl with Some _ => true | None => false end &&
            wf_predicateb mdecl idecl (FixShape.fs_p sh) && wf_branchesb idecl (FixShape.fs_brs sh)) eqn:hc;
    [|discriminate].
  apply andb_prop in hc as [hc hwb]. apply andb_prop in hc as [hk hwp].
  destruct (map_option_out (map (FixShape.abstract _ nfix 0 FixShape.no_call 0 []) (pparams (FixShape.fs_p sh))))
    as [pars'|] eqn:hp; cbn; [|discriminate].
  destruct (map_option_out (map (FixShape.abstract _ nfix 0 FixShape.no_call 0 []) (pindices (FixShape.fs_p sh))))
    as [inds'|] eqn:hx; cbn; [|discriminate].
  destruct ((pars' == FixShape.fs_pars sh) && (puinst (FixShape.fs_p sh) == FixShape.fs_u sh) &&
            (#|pcontext (FixShape.fs_p sh)| =? S (FixShape.fs_nidxT sh)) &&
            (Sort.is_propositional (psort (FixShape.fs_p sh)) == Sort.is_propositional (FixShape.fs_score sh)))
    eqn:hc; [|discriminate].
  apply andb_prop in hc as [hc h4]. apply andb_prop in hc as [hc h3]. apply andb_prop in hc as [h1 h2].
  apply eqb_eq in h1, h2, h4. apply Nat.eqb_eq in h3. subst pars'.
  intros hobs.
  unshelve econstructor; [exact idecl|exact inds'|..]; try assumption.
  - destruct (ind_kelim idecl); [discriminate|discriminate].
  - intros c cdecl br hc hb.
    destruct (map_option_out_mapi_nth _ _ _ _ _ hobs (nth_error_combine _ _ _ _ _ hc hb)) as [ob [hob hn]].
    exact (ob; (hob, hn)).
Qed.

(** What [fix_obligations] checks of a block. *)
Record block_facts (Σ : global_env) (mfix : mfixpoint) (obs : list fix_obligation) : Type := {
  bf_shapes : list FixShape.fix_def_shape;
  bf_kn : kername;
  bf_mdecl : mutual_inductive_body;
  bf_map : map_option_out (map (FixShape.def_shape Σ) mfix) = Some bf_shapes;
  bf_lookup : lookup_env Σ bf_kn = Some (InductiveDecl bf_mdecl);
  bf_kn_eq : forall k sh, nth_error bf_shapes k = Some sh -> sh.(FixShape.fs_ind).(inductive_mind) = bf_kn;
  bf_fixed : forall k k' sh sh', nth_error bf_shapes k = Some sh -> nth_error bf_shapes k' = Some sh' ->
    sh.(FixShape.fs_fixed) = sh'.(FixShape.fs_fixed);
  bf_defs : forall k sh, nth_error bf_shapes k = Some sh ->
    ∑ obk, (FixShape.def_obligations bf_kn bf_mdecl #|mfix| bf_shapes sh = Some obk) ×
      (forall P : fix_obligation -> Type, All P obs -> All P obk) }.

Lemma fix_obligations_facts Σ mfix obs :
  FixShape.fix_obligations Σ mfix = Some obs -> block_facts Σ mfix obs.
Proof.
  unfold FixShape.fix_obligations, FixShape.fix_obligations_lk.
  change (FixShape.def_shape_lk (FixShape.lookup_ind Σ)) with (FixShape.def_shape Σ).
  destruct (map_option_out (map (FixShape.def_shape Σ) mfix)) as [shapes|] eqn:hs; cbn; [|discriminate].
  destruct shapes as [|sh0 rest] eqn:hsh; [discriminate|]. rw -hsh.
  set (kn := inductive_mind (FixShape.fs_ind sh0)).
  destruct (forallb _ rest) eqn:hall; [|discriminate].
  destruct (FixShape.uniform_block sh0 rest); [|discriminate].
  unfold FixShape.lookup_ind.
  destruct (lookup_env Σ kn) as [[|mdecl]|] eqn:hl; cbn iota; try discriminate.
  destruct (FixShape.recargs_prefix_ok (FixShape.fs_nup sh0) kn mdecl); [|discriminate].
  destruct (map_option_out (map (FixShape.def_obligations kn mdecl #|mfix| shapes) shapes)) as [obss|] eqn:ho;
    cbn; [|discriminate].
  intros e. injection e as <-.
  assert (hsh' : forall k sh, nth_error shapes k = Some sh ->
            inductive_mind (FixShape.fs_ind sh) = kn /\ FixShape.fs_fixed sh = FixShape.fs_fixed sh0).
  { intros [|k] sh; rw hsh; cbn; [intros e; injection e as <-; split; reflexivity|].
    intros hk. have hin := nth_error_In _ _ hk.
    have h := proj1 (forallb_forall _ _) hall _ hin. apply andb_prop in h as [h1 h2].
    apply eqb_eq in h1, h2. split; [exact h1|exact h2]. }
  rw -hsh in hs.
  unshelve econstructor; [exact shapes|exact kn|exact mdecl|..]; try assumption.
  - intros k sh hk. exact (proj1 (hsh' k sh hk)).
  - intros k k' sh sh' hk hk'. rw (proj2 (hsh' k sh hk)) (proj2 (hsh' k' sh' hk')). reflexivity.
  - intros k sh hk. destruct (map_option_out_nth _ _ _ _ _ ho hk) as [obk [hob hn]].
    exists obk. split; [exact hob|]. intros P hP. exact (All_concat_nth _ _ _ _ hP hn).
Qed.

(** ** The values of the arguments of a definition *)

Section Nodes.
  Context (g : genv) (v : valuation).

  Lemma sat_ass_app_intro E Δ Δ' :
    sat_ass g v E Δ -> sat_ass g v (fun i => E (#|Δ| + i)) Δ' -> sat_ass g v E (Δ ++ Δ').
  Proof.
    induction Δ as [|d Δ IH] in E |- *; cbn; [intros _ h; exact h|].
    intros [h1 h2] h3. split; [exact (IH _ h1 h3)|exact h2].
  Qed.

  (** The components of a tuple, the last one first. *)
  Fixpoint tvals (m : nat) (e : ZFSet) : list ZFSet :=
    match m with
    | 0 => []
    | S m => tvals m (psnd e) ++ [pfst e]
    end.

  Lemma tvals_length m e : #|tvals m e| = m.
  Proof. induction m as [|m IH] in e |- *; cbn; [reflexivity|]. rw length_app IH. cbn. lia. Qed.

  Lemma tenvn_ctx_env m E e i : tenvn m E e i ≡ ctx_env m (tvals m e) E i.
  Proof.
    induction m as [|m IH] in E, e, i |- *; cbn.
    - unfold ctx_env. cbn. now rw Nat.sub_0_r.
    - refine (trans (IH _ _ _) _). replace (S m) with (m + 1) by lia.
      apply sym. apply ctx_env_snoc; [apply tvals_length|reflexivity].
  Qed.

  Lemma tenvn_shift m E e i : tenvn m E e (m + i) ≡ E i.
  Proof.
    refine (trans (tenvn_ctx_env _ _ _ _) _). unfold ctx_env.
    destruct (Nat.ltb_spec (m + i) m); [lia|]. now replace (m + i - m) with i by lia.
  Qed.

  Lemma strip_prods_concl m t Δ T : FixShape.strip_prods m t = Some (Δ, T) -> dconcln m t = T.
  Proof.
    induction m as [|m IH] in t, Δ |- *; [cbn; intros h; now injection h as _ <-|].
    up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
    cbn. exact (IH _ _ h').
  Qed.

  (** The values of a tuple of the first domains of a type satisfy the
      products [strip_prods] takes apart. *)
  Lemma strip_prods_sat m t Δ T γ e :
    FixShape.strip_prods m t = Some (Δ, T) -> e ∈ dsetp g v m t γ -> sat_ass g v (tenvn m γ e) Δ.
  Proof.
    induction m as [|m IH] in t, Δ, γ, e |- *; [cbn; intros h; injection h as <- _; intros _; exact ttS|].
    up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
    intros he. apply in_dsetp_prod in he. destruct he as [a [ha [e' [he' ee]]]].
    destruct (sym ee). cbn [tenvn].
    refine (transp2S (fun x y => sat_ass g v (tenvn m (scons x γ) y) _) (sym (pfst_pair a e'))
              (sym (psnd_pair a e')) _).
    have hl := strip_prods_length _ _ _ _ h'.
    apply sat_ass_app_intro; [exact (IH _ _ _ _ h' he')|]. rw hl. cbn. split; [exact ttS|].
    refine (transp2S (fun x X => x ∈ X) (sym (tenvn_shift m (scons a γ) e' 0)) _ ha).
    apply interp_ext. intros i. apply sym. exact (tenvn_shift _ _ _ (S i)).
  Qed.

  (** Two declarations whose types have the same meaning are satisfied by
      the same values. *)
  Lemma sat_ass_swap_ty E Γ Δ na s s' X Y :
    (forall γ, interp g v γ X = interp g v γ Y) ->
    sat_ass g v E (Γ ++ vass na s X :: Δ) -> sat_ass g v E (Γ ++ vass na s' Y :: Δ).
  Proof.
    intros hXY. induction Γ as [|d Γ IH] in E |- *; cbn; intros [h1 h2]; split.
    - exact h1.
    - rw -hXY. exact h2.
    - exact (IH _ h1).
    - exact h2.
  Qed.
End Nodes.

Lemma branch_obligation_inv kn mdecl idecl nfix shapes sh p' c cdecl br ob :
  FixShape.branch_obligation kn mdecl idecl nfix shapes sh p' c cdecl br = Some ob ->
  let brty := case_branch_type sh.(FixShape.fs_ind) mdecl idecl p' br
                (FixShape.motive (case_predicate_context sh.(FixShape.fs_ind) mdecl idecl p') p') c cdecl in
  (#|br.(bcontext)| = #|cdecl.(cstr_args)|) ×
  ∑ ihs t, (FixShape.ih_entries kn sh.(FixShape.fs_nup) shapes (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|)
              #|cdecl.(cstr_args)| cdecl.(cstr_args) brty.1 = Some ihs) ×
    (FixShape.abstract (#|cdecl.(cstr_args)| + (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|)) nfix #|ihs|
       (FixShape.branch_call #|cdecl.(cstr_args)| sh.(FixShape.fs_nfixed) #|sh.(FixShape.fs_rest)|
          sh.(FixShape.fs_nidx) (map FixShape.fs_nidx shapes) ihs) 0 [] br.(bbody) = Some t) ×
    (ob = {| ob_ctx := FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele);
             ob_term := t; ob_type := lift0 #|ihs| brty.2; ob_sort := p'.(psort) |}).
Proof.
  unfold FixShape.branch_obligation. cbn zeta.
  destruct (case_branch_type _ _ _ _ _ _ _ _) as [brctx bty] eqn:hb.
  destruct (#|bcontext br| =? #|cstr_args cdecl|) eqn:hl; [|discriminate]. apply Nat.eqb_eq in hl.
  destruct (FixShape.ih_entries _ _ _ _ _ _ _) as [ihs|] eqn:hi; cbn; [|discriminate].
  destruct (FixShape.abstract _ _ _ _ _ _ _) as [t|] eqn:ht; cbn; [|discriminate].
  intros e. injection e as <-. split; [exact hl|]. exists ihs, t. cbn.
  split; [reflexivity|]. split; [exact ht|reflexivity].
Qed.

(** ** Reading the type of an obligation *)

Section ObType.
  Context (g : genv) (v : valuation).

  Lemma ctx_env_app n1 l1 n2 l2 E i : #|l1| = n1 ->
    ctx_env (n1 + n2) (l1 ++ l2) E i ≡ ctx_env n1 l1 (ctx_env n2 l2 E) i.
  Proof.
    intros <-. unfold ctx_env.
    destruct (Nat.ltb_spec i #|l1|) as [h|h].
    - rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i < #|l1| + n2)) app_nth1 //.
    - destruct (Nat.ltb_spec i (#|l1| + n2)), (Nat.ltb_spec (i - #|l1|) n2); try lia.
      + rw app_nth2 //.
      + now replace (i - (#|l1| + n2)) with (i - #|l1| - n2) by lia.
  Qed.

  Lemma ctx_env_after n l E i : ctx_env n l E (n + i) = E i.
  Proof. unfold ctx_env. rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r n i)). f_equal. lia. Qed.

  Lemma tenv_ass T γ bs i : Forall (fun d => d.(decl_body) = None) T -> #|bs| = #|T| ->
    tenv g v T γ bs i ≡ ctx_env #|T| (List.rev bs) γ i.
  Proof.
    induction T as [|d T IH] in γ, bs, i |- *; intros hT hl.
    - destruct bs; [|discriminate]. unfold ctx_env. cbn. now rw Nat.sub_0_r.
    - inversion hT as [|? ? hd hT']; subst. destruct bs as [|b bs]; [discriminate|]. cbn in hl |- *.
      rw hd. cbn. refine (trans (IH (scons b γ) bs i hT' ltac:(lia)) _).
      replace (S #|T|) with (#|T| + 1) by lia. apply sym, ctx_env_snoc; [now rw List.length_rev|reflexivity].
  Qed.

  Lemma context_assumptions_ass Δ : Forall (fun d => d.(decl_body) = None) Δ -> context_assumptions Δ = #|Δ|.
  Proof. induction 1 as [|d Δ hd _ IH]; cbn; [reflexivity|]. rw hd. cbn. lia. Qed.

  Lemma app_inhabited F a z : z ∈ app F a -> exS ZFSet (fun y => ⟨ a ; y ⟩ ∈ F).
  Proof.
    intros h. unfold app in h. apply ZFinunion in h. destruct h as [y [hy _]].
    apply ZFincomp in hy. exists y. exact (sndS hy).
  Qed.

  Lemma apps_inhabited F l z : z ∈ apps F l -> exS ZFSet (fun y => y ∈ F).
  Proof.
    induction l as [|a l IH] in F, z |- *; cbn; [intros h; exists z; exact h|].
    intros h. destruct (IH _ _ h) as [y hy]. destruct (app_inhabited _ _ _ hy) as [y' hy'].
    exists ⟨ a ; y' ⟩. exact hy'.
  Qed.

  (* [app_lam_dom]: from [ModelSets]. *)

  (** An inhabited application of an abstraction along a context of
      assumptions is at values of the context. *)
  Lemma apps_lam_tsat Δ T s t γ bs z :
    Forall (fun d => d.(decl_body) = None) Δ -> Sort.is_propositional s = false -> #|bs| = #|Δ| ->
    z ∈ apps (interp g v γ (it_mkLambda_or_LetIn Δ T s t)) bs -> tsat g v (List.rev Δ) γ bs.
  Proof.
    induction Δ as [|d Δ IH] in T, s, t, bs, z |- *; intros hΔ hs hl.
    - destruct bs; [|discriminate]. intros _. exact ttS.
    - inversion hΔ as [|? ? hd hΔ']; subst.
      destruct bs as [|b0 bs0]; [discriminate|].
      destruct (exists_last (l := b0 :: bs0) ltac:(discriminate)) as [bs [b e0]]. rw e0 in hl |- *. clear e0 b0 bs0.
      rw length_app in hl. cbn in hl.
      rw it_mkLambda_or_LetIn_cons apps_app. cbn [apps].
      unfold type_of_lambda_or_LetIn, mkLambda_or_LetIn. rw hd. cbn [fst snd].
      intros hz.
      have hs' : Sort.is_propositional (Sort.sort_of_product (decl_sort d) s) = false
        by (now rw sort_of_product_propositional).
      destruct (app_inhabited _ _ _ hz) as [y hy].
      have hts := IH _ _ _ bs _ hΔ' hs' ltac:(lia) hy.
      have e := apps_it_mkLambda g v Δ (tProd (decl_name d) (decl_sort d) s (decl_type d) T) _
                  (tLambda (decl_name d) (decl_sort d) s (decl_type d) T t) γ bs hs'
                  ltac:(rw (context_assumptions_ass _ hΔ'); lia) hts.
      have hz' := transpS (fun F => z ∈ app F b) e hz. cbn [interp] in hz'. rw hs in hz'.
      have hb := app_lam_dom _ _ _ _ hz'.
      have hca : context_assumptions (List.rev Δ) = #|bs|
        by (rw context_assumptions_rev (context_assumptions_ass _ hΔ'); lia).
      cbn. apply (sndS (tsat_app _ _ _ _ _ _)). split.
      + apply (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca))). exact hts.
      + rw hca skipn_all_app. cbn. rw hd. split; [|exact ttS].
        refine (transpS (fun X => b ∈ X) (interp_ext _ _ _ _ _ _) hb).
        intros i. apply sym, tenv_args_app. lia.
  Qed.
  Lemma subst_env_0 s E i :
    subst_env g v s 0 E i = if i <? #|s| then interp g v E (nth i s (tRel 0)) else E (i - #|s|).
  Proof.
    unfold subst_env. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l _)) Nat.sub_0_r. reflexivity.
  Qed.

  Lemma interp_lift n k t E :
    interp g v E (lift n k t) ≡ interp g v (fun i => if i <? k then E i else E (n + i)) t.
  Proof.
    rw lift_rename. refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext. intros i.
    unfold lift_renaming. destruct (Nat.leb_spec k i), (Nat.ltb_spec i k); try lia; reflexivity.
  Qed.

  (** The return type [B'] of a definition, read off the predicate context
      of a match on its argument [x], at values of [Δ_idx] and [x] that are
      those of the definition's arguments. *)
  Lemma motive_return_sem nidx nrest B' N vals :
    #|vals| = S nidx -> (forall j, j < S nidx -> nth j vals ∅ ≡ N (nrest + j)) ->
    interp g v (ctx_env (S nidx) vals N) (FixShape.motive_return nidx nrest B') ≡ interp g v N B'.
  Proof.
    intros hl hv. unfold FixShape.motive_return.
    refine (trans (interp_subst _ _ _ _ _ _) _). refine (trans (interp_lift _ _ _ _) _).
    apply interp_ext. intros i. rw subst_env_0 length_app !length_map !length_seq.
    destruct (Nat.ltb_spec i (nrest + S nidx)) as [h|h].
    - destruct (Nat.ltb_spec i nrest) as [h'|h'].
      + rw app_nth1; [now rw length_map length_seq|].
        rw (nth_indep _ _ (tRel (S nidx + 0))); [now rw length_map length_seq|].
        rw (map_nth tRel) seq_nth //. cbn [interp]. unfold ctx_env.
        rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : S nidx <= S nidx + i)).
        now replace (S nidx + i - S nidx) with i by lia.
      + rw app_nth2; [now rw length_map length_seq|]. rw length_map length_seq.
        rw (map_nth tRel) seq_nth; [lia|]. cbn [interp]. unfold ctx_env.
        destruct (Nat.ltb_spec (0 + (i - nrest)) (S nidx)); [|lia].
        refine (trans (hv (i - nrest) ltac:(lia)) _). now replace (nrest + (i - nrest)) with i by lia.
    - rw subst_env_0 length_app !length_map !length_seq.
      rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : nrest + S nidx <= nrest + S nidx + S nidx + i)).
      unfold ctx_env. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : S nidx <= nrest + S nidx + S nidx + i - (nrest + S nidx))).
      now replace (nrest + S nidx + S nidx + i - (nrest + S nidx) - S nidx) with i by lia.
  Qed.
End ObType.

Lemma eqS_nat (n m : nat) : n ≡ m -> n = m.
Proof.
  intros h. destruct (Nat.eq_dec n m) as [e|ne]; [exact e|].
  destruct (eqS_nat_elim n m FalseS h (fun e => match ne e with end)).
Qed.

Lemma strip_prods_ass m t Δ T : FixShape.strip_prods m t = Some (Δ, T) -> Forall (fun d => d.(decl_body) = None) Δ.
Proof.
  induction m as [|m IH] in t, Δ |- *; [cbn; intros h; injection h as <- _; constructor|].
  up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
  apply (proj2 (List.Forall_app _ _ _)). split; [exact (IH _ _ h')|]. constructor; [reflexivity|constructor].
Qed.

Lemma context_assumptions_le Δ : context_assumptions Δ <= #|Δ|.
Proof. induction Δ as [|d Δ IH]; cbn; [lia|]. destruct decl_body; lia. Qed.

Lemma ass_of_length Δ : #|Δ| = context_assumptions Δ -> Forall (fun d => d.(decl_body) = None) Δ.
Proof.
  induction Δ as [|d Δ IH]; cbn; [constructor|].
  have := context_assumptions_le Δ.
  destruct (decl_body d) eqn:hd; [lia|]. intros _ h. constructor; [exact hd|]. apply IH. lia.
Qed.

(** The closed form of an obligation in its type, its outermost binder an
    assumption, gives the hypothesis [lam_prod_inst_box] reads it under. *)
Lemma lam_prod_hyp_intro g v Δ d T s t γ :
  d.(decl_body) = None ->
  interp g v γ (it_mkLambda_or_LetIn (Δ ++ [d]) T s t) ∈ interp g v γ (it_mkProd_or_LetIn (Δ ++ [d]) s T) ->
  lam_prod_hyp g v (Δ ++ [d]) t T s γ.
Proof.
  intros hd h. unfold lam_prod_hyp. destruct (Sort.is_propositional s) eqn:hs; [|exact h].
  refine (transpS (fun x => x ∈ _) _ h).
  rw it_mkLambda_or_LetIn_app. cbn. unfold mkLambda_or_LetIn. rw hd. cbn [interp].
  rw it_type_sort it_sort_of_prod_propositional hs. reflexivity.
Qed.

Section ObNode.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv) (hg : genv_ok g).
  Context (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
  Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl).

  (** ** An obligation at the arguments of a definition

      At values [e] of the arguments of a definition up to its recursive
      argument and those after it, the recursive argument the value of the
      [c]-th constructor at [bs], the induction hypotheses at values [ihv] in
      their types, the obligation of the [c]-th branch gives the branch, with
      the calls replaced by the hypotheses, in the return type [B'] of the
      definition. *)
  Lemma ob_at_node v γ d sh (sf : shape_facts Σ d sh) idecl inds c cdecl br ihs t
      e bs ihv :
    let mdecl := (sf_mdecl _ _ _ sf) in
    let p' := ob_pred sh inds in
    let predctx := case_predicate_context sh.(FixShape.fs_ind) mdecl idecl p' in
    let brty := case_branch_type sh.(FixShape.fs_ind) mdecl idecl p' br (FixShape.motive predctx p') c cdecl in
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    let N := tenvn m γ e in
    let pv := map (interp g v N) sh.(FixShape.fs_pars) in
    let w' := subst_instance_valuation sh.(FixShape.fs_p).(puinst) v in
    let Ea := ctx_env #|ihs| ihv (branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) pv bs N) in
    declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) c = Some cdecl ->
    wf_predicateb mdecl idecl sh.(FixShape.fs_p) ->
    #|sh.(FixShape.fs_p).(pcontext)| = S sh.(FixShape.fs_nidxT) ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    let ob := {| ob_ctx := FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele);
                 ob_term := t; ob_type := lift0 #|ihs| brty.2; ob_sort := p'.(psort) |} in
    interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob) ->
    e ∈ dsetp g v m d.(dtype) γ ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g w' (ctel cdecl) (penv g w' mdecl pv) bs ->
    N #|sh.(FixShape.fs_rest)| ≡ ctor_val idecl c bs ->
    cindices g w' mdecl cdecl pv bs ≡
      map (interp g v N) (map (lift0 (S #|sh.(FixShape.fs_rest)|)) (skipn mdecl.(ind_npars) (sf_args _ _ _ sf))) ->
    #|ihv| = #|ihs| ->
    sat_ass g v Ea (FixShape.ih_context brty.1 ihs) ->
    (if Sort.is_propositional sh.(FixShape.fs_score) then ∅ else interp g v Ea t) ∈
      interp g v N sh.(FixShape.fs_core).
  Proof.
    intros mdecl p' predctx brty m N pv w' Ea hd hc hwp hpc hbl ob hob he hbsl hbs hx hci hil hih.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed _ hcl hc) as [hca [_ hli]].
    set (nB := #|cdecl.(cstr_args)|). set (nrest := #|sh.(FixShape.fs_rest)|).
    set (nidx := sh.(FixShape.fs_nidxT)).
    (* lengths *)
    have hbrl : #|brty.1| = nB.
    { unfold brty. rw case_branch_type_fst. unfold case_branch_context, case_branch_context_gen.
      rw MRList.map2_length. unfold pre_case_branch_context_gen.
      rw inst_case_context_length cstr_branch_context_length. unfold forget_types. rw length_map. lia. }
    have hstrip : FixShape.strip_prods m d.(dtype) =
                  Some (sh.(FixShape.fs_rest) ++ vass (sf_na _ _ _ sf) (sf_sA0 _ _ _ sf) (sf_X _ _ _ sf) :: sf_Δ _ _ _ sf,
                        sh.(FixShape.fs_core)).
    { exact (strip_prods_add _ _ _ _ _ _ _ (sf_stripB _ _ _ sf) (strip_prods_s_strip _ _ _ _ _ _ (sf_rest _ _ _ sf))). }
    have hml : #|sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele)| = m.
    { have h := strip_prods_length _ _ _ _ hstrip. rw (sf_tele _ _ _ sf). rw !length_app in h |- *. exact h. }
    have hihl : #|FixShape.ih_context brty.1 ihs| = #|ihs|.
    { unfold FixShape.ih_context. now rw List.length_rev length_map. }
    have hpars : #|sh.(FixShape.fs_pars)| = mdecl.(ind_npars).
    { rw (sf_pars _ _ _ sf) length_map length_firstn. have := sf_npars _ _ _ sf. fold mdecl. lia. }
    (* the parameters of the match *)
    have hcsl : context_assumptions (subst_instance p'.(puinst) mdecl.(ind_params)) = #|p'.(pparams)|.
    { rw context_assumptions_subst_instance. cbn. rw hpars. exact (eq_sym (ic_npars _ _ _ hcl)). }
    set (cs := mk_ctx_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams)).
    have hcs : context_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams) cs
      := mk_ctx_subst_spec hcsl.
    (* the values of the obligation's context *)
    set (brv := map (tenv g w' (ctel cdecl) (penv g w' mdecl pv) bs) (seq 0 nB)).
    set (vals := ihv ++ brv ++ tvals m e).
    have hvl : #|vals| = #|ob.(ob_ctx)|.
    { unfold vals. rw (length_app ihv) (length_app brv) tvals_length hil. unfold brv. rw length_map length_seq.
      change (#|ihs| + (nB + m) = #|FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele)|).
      rw !length_app hihl hbrl. rw length_app in hml. lia. }
    assert (hE : forall i, ctx_env #|ob.(ob_ctx)| vals γ i ≡ Ea i).
    { intros i. rw -hvl.
      have e1 : #|vals| = #|ihv| + (#|brv| + #|tvals m e|) by (unfold vals; rw (length_app ihv) (length_app brv); reflexivity).
      rw e1. unfold vals.
      refine (trans (ctx_env_app _ _ _ _ _ _ eq_refl) _). unfold Ea. rw hil.
      apply ctx_env_ext. intros j. refine (trans (ctx_env_app _ _ _ _ _ _ eq_refl) _).
      have e2 : #|brv| = nB by (unfold brv; rw length_map length_seq; reflexivity).
      rw (tvals_length m e) e2.
      apply ctx_env_ext. intros k. exact (sym (tenvn_ctx_env _ _ _ _)). }
    (* the values satisfy the obligation's context *)
    assert (hsat : sat_ass g v Ea ob.(ob_ctx)).
    { change (sat_ass g v Ea (FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele))).
      apply sat_ass_app_intro; [exact hih|]. rw hihl.
      apply sat_ass_app_intro.
      - have hbn : #|forget_types br.(bcontext)| = #|cdecl.(cstr_args)| by (unfold forget_types; rw length_map; exact hbl).
        destruct (branch_ctx_sem g hg (declared_name Σ) v sh.(FixShape.fs_ind) mdecl cdecl p'
                    (forget_types br.(bcontext)) cs N bs hbn hcs (ic_params _ _ _ hcl) hca) as [hiff htenv].
        have hsa := tsat_sat_ass g v brty.1 N bs (sndS hiff hbs).
        refine (sat_ass_ext _ _ _ _ _ _ hsa). intros i. unfold Ea. rw ctx_env_after.
        destruct (Nat.ltb_spec i nB) as [hi|hi].
        + refine (trans (htenv i hi) _). exact (sym (branch_env_arg g v mdecl cdecl _ pv bs N i hi)).
        + replace i with (nB + (i - nB)) by lia.
          refine (trans _ (sym (branch_env_shift g v mdecl cdecl _ pv bs N _))).
          have e4 := tenv_shift g v (List.rev brty.1) N bs (i - nB).
          rw List.length_rev hbrl in e4. exact e4.
      - rw hbrl. rw (sf_tele _ _ _ sf).
        refine (sat_ass_ext _ _ _ _ _ _ (sat_ass_swap_ty g v _ _ _ _ _ _ _ _ (sf_X_interp _ _ _ sf g v)
                  (strip_prods_sat g v _ _ _ _ γ e hstrip he))).
        intros i. unfold Ea. rw ctx_env_after.
        exact (sym (branch_env_shift g v mdecl cdecl _ pv bs N i)). }
    (* the closed form at these values *)
    have htel : Forall (fun d => d.(decl_body) = None) sh.(FixShape.fs_tele).
    { rw (sf_tele _ _ _ sf). have h := strip_prods_ass _ _ _ _ (sf_stripB _ _ _ sf).
      inversion h; subst. constructor; [reflexivity|assumption]. }
    destruct (exists_last (l := sh.(FixShape.fs_tele)) ltac:(rw (sf_tele _ _ _ sf); discriminate)) as [Δt [dl edl]].
    have hdl : dl.(decl_body) = None.
    { rw edl in htel. apply List.Forall_app in htel as [_ h]. now inversion h. }
    have e3 : ob.(ob_ctx) = (FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ Δt) ++ [dl].
    { change (FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele) =
              (FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ Δt) ++ [dl]).
      rw edl. now rw !app_assoc. }
    assert (hyp : lam_prod_hyp g v ob.(ob_ctx) ob.(ob_term) ob.(ob_type) ob.(ob_sort) γ).
    { rw e3. apply lam_prod_hyp_intro; [exact hdl|]. rw -e3. exact hob. }
    destruct (lam_prod_inst_box g v ob.(ob_ctx) vals hvl) as [hinst].
    have hcon := lam_prod_concl_ext g v _ _ _ _ _ hE
                   (hinst _ _ _ γ hyp (sat_ass_ext _ _ _ _ _ (fun i => sym (hE i)) hsat)).
    clear hinst hyp hsat hE.
    (* the type of the obligation *)
    have hwfp : wf_predicate mdecl idecl p'.
    { have h := wf_predicateP mdecl idecl sh.(FixShape.fs_p). rw hwp in h. inversion h as [h'|]; subst.
      split; [exact hpars|exact (proj2 h')]. }
    have hpc' : #|p'.(pcontext)| = S #|idecl.(ind_indices)|.
    { destruct hwfp as [_ hf]. apply Forall2_length in hf. unfold forget_types in hf. rw length_map in hf. exact hf. }
    have hnidx : #|idecl.(ind_indices)| = nidx by (cbn in hpc'; rw hpc in hpc'; lia).
    set (indices := map (lift0 (S nrest)) (skipn mdecl.(ind_npars) (sf_args _ _ _ sf))).
    have hil' : #|indices| = nidx.
    { have hidx := f_equal (@length term) (sf_idxT _ _ _ sf). rw length_map in hidx.
      unfold indices. rw length_map hidx List.length_rev length_map length_seq. reflexivity. }
    have eind : map (interp g v N) indices =
                map (interp g v N) (map (lift0 (S nrest)) (map PCUICInductiveRenaming.strip_lifts (skipn mdecl.(ind_npars) (sf_args _ _ _ sf)))).
    { unfold indices. rw !map_map. apply map_ext. intros a. symmetry. apply interp_lift_strip_lifts. }
    have hca' : context_assumptions idecl.(ind_indices) = nidx.
    { have h := eqS_nat _ _ (fequal (@length ZFSet) hci). unfold cindices in h. rw !length_map hli in h.
      rw h. unfold indices in hil'. rw length_map in hil'. exact hil'. }
    have hpl : #|predctx| = S nidx.
    { unfold predctx. rw -(sf_ci _ _ _ sf). rw (case_predicate_context_length_indices hwfp). now rw hnidx. }
    have hpa : context_assumptions predctx = S nidx.
    { unfold predctx. rw (case_predicate_context_assumptions _ _ _ _ hpc'). now rw hca'. }
    have hpass : Forall (fun d => d.(decl_body) = None) predctx by (apply ass_of_length; lia).
    set (vals' := map (interp g v N) (indices ++ [tRel nrest])).
    have hvl' : #|vals'| = S nidx by (unfold vals'; rw length_map length_app hil'; cbn; lia).
    have hd' : declared_inductive Σ (ci_ind sh.(FixShape.fs_ci)) mdecl idecl by (rw (sf_ci _ _ _ sf); exact hd).
    have hbt := branch_type_eq Σ g hg hctor hclosed v N sh.(FixShape.fs_ci) mdecl idecl p' br c cdecl cs bs
                  indices (tRel nrest) hd' hc hcs hpars hpc' ltac:(lia) hbsl hci hx.
    rw (sf_ci _ _ _ sf) in hbt.
    have hsup : Sort.is_propositional (Sort.super p'.(psort)) = false by (now destruct (psort p')).
    assert (hkey : forall z, z ∈ interp g v Ea ob.(ob_type) -> z ∈ interp g v N sh.(FixShape.fs_core)).
    { intros z hz.
      assert (e5 : interp g v Ea ob.(ob_type) ≡
                   interp g v (branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) pv bs N) brty.2).
      { change (interp g v Ea (lift0 #|ihs| brty.2) ≡
                interp g v (branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) pv bs N) brty.2).
        refine (trans (interp_lift0 _ _ _ _ _) _).
        apply interp_ext. intros i. unfold Ea. rw ctx_env_after. reflexivity. }
      have hz1 := transpS (fun X => z ∈ X) (trans e5 hbt) hz. clear hz e5.
      unfold case_type, app_spine in hz1.
      have e6 := interp_mkApps_spine g v (case_motive predctx p') (List.rev predctx) (Sort.super p'.(psort))
                   (tSort p'.(psort)) [] (indices ++ [tRel nrest]) N hsup
                   ltac:(rw context_assumptions_rev hpa length_app hil'; cbn; lia).
      have hz2 := transpS (fun X => z ∈ X) e6 hz1. clear hz1 e6. fold vals' in hz2.
      unfold case_motive in hz2.
      have hts := apps_lam_tsat g v predctx _ _ _ N vals' z hpass hsup ltac:(lia) hz2.
      have e7 := apps_it_mkLambda g v predctx (tSort p'.(psort)) _ (preturn p') N vals' hsup ltac:(lia) hts.
      refine (transpS (fun X => z ∈ X) _ (transpS (fun X => z ∈ X) e7 hz2)).
      refine (trans (interp_ext _ _ _ _ _
                (fun i => tenv_ass g v (List.rev predctx) N vals' i (Forall_rev hpass)
                            ltac:(rw List.length_rev; lia))) _).
      rw List.length_rev hpl. apply motive_return_sem; [rw List.length_rev; exact hvl'|].
      intros j hj. unfold vals'. rw map_app List.rev_app_distr.
      destruct j as [|j]; cbn [List.rev map Datatypes.app nth]; [cbn [interp]; now rw Nat.add_0_r|].
      rw eind (sf_idxT _ _ _ sf) !map_map -map_rev List.rev_involutive map_map.
      cbn [Datatypes.app nth]. rw nth_map_seq; [lia|]. change (lift0 (S nrest) (tRel j)) with (tRel (S nrest + j)). cbn [interp].
      rw Nat.add_succ_r. reflexivity. }
    unfold lam_prod_concl in hcon. change (ob_sort ob) with sh.(FixShape.fs_score) in hcon.
    destruct (Sort.is_propositional sh.(FixShape.fs_score)); apply hkey; exact hcon.
  Qed.
End ObNode.

(** ** The induction hypotheses of a branch *)

Section IHEntries.
  Context (kn : kername) (npars : nat) (shapes : list FixShape.fix_def_shape)
    (nidx nB : nat) (dctx brctx : context).

  Lemma ih_entries_for_spec m ind' Δ sI iT args' l : forall k0 q res,
    FixShape.ih_entries_for npars nidx nB m ind' Δ sI iT args' k0 l q = res ->
    forall i e, nth_error res i = Some e ->
    ∑ k' sh, (k0 <= k') × (nth_error l (k' - k0) = Some sh) × (sh.(FixShape.fs_ind) = ind') ×
      (e = FixShape.ih_entry_for npars nidx nB m (q + i) Δ sI iT args' k' sh).
  Proof.
    induction l as [|sh l IH]; intros k0 q res <- i e; cbn; [destruct i; discriminate|].
    destruct (FixShape.fs_ind sh == ind') eqn:hs.
    - apply eqb_eq in hs. destruct i as [|i]; cbn.
      + intros h. injection h as <-. exists k0, sh. rw Nat.sub_diag Nat.add_0_r.
        split; [lia|]. split; [reflexivity|]. split; [exact hs|reflexivity].
      + intros h. destruct (IH _ _ _ eq_refl i e h) as (k' & sh' & h1 & h2 & h3 & h4).
        exists k', sh'. split; [lia|]. split; [|split; [exact h3|]].
        * replace (k' - k0) with (S (k' - S k0)) by lia. exact h2.
        * rw h4. f_equal. lia.
    - intros h. destruct (IH _ _ _ eq_refl i e h) as (k' & sh' & h1 & h2 & h3 & h4).
      exists k', sh'. split; [lia|]. split; [|split; [exact h3|exact h4]].
      replace (k' - k0) with (S (k' - S k0)) by lia. exact h2.
  Qed.

  (** An induction hypothesis of a branch, at position [q] among them: the
      recursive argument at position [m] of the constructor, of type
      [forall Δ, tInd i' u' args'] in the branch context, and the
      definition [k'] of the block, of shape [sh], recursing on its
      inductive. *)
  Record ih_spec (q : nat) (e : FixShape.ih_entry) : Type := {
    is_m : nat; is_dd : context_decl; is_decl : context_decl;
    is_Δd : context; is_ind : inductive; is_u0 : Instance.t; is_args0 : list term; is_s0 : sort;
    is_Δ : context; is_T : term; is_sT : sort;
    is_i : inductive; is_u : Instance.t; is_args : list term; is_sI : sort;
    is_k : nat; is_sh : FixShape.fix_def_shape;
    is_dd_nth : nth_error dctx is_m = Some is_dd;
    is_decl_eq : is_decl = match nth_error brctx is_m with Some d => d | None => is_dd end;
    is_dd_ass : is_dd.(decl_body) = None;
    is_dd_dec : FixShape.decompose_prods is_dd.(decl_type) sProp = (is_Δd, tInd is_ind is_u0 is_args0, is_s0);
    is_kn : kn = is_ind.(inductive_mind);
    is_strip : FixShape.strip_prods_s #|is_Δd| is_decl.(decl_type) sProp = Some (is_Δ, is_T, is_sT);
    is_Tup : FixShape.strip_up_s is_T is_sT = (tInd is_i is_u is_args, is_sI);
    is_sh_nth : nth_error shapes is_k = Some is_sh;
    is_sh_ind : is_sh.(FixShape.fs_ind) = is_ind;
    is_nargs : is_sh.(FixShape.fs_nidx) + npars = #|is_args|;
    is_e : e = FixShape.ih_entry_for npars nidx nB is_m q is_Δ is_sT is_T is_args is_k is_sh }.

  Lemma ih_entries_at_spec m q dd decl here :
    FixShape.ih_entries_at kn npars shapes nidx nB m q dd decl = Some here ->
    nth_error dctx m = Some dd -> decl = match nth_error brctx m with Some d => d | None => dd end ->
    forall i e, nth_error here i = Some e -> ih_spec (q + i) e.
  Proof.
    unfold FixShape.ih_entries_at. intros h hdd hdecl i e hi.
    destruct (decl_body dd) eqn:hb; [injection h as <-; destruct i; discriminate|].
    destruct (FixShape.decompose_prods (decl_type dd) sProp) as [[Δd T] s0] eqn:hdec.
    destruct T; try (injection h as <-; destruct i; discriminate).
    destruct (kn == inductive_mind ind) eqn:hkn; [apply eqb_eq in hkn|injection h as <-; destruct i; discriminate].
    destruct (FixShape.strip_prods_s #|Δd| (decl_type decl) sProp) as [[[Δ T'] sT]|] eqn:hs; [|discriminate].
    destruct (FixShape.strip_up_s T' sT) as [T'' sI] eqn:hup.
    destruct T''; try discriminate.
    destruct (forallb _ shapes) eqn:hall; [|discriminate].
    injection h as <-.
    destruct (ih_entries_for_spec _ _ _ _ _ _ _ _ _ _ eq_refl i e hi) as (k' & sh & _ & h2 & h3 & h4).
    rw Nat.sub_0_r in h2.
    have hn := proj1 (forallb_forall _ _) hall _ (nth_error_In _ _ h2).
    rw h3 eqb_refl in hn. apply Nat.eqb_eq in hn.
    exact {| is_m := m; is_dd := dd; is_decl := decl; is_Δd := Δd; is_ind := ind; is_u0 := ui; is_args0 := args;
             is_s0 := s0; is_Δ := Δ; is_T := T'; is_sT := sT; is_i := ind0; is_u := ui0; is_args := args0; is_sI := sI; is_k := k';
             is_sh := sh; is_dd_nth := hdd; is_decl_eq := hdecl; is_dd_ass := hb; is_dd_dec := hdec;
             is_kn := hkn; is_strip := hs; is_Tup := hup; is_sh_nth := h2; is_sh_ind := h3; is_nargs := hn; is_e := h4 |}.
  Qed.

  Lemma ih_entries_from_spec : forall l m q ihs,
    FixShape.ih_entries_from kn npars shapes nidx nB brctx m l q = Some ihs ->
    (forall j dd, nth_error l j = Some dd -> nth_error dctx (m + j) = Some dd) ->
    forall i e, nth_error ihs i = Some e -> ih_spec (q + i) e.
  Proof.
    induction l as [|dd l IH]; intros m q ihs h hl i e hi; cbn in h.
    - injection h as <-. destruct i; discriminate.
    - destruct (FixShape.ih_entries_from _ _ _ _ _ _ (S m) l q) as [outer|] eqn:ho; cbn in h; [|discriminate].
      destruct (FixShape.ih_entries_at _ _ _ _ _ _ _ _ _) as [here|] eqn:hh; cbn in h; [|discriminate].
      injection h as <-.
      destruct (lt_dec i #|outer|) as [hlt|hge].
      + rw nth_error_app1 in hi; [exact hlt|].
        apply (IH (S m) q outer ho); [|exact hi].
        intros j dd' hj. replace (S m + j) with (m + S j) by lia. exact (hl (S j) dd' hj).
      + rw nth_error_app2 in hi; [lia|].
        have hsp := ih_entries_at_spec _ _ _ _ _ hh (ltac:(rw -(Nat.add_0_r m); exact (hl 0 dd eq_refl))) eq_refl _ _ hi.
        replace (q + i) with (q + #|outer| + (i - #|outer|)) by lia. exact hsp.
  Qed.

  Lemma ih_entries_spec ihs :
    FixShape.ih_entries kn npars shapes nidx nB dctx brctx = Some ihs ->
    forall q e, nth_error ihs q = Some e -> ih_spec q e.
  Proof.
    intros h q e hq. exact (ih_entries_from_spec dctx 0 0 ihs h (fun j dd hj => hj) q e hq).
  Qed.
End IHEntries.

(** ** Induction on the values of a block

    [rec_ih g kn u v w P cdecl E]: [P] holds of the value of each recursive
    argument of the constructor [cdecl] of a block [kn], at every tuple of
    the values of the argument's domains, at the indices of its conclusion,
    where the value there is in the block at the instance [u].  The
    arguments' values are [E]: the [q]-th declaration of [cstr_args] has
    the value [E q], and its type is read at [fun i => E (S q + i)]. *)
Definition rec_ih (g : genv) (kn : kername) (u : Instance.t) (v w : valuation)
    (P : nat -> list ZFSet -> ZFSet -> SProp) (cdecl : constructor_body) (E : nat -> ZFSet) : SProp :=
  forall q dd Δd ind' u' args' s',
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    ∀ e ∈ dsetp g w #|Δd| dd.(decl_type) (fun i => E (S q + i)),
      uncn #|Δd| dd.(decl_type) (E q) e ∈
        g.(g_ind) ind' u v (map (interp g w (tenvn #|Δd| (fun i => E (S q + i)) e)) args') ->
      P ind'.(inductive_ind) (map (interp g w (tenvn #|Δd| (fun i => E (S q + i)) e)) args')
        (uncn #|Δd| dd.(decl_type) (E q) e).

(** The premise of the induction principle on the values of a block [kn]
    at the instance [u]: [P] holds of a constructor's value whose arguments
    fit, at the parameters and indices it has, as soon as it holds of the
    values of the constructor's recursive arguments. *)
Definition rec_step (g : genv) (kn : kername) (mdecl : mutual_inductive_body) (u : Instance.t)
    (v : valuation) (P : nat -> list ZFSet -> ZFSet -> SProp) : SProp :=
  forall j idecl k cdecl pv iv bs,
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    #|pv| = mdecl.(ind_npars) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    ctor_fits g (subst_instance_valuation u v) mdecl idecl pv iv k bs ->
    rec_ih g kn u v (subst_instance_valuation u v) P cdecl
      (tenv g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs) ->
    P j (pv ++ iv) (ctor_val idecl k bs).

(** ** Arguments as lists

    The tuple of the values of a definition's first arguments is built from
    their list, the outermost first; its values satisfy the products
    [strip_prods] takes apart exactly when they satisfy them as a
    telescope. *)

Fixpoint tup (l : list ZFSet) : ZFSet :=
  match l with
  | [] => ∅
  | a :: l => ⟨ a ; tup l ⟩
  end.

Fixpoint tlist (m : nat) (e : ZFSet) : list ZFSet :=
  match m with
  | 0 => []
  | S m => pfst e :: tlist m (psnd e)
  end.

Section Tuples.
  Context (g : genv) (v : valuation).

  Lemma tvals_tup l : tvals #|l| (tup l) ≡ List.rev l.
  Proof.
    induction l as [|a l IH]; cbn; [reflexivity|].
    refine (fequal2 (fun x y => x ++ [y]) _ (pfst_pair _ _)).
    exact (trans (fequal (tvals #|l|) (psnd_pair _ _)) IH).
  Qed.

  Lemma tenvn_tup l E i : tenvn #|l| E (tup l) i ≡ ctx_env #|l| (List.rev l) E i.
  Proof.
    refine (trans (tenvn_ctx_env _ _ _ _) _). exact (fequal (fun vals => ctx_env #|l| vals E i) (tvals_tup l)).
  Qed.

  Lemma tup_tlist m t γ e : e ∈ dsetp g v m t γ -> e ≡ tup (tlist m e).
  Proof.
    induction m as [|m IH] in t, γ, e |- *.
    - intros h. cbn in h. apply in_oneS in h. exact h.
    - up_induct t. destruct t; intros h; try (exfalso; exact nu); try (cbn in h; destruct (ZFinempty _ h)).
      destruct (in_dsetp_prod _ _ _ _ _ _ _ _ _ _ h) as [a [ha [e' [he' ee]]]].
      refine (trans ee _). cbn [tup tlist]. destruct (sym ee).
      refine (fequal2 setMkPair (sym (pfst_pair _ _)) _).
      refine (trans (IH _ _ _ he') _). exact (fequal (fun x => tup (tlist m x)) (sym (psnd_pair _ _))).
  Qed.

  Lemma tlist_length m e : #|tlist m e| = m.
  Proof. induction m as [|m IH] in e |- *; cbn; [reflexivity|now rw IH]. Qed.

  (** A list of values satisfying the products of a type as a telescope is a
      tuple of values of its domains. *)
  Lemma strip_prods_tup m t Δ T γ l :
    FixShape.strip_prods m t = Some (Δ, T) -> #|l| = m -> tsat g v (List.rev Δ) γ l -> tup l ∈ dsetp g v m t γ.
  Proof.
    induction m as [|m IH] in t, Δ, γ, l |- *.
    - intros _ hl _. destruct l; [|discriminate]. exact empty_in_oneS.
    - up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
      destruct l as [|a l]; [discriminate|]. intros hl hs. cbn in hl.
      rw List.rev_app_distr in hs. cbn in hs. destruct hs as [ha hs].
      apply pair_in_dsetp; [exact ha|]. exact (IH _ _ _ l h' ltac:(lia) hs).
  Qed.

  Lemma strip_prods_tlist m t Δ T γ e :
    FixShape.strip_prods m t = Some (Δ, T) -> e ∈ dsetp g v m t γ -> tsat g v (List.rev Δ) γ (tlist m e).
  Proof.
    induction m as [|m IH] in t, Δ, γ, e |- *.
    - cbn. intros h. injection h as <- _. intros _. exact ttS.
    - up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
      intros he. destruct (in_dsetp_prod _ _ _ _ _ _ _ _ _ _ he) as [a [ha [e' [he' ee]]]].
      rw List.rev_app_distr. cbn. split.
      + exact (transpS (fun x => x ∈ _) (sym (trans (fequal pfst ee) (pfst_pair _ _))) ha).
      + refine (tsat_ext _ _ _ _ _ _ (scons_ext _ _ _ _ (sym (trans (fequal pfst ee) (pfst_pair _ _)))
                  (fun i => eqS_refl _)) _).
        refine (transpS (fun x => tsat g v _ _ (tlist m x)) (sym (trans (fequal psnd ee) (psnd_pair _ _))) _).
        exact (IH _ _ _ _ h' he').
  Qed.
End Tuples.

(** ** Application spines into propositions *)

(** Applying [F] to [l] along nodes whose codomains are in [s]: the one
    proof [∅] as soon as there is a node into a proposition. *)
Definition appsA (s : sort) (F : ZFSet) (l : list ZFSet) : ZFSet :=
  match l with
  | [] => F
  | _ :: _ => if Sort.is_propositional s then ∅ else apps F l
  end.

Section Spines.
  Context (g : genv) (v : valuation).

  Lemma mkApps_prop f l γ : l <> [] -> Forall (fun a => Sort.is_propositional a.(aa_scod)) l ->
    interp g v γ (mkApps f l) ≡ ∅.
  Proof.
    induction l as [|a l IH] in f |- *; intros hne hl; [easy|].
    inversion hl as [|? ? ha hl']; subst. cbn [mkApps].
    destruct l as [|b l].
    - cbn. unfold mkApp. cbn [interp]. now rw ha.
    - apply IH; [discriminate|exact hl'].
  Qed.

  Lemma app_spine_tel_scod T s U σ args :
    Forall (fun a => Sort.is_propositional a.(aa_scod) = Sort.is_propositional s) (app_spine_tel T s U σ args).
  Proof.
    induction T as [|d T IH] in σ, args |- *; cbn; [constructor|].
    destruct decl_body; [apply IH|]. destruct args as [|a args]; [constructor|].
    constructor; [cbn; apply it_sort_of_prod_propositional|apply IH].
  Qed.

  Lemma app_spine_tel_length T s U σ args :
    #|args| = context_assumptions T -> #|app_spine_tel T s U σ args| = #|args|.
  Proof.
    induction T as [|d T IH] in σ, args |- *; cbn; intros h; [destruct args; [reflexivity|discriminate]|].
    destruct decl_body; [now apply IH|]. destruct args as [|a args]; [discriminate|].
    cbn. f_equal. apply IH. cbn in h. lia.
  Qed.

  Lemma interp_mkApps_spineA f T s U σ args γ :
    #|args| = context_assumptions T ->
    interp g v γ (mkApps f (app_spine_tel T s U σ args)) ≡ appsA s (interp g v γ f) (map (interp g v γ) args).
  Proof.
    intros hl. destruct (Sort.is_propositional s) eqn:hs.
    - destruct args as [|a args].
      + have h0 := app_spine_tel_length T s U σ [] hl. destruct (app_spine_tel T s U σ []); [reflexivity|discriminate].
      + cbn. rw hs. apply mkApps_prop.
        * intros e. have h0 := app_spine_tel_length T s U σ (a :: args) hl. rw e in h0. discriminate.
        * eapply Forall_impl; [exact (app_spine_tel_scod T s U σ (a :: args))|]. intros x hx. now rw hx.
    - refine (trans (interp_mkApps_spine g v f T s U σ args γ hs hl) _).
      destruct args; cbn; [reflexivity|now rw hs].
  Qed.
End Spines.

(** ** The semantics of an induction hypothesis

    The hypothesis [ih_entry_for ... m q Δ sI (tInd i' u' args') args' k' sh]
    sits after [q] hypotheses, in front of a branch context whose [m]-th
    declaration is the recursive argument [y : forall Δ, tInd i' u' args'].
    At values [bvals] of its arguments, its indices are those of the type of
    [y], read at [bvals], and its body is the type [fs_B] of the definition
    [k'] after its recursive argument, at these indices and at [y] applied to
    [bvals]. *)

Section IHSem.
  Context (g : genv) (v : valuation).

  Lemma ih_entry_sem npars nidxk nB m q Δ sI iT args' k' sh BE Eq bvals :
    (forall i, Eq (q + i) ≡ BE i) ->
    #|skipn npars args'| = sh.(FixShape.fs_nidx) ->
    let e := FixShape.ih_entry_for npars nidxk nB m q Δ sI iT args' k' sh in
    let Eb := tenv g v (List.rev e.(FixShape.ih_tele)) Eq bvals in
    let Eyb := tenv g v (List.rev Δ) (fun i => BE (S m + i)) bvals in
    #|bvals| = context_assumptions Δ -> #|Δ| = context_assumptions Δ ->
    (tsat g v (List.rev e.(FixShape.ih_tele)) Eq bvals ↔ tsat g v (List.rev Δ) (fun i => BE (S m + i)) bvals) ∧
    (map (interp g v Eb) e.(FixShape.ih_idx) ≡ map (interp g v Eyb) (skipn npars args')) ∧
    (interp g v Eb e.(FixShape.ih_body) ≡
     interp g v (ctx_env (S sh.(FixShape.fs_nidx))
                   (appsA sI (BE m) bvals :: List.rev (map (interp g v Eyb) (skipn npars args')))
                   (fun j => BE (nB + S nidxk + j))) sh.(FixShape.fs_B)).
  Proof.
    intros hq hidx e Eb Eyb hbl hass.
    assert (hsh : forall i, (fun i => if i <? 0 then Eq i else Eq (m + 1 + q + i)) i ≡ BE (S m + i)).
    { intros i. cbn. replace (m + 1 + q + i) with (q + (S m + i)) by lia. apply hq. }
    assert (hlo : forall i, i < #|Δ| -> Eb i ≡ Eyb i).
    { intros i hi. unfold Eb. cbn [FixShape.ih_tele FixShape.ih_entry_for].
      refine (trans (tenv_lift_context g v _ _ _ _ _ _ hi) _). exact (tenv_ext g v _ _ _ _ hsh i). }
    assert (hhi : forall i, Eb (#|Δ| + i) ≡ Eq i).
    { intros i. unfold Eb. cbn [FixShape.ih_tele FixShape.ih_entry_for].
      have h := tenv_shift g v (List.rev (lift_context (m + 1 + q) 0 Δ)) Eq bvals i.
      rw List.length_rev lift_context_length in h. exact h. }
    assert (hyhi : forall i, Eyb (#|Δ| + i) ≡ BE (S m + i)).
    { intros i. have h := tenv_shift g v (List.rev Δ) (fun i => BE (S m + i)) bvals i.
      rw List.length_rev in h. exact h. }
    assert (hlift : forall t, interp g v Eb (lift (m + 1 + q) #|Δ| t) ≡ interp g v Eyb t).
    { intros t. refine (trans (interp_lift _ _ _ _ _ _) _). apply interp_ext. intros i.
      destruct (Nat.ltb_spec i #|Δ|) as [hi|hi]; [exact (hlo i hi)|].
      replace (m + 1 + q + i) with (#|Δ| + (q + (S m + (i - #|Δ|)))) by lia.
      refine (trans (hhi _) (trans (hq _) _)).
      have e5 := sym (hyhi (i - #|Δ|)). now replace (#|Δ| + (i - #|Δ|)) with i in e5 by lia. }
    assert (hix : map (interp g v Eb) e.(FixShape.ih_idx) ≡ map (interp g v Eyb) (skipn npars args')).
    { cbn [FixShape.ih_idx FixShape.ih_entry_for]. rw map_map. apply map_eqS. apply All_refl. intros t.
      constructor. apply hlift. }
    split; [|split; [exact hix|]].
    - cbn [FixShape.ih_tele FixShape.ih_entry_for].
      refine (bi_trans (tsat_lift_context g v _ _ _ _ _) _).
      split; intros h; refine (tsat_ext _ _ _ _ _ _ _ h); intros i; [exact (hsh i)|exact (sym (hsh i))].
    - have hil : #|e.(FixShape.ih_idx)| = sh.(FixShape.fs_nidx) by (cbn; rw length_map; exact hidx).
      unfold e, FixShape.ih_entry_for. cbn [FixShape.ih_body].
      refine (trans (interp_subst _ _ _ _ _ _) _). refine (trans (interp_lift _ _ _ _ _ _) _).
      apply interp_ext. intros i. rw subst_env_0. cbn [length]. rw List.length_rev length_map hidx.
      destruct (Nat.ltb_spec i (1 + sh.(FixShape.fs_nidx))) as [hi|hi].
      + rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i < S (FixShape.fs_nidx sh))).
        unfold ctx_env. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i < S (FixShape.fs_nidx sh))).
        destruct i as [|j]; cbn [nth].
        * unfold app_spine. refine (trans (interp_mkApps_spineA g v _ _ _ _ _ _ _ _) _).
          { rw context_assumptions_rev context_assumptions_lift_context.
            unfold to_extended_list. rw to_extended_list_k_length context_assumptions_lift_context. reflexivity. }
          cbn [interp]. apply fequal2.
          -- replace (#|Δ| + q + m) with (#|Δ| + (q + m)) by lia. exact (trans (hhi _) (hq _)).
          -- refine (to_extended_list_sem g v v _ Eq bvals Eb _ _).
             ++ rw context_assumptions_lift_context. exact hbl.
             ++ intros i _. reflexivity.
        * rw (nth_indep _ _ (interp g v Eb (tRel 0))); [rw List.length_rev length_map; lia|].
          rw -(map_nth (interp g v Eb)) -map_rev map_map map_rev.
          refine (fequal (fun l => nth j (List.rev l) _) _).
          apply map_eqS. apply All_refl. intros t. constructor. apply hlift.
      + rw subst_env_0. cbn [length]. rw List.length_rev length_map hidx.
        rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : S (FixShape.fs_nidx sh) <=
             #|Δ| + q + nB + 1 + nidxk + i)).
        unfold ctx_env. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : S (FixShape.fs_nidx sh) <= i)).
        replace (#|Δ| + q + nB + 1 + nidxk + i - S (FixShape.fs_nidx sh))
          with (#|Δ| + (q + (nB + S nidxk + (i - S (FixShape.fs_nidx sh))))) by lia.
        exact (trans (hhi _) (hq _)).
  Qed.
End IHSem.

(** ** The arguments of a constructor, as a branch sees them

    The [q]-th declaration of a branch context is the [q]-th argument of the
    constructor, with the lets of the parameters expanded and the parameters
    and universe instance of the match substituted ([inst_ty], [d] the
    declarations before it).  At values that agree, it reads as the
    constructor's argument at the match's parameters. *)

Definition inst_ty (pp : list term) (pu : Instance.t) (params : context) (d : nat) (t : term) : term :=
  subst (List.rev pp) (d + 0) (subst_instance pu (subst (extended_subst params 0) (d + 0)
    (lift (context_assumptions params) (d + (0 + #|params|)) t))).

Section InstTy.
  Context (g : genv) (hg : genv_ok g) (P : kername -> bool) (v : valuation).
  Context (pp : list term) (pu : Instance.t) (params : context) (cs : list term) (N : nat -> ZFSet).
  Context (hcs : context_subst (subst_instance pu params) pp cs).
  Context (hcp : tclosed P 0 (List.rev params)).

  Definition inst_rel (d : nat) (Ea Eb : nat -> ZFSet) : SProp :=
    (forall i, i < d -> Ea i ≡ Eb i) ∧ (forall i, Ea (d + i) ≡ N i) ∧
    (forall i, i < #|params| -> Eb (d + i) ≡
       tenv g (subst_instance_valuation pu v) (List.rev params) junk (map (interp g v N) pp) i).

  Lemma inst_rel_up d Ea Eb a : inst_rel d Ea Eb -> inst_rel (S d) (scons a Ea) (scons a Eb).
  Proof.
    intros [h1 [h2 h3]]. split; [|split].
    - intros [|i] hi; [reflexivity|]. apply h1. lia.
    - intros i. exact (h2 i).
    - intros i hi. exact (h3 i hi).
  Qed.

  Lemma inst_ty_sem d t Ea Eb :
    wfm P (d + #|params|) t -> inst_rel d Ea Eb ->
    interp g v Ea (inst_ty pp pu params d t) ≡ interp g (subst_instance_valuation pu v) Eb t.
  Proof.
    intros ht [h1 [h2 h3]]. unfold inst_ty. rw !Nat.add_0_r.
    refine (trans (interp_subst _ _ _ _ _ _) _).
    refine (trans (interp_subst_instance _ _ _ _ _ hg) _).
    refine (trans (interp_subst _ _ _ _ _ _) _).
    refine (trans (interp_lift _ _ _ _ _ _) _).
    apply (interp_closed _ _ _ _ _ _ P ht). intros i hi.
    rw (proj2 (Nat.ltb_lt _ _) hi).
    destruct (Nat.ltb_spec i d) as [hd|hd].
    - unfold subst_env at 1. rw (proj2 (Nat.ltb_lt _ _) hd).
      unfold subst_env. rw (proj2 (Nat.ltb_lt _ _) hd). exact (h1 i hd).
    - replace i with (d + (i - d)) by lia.
      refine (trans (subst_env_shift _ _ _ _ _ _) _).
      refine (trans _ (sym (h3 (i - d) ltac:(lia)))).
      refine (trans _ (ext_params_sem g hg P v pu params pp cs N hcs hcp (i - d) ltac:(lia))).
      rw subst_env_0 extended_subst_length (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i - d < #|params|)).
      apply interp_ext. intros n. refine (trans (subst_env_shift _ _ _ _ _ _) _).
      exact (subst_env_ext g v _ _ _ _ h2 n).
  Qed.
  Lemma inst_rel_ext d Ea Eb Ea' Eb' : (forall i, Ea i ≡ Ea' i) -> (forall i, Eb i ≡ Eb' i) ->
    inst_rel d Ea Eb -> inst_rel d Ea' Eb'.
  Proof.
    intros ea eb [h1 [h2 h3]]. split; [|split].
    - intros i hi. exact (trans (sym (ea i)) (trans (h1 i hi) (eb i))).
    - intros i. exact (trans (sym (ea _)) (h2 i)).
    - intros i hi. exact (trans (sym (eb _)) (h3 i hi)).
  Qed.

  Lemma inst_ty_prod d na sA sB A B :
    ∑ sA' sB', inst_ty pp pu params d (tProd na sA sB A B) =
      tProd na sA' sB' (inst_ty pp pu params d A) (inst_ty pp pu params (S d) B).
  Proof. eexists _, _. reflexivity. Qed.

  Lemma inst_ty_ind d ind u args :
    ∑ u', inst_ty pp pu params d (tInd ind u args) = tInd ind u' (map (inst_ty pp pu params d) args).
  Proof.
    eexists. unfold inst_ty. cbn. f_equal. rw !map_map. reflexivity.
  Qed.

  Lemma inst_ty_up d s s' A :
    ∑ s1 s1', inst_ty pp pu params d (tUp s s' A) = tUp s1 s1' (inst_ty pp pu params d A).
  Proof. eexists _, _. reflexivity. Qed.

  (** The lifts at the head of an inductive type stay at its head. *)
  Lemma inst_ty_strip_up_ind d T ind u args : strip_up T = tInd ind u args ->
    strip_up (inst_ty pp pu params d T) = inst_ty pp pu params d (tInd ind u args).
  Proof.
    induction T; cbn [strip_up]; intros h; try discriminate.
    - destruct (inst_ty_up d s s' T) as [s1 [s1' e]]. rw e. cbn [strip_up]. exact (IHT h).
    - injection h as -> -> ->. destruct (inst_ty_ind d ind u args) as [u' e]. rw e. reflexivity.
  Qed.

  (** The products of a constructor's argument, as a branch context
      declares them: their values are those of the argument's domains, and
      the rest of the type is the instantiated rest of the argument's type. *)
  Lemma inst_ty_prods m : forall d T Δc Tc s Δ T' sI Ea Eb bvals,
    FixShape.strip_prods m T = Some (Δc, Tc) ->
    FixShape.strip_prods_s m (inst_ty pp pu params d T) s = Some (Δ, T', sI) ->
    wfm P (d + #|params|) T -> inst_rel d Ea Eb -> #|bvals| = m ->
    Box ((tsat g v (List.rev Δ) Ea bvals ↔ tup bvals ∈ dsetp g (subst_instance_valuation pu v) m T Eb) ∧
         inst_rel (d + m) (tenv g v (List.rev Δ) Ea bvals) (tenvn m Eb (tup bvals))) ×
    (T' = inst_ty pp pu params (d + m) Tc) × wfm P (d + m + #|params|) Tc.
  Proof.
    induction m as [|m IH]; intros d T; [intros Δc Tc s Δ T' sI Ea Eb bvals hT hs hw hr hl|].
    - cbn in hT, hs. injection hT as <- <-. injection hs as <- <- _. destruct bvals; [|discriminate].
      rw !Nat.add_0_r. split; [|split; [reflexivity|exact hw]]. constructor.
      split; [|exact hr]. split; intros _; [exact empty_in_oneS|exact ttS].
    - up_induct T. intros Δc Tc s Δ T' sI Ea Eb bvals hT hs hw hr hl.
      destruct (strip_prods_S _ _ _ _ nu hT) as (na & sA & sB & A & B & Δc' & -> & hT' & ->).
      destruct (inst_ty_prod d na sA sB A B) as [sA' [sB' e]]. rw e in hs. cbn in hs.
      destruct (FixShape.strip_prods_s m (inst_ty pp pu params (S d) B) sB') as [[[Δ0 T0] s0]|] eqn:hs0;
        cbn in hs; [|discriminate].
      injection hs as <- <- <-.
      destruct bvals as [|b bvals]; [discriminate|]. cbn in hl.
      cbn in hw. apply andb_prop in hw as [hwA hwB].
      destruct (IH (S d) B Δc' Tc sB' Δ0 T0 s0 (scons b Ea) (scons b Eb) bvals hT' hs0 hwB
                  (inst_rel_up _ _ _ _ hr) ltac:(lia)) as [[hb12] [h3 h4]].
      split; [|split].
      + constructor. destruct hb12 as [h1 h2]. have hA := inst_ty_sem _ _ _ _ hwA hr.
        rw List.rev_app_distr. cbn [List.rev Datatypes.app tsat tenv decl_body decl_type hd tl].
        split.
        * split.
          -- intros [hb hs']. apply pair_in_dsetp; [exact (transpS (fun X => b ∈ X) hA hb)|exact (fstS h1 hs')].
          -- intros he. destruct (in_dsetp_prod _ _ _ _ _ _ _ _ _ _ he) as [a [ha [e' [he' ee]]]].
             destruct (pair_inj _ _ _ _ ee) as [eb ee'].
             split.
             ++ refine (transpS (fun X => b ∈ X) (sym hA) _). exact (transpS (fun x => x ∈ _) (sym eb) ha).
             ++ apply (sndS h1). refine (transpS (fun x => x ∈ _) (sym ee') _).
                refine (transpS (fun x => e' ∈ dsetp _ _ _ _ (scons x Eb)) (sym eb) he').
        * replace (d + S m) with (S d + m) by lia.
          refine (inst_rel_ext _ _ _ _ _ _ _ h2); [intros i; reflexivity|]. intros i. cbn [tenvn tup].
          refine (trans (tenvn_ext _ _ _ _ (scons_ext _ _ _ _ (sym (pfst_pair _ _)) (fun i => eqS_refl _)) i) _).
          exact (fequal (fun x => tenvn m _ x i) (sym (psnd_pair _ _))).
      + rw h3. f_equal. lia.
      + replace (d + S m) with (S d + m) by lia. exact h4.
  Qed.
End InstTy.

Lemma nth_error_map2 {A B C} (f : A -> B -> C) l1 l2 q a b :
  nth_error l1 q = Some a -> nth_error l2 q = Some b -> nth_error (map2 f l1 l2) q = Some (f a b).
Proof.
  induction l1 as [|x l1 IH] in l2, q |- *; [destruct q; discriminate|].
  destruct l2 as [|y l2]; [destruct q; discriminate|].
  destruct q as [|q]; cbn; [intros h1 h2; injection h1 as <-; injection h2 as <-; reflexivity|exact (IH _ _)].
Qed.

(** The [q]-th declaration of a branch context. *)
Lemma branch_context_nth ind mdecl p bnames cdecl q decl dd :
  #|bnames| = #|cdecl.(cstr_args)| ->
  nth_error (case_branch_context ind mdecl p bnames cdecl) q = Some decl ->
  nth_error cdecl.(cstr_args) q = Some dd ->
  decl.(decl_type) = inst_ty p.(pparams) p.(puinst) mdecl.(ind_params) (#|cdecl.(cstr_args)| - S q) dd.(decl_type).
Proof.
  intros hl hn hd. have hq := nth_error_Some_length hd.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen in hn.
  destruct (nth_error bnames q) as [na|] eqn:hna; [|apply nth_error_None in hna; lia].
  unfold inst_case_context, cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx in hn.
  set (Γ1 := lift_context (context_assumptions (ind_params mdecl)) (0 + #|ind_params mdecl|) (cstr_args cdecl)) in hn.
  set (Γ2 := subst_context (extended_subst (ind_params mdecl) 0) 0 Γ1) in hn.
  have h1 : nth_error Γ1 q = Some (map_decl (lift (context_assumptions (ind_params mdecl))
                (#|cstr_args cdecl| - S q + (0 + #|ind_params mdecl|))) dd).
  { unfold Γ1, lift_context. rw nth_error_fold_context_k_eq hd. reflexivity. }
  have h2 : nth_error Γ2 q = Some (map_decl (subst (extended_subst (ind_params mdecl) 0) (#|cstr_args cdecl| - S q + 0))
                (map_decl (lift (context_assumptions (ind_params mdecl))
                   (#|cstr_args cdecl| - S q + (0 + #|ind_params mdecl|))) dd)).
  { unfold Γ2, subst_context. rw nth_error_fold_context_k_eq h1. unfold Γ1. rw lift_context_length. reflexivity. }
  have h3 : nth_error (subst_instance (puinst p) Γ2) q =
            Some (subst_instance (puinst p) (map_decl (subst (extended_subst (ind_params mdecl) 0) (#|cstr_args cdecl| - S q + 0))
                (map_decl (lift (context_assumptions (ind_params mdecl))
                   (#|cstr_args cdecl| - S q + (0 + #|ind_params mdecl|))) dd))).
  { rw /subst_instance /subst_instance_context /map_context_su nth_error_map h2. reflexivity. }
  have h4 := nth_error_fold_context_k_eq (@subst_instance context subst_instance_context (puinst p) Γ2) q (fun k' => subst (List.rev (pparams p)) (k' + 0)).
  rw h3 in h4. cbn in h4. rw subst_instance_length in h4.
  unfold Γ2, Γ1 in h4. rw /subst_context fold_context_k_length lift_context_length in h4.
  fold (subst_context (List.rev (pparams p)) 0 (subst_instance (puinst p) Γ2)) in h4.
  rw (nth_error_map2 _ _ _ _ _ _ hna h4) in hn. injection hn as <-. reflexivity.
Qed.

(** ** Reading recursive arguments and induction hypotheses *)

(** No arity lift along the products and the type lifts of a term.
    [FixShape.decompose_prods] reads through an arity lift (TO_REVIEW
    note 92) and [FixShape.strip_prods] does not, so the two agree on these
    terms only.  A typed type is never an arity lift, but saying so takes
    the injectivity of the declarative conversion, which the model does not
    have: the fact is read off the branch context instead, where the guard's
    [strip_prods_s] reached an inductive type ([recarg_type_spine]). *)
Fixpoint type_spine (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => type_spine B
  | tUp _ _ A => type_spine A
  | tUpA _ _ _ => false
  | _ => true
  end.

Lemma type_spine_lift n k t : type_spine (lift n k t) = type_spine t.
Proof. induction t in k |- *; cbn; auto. Qed.

Lemma type_spine_subst_instance u t : type_spine (subst_instance u t) = type_spine t.
Proof. induction t; cbn; auto. Qed.

Lemma type_spine_subst l k t : type_spine (subst l k t) -> type_spine t.
Proof. induction t in k |- *; cbn; try (intros _; reflexivity); eauto. Qed.

Lemma type_spine_inst_ty pp pu params d t : type_spine (inst_ty pp pu params d t) -> type_spine t.
Proof.
  unfold inst_ty. intros h. apply type_spine_subst in h. rw type_spine_subst_instance in h.
  apply type_spine_subst in h. rw type_spine_lift in h. exact h.
Qed.

Lemma strip_up_type_spine t : type_spine (strip_up t) = type_spine t.
Proof. induction t; cbn; auto. Qed.

Lemma strip_prods_type_spine n t Δ T :
  FixShape.strip_prods n t = Some (Δ, T) -> type_spine T -> type_spine t.
Proof.
  induction n as [|n IH] in t, Δ, T |- *; cbn; [intros h; now injection h as _ <-|].
  rw -(strip_up_type_spine t).
  destruct (strip_up t) as [| | | | | na sA sB A t2| | | | | | | | | | | | | ]; try discriminate. cbn.
  destruct (FixShape.strip_prods n t2) as [[Δ0 T0]|] eqn:e; cbn; [|discriminate].
  intros h. injection h as _ <-. exact (IH _ _ _ e).
Qed.

(** The type of a constructor's argument whose instance in a branch context
    is products down to an inductive type has no arity lift on the way. *)
Lemma recarg_type_spine pp pu params d t n s Δ T sT ind u args sI :
  FixShape.strip_prods_s n (inst_ty pp pu params d t) s = Some (Δ, T, sT) ->
  FixShape.strip_up_s T sT = (tInd ind u args, sI) -> type_spine t.
Proof.
  intros hs hup. apply (type_spine_inst_ty pp pu params d).
  apply (strip_prods_type_spine _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ hs)).
  rw -(strip_up_type_spine T). have e := FixShape.strip_up_s_fst T sT. rw hup in e. cbn in e.
  rw -e. reflexivity.
Qed.

Lemma decompose_prods_strip t s Δ T s' :
  type_spine t ->
  FixShape.decompose_prods t s = (Δ, T, s') ->
  ∑ T', (FixShape.strip_prods #|Δ| t = Some (Δ, T')) × (strip_up T' = T).
Proof.
  induction t in s, Δ, T, s' |- *; cbn;
    try (intros _ h; injection h as <- <- _; exists t; split; reflexivity);
    try (intros _ h; injection h as <- <- _; eexists; split; reflexivity).
  - intros hsp h. destruct (IHt _ _ _ _ hsp h) as [T' [h1 h2]].
    destruct #|Δ| as [|n] eqn:hn.
    + cbn in h1. injection h1 as _ e. subst T'. eexists. split; [destruct Δ; [reflexivity|discriminate]|exact h2].
    + exists T'. split; [exact h1|exact h2].
  - intros hsp. destruct (FixShape.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros h. injection h as <- <- _.
    destruct (IHt2 _ _ _ _ hsp e) as [T'' [h1 h2]]. exists T''.
    rw length_app Nat.add_comm. cbn. rw h1. split; [reflexivity|exact h2].
  - discriminate.
Qed.

Lemma wfm_strip_up P k t : wfm P k t -> wfm P k (strip_up t).
Proof. induction t; try (intros h; exact h). exact IHt. Qed.

Section Recargs.
  Context (g : genv) (v : valuation).

  Lemma uncn_tup m T Δ T' f l :
    FixShape.strip_prods m T = Some (Δ, T') -> #|l| = m -> uncn m T f (tup l) ≡ apps f l.
  Proof.
    induction m as [|m IH] in T, Δ, f, l |- *.
    - intros _ hl. destruct l; [reflexivity|discriminate].
    - up_induct T. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
      destruct l as [|a l]; [discriminate|]. intros hl. cbn [uncn tup apps].
      refine (trans (fequal2 (fun x y => uncn m B (app f x) y) (pfst_pair _ _) (psnd_pair _ _)) _).
      exact (IH _ _ _ l h' ltac:(cbn in hl; lia)).
  Qed.

  (** Through products whose last one is into a proposition, a recursive
      argument reads as the one proof. *)
  Lemma uncn_prop m T s Δ T' sI f E e :
    FixShape.strip_prods_s m T s = Some (Δ, T', sI) -> Sort.is_propositional sI -> 0 < m ->
    f ∈ interp g v E T -> e ∈ dsetp g v m T E -> uncn m T f e ≡ ∅.
  Proof.
    induction m as [|m IH] in T, s, Δ, f, E, e |- *; [lia|].
    up_induct T. destruct T; try discriminate; try (exfalso; exact nu). cbn [FixShape.strip_prods_s strip_up].
    destruct (FixShape.strip_prods_s m T2 sB) as [[[Δ0 T0] s0]|] eqn:hs; cbn [FixShape.obind]; [|discriminate].
    intros h. injection h as _ <- <-. intros hp _ hf he.
    destruct (in_dsetp_prod _ _ _ _ _ _ _ _ _ _ he) as [a [ha [e' [he' ee]]]].
    destruct (sym ee). cbn [uncn].
    refine (trans (fequal2 (fun x y => uncn m T2 (app f x) y) (pfst_pair _ _) (psnd_pair _ _)) _).
    destruct m as [|m].
    - cbn in hs. injection hs as _ _ <-. cbn [uncn]. cbn [interp] in hf. rw hp in hf.
      assert (e0 : f ≡ ∅) by (apply in_oneS; exact (propPi_sub _ _ _ hf)).
      exact (trans (fequal (fun y => app y a) e0) (app_empty a)).
    - apply (IH _ _ _ _ (scons a E) _ hs hp ltac:(lia)); [|exact he'].
      cbn [interp] in hf. destruct (Sort.is_propositional sB).
      + assert (e0 : f ≡ ∅) by (apply in_oneS; exact (propPi_sub _ _ _ hf)).
        refine (transpS (fun y => y ∈ _) (sym (trans (fequal (fun y => app y a) e0) (app_empty a))) _).
        exact (propPi_app _ _ _ _ hf ha).
      + exact (app_in_pi _ _ _ _ _ hf ha).
  Qed.

  (** The one proof is in a product, along a context of assumptions, into a
      proposition, when it is in the body at all values of the context. *)
  Lemma empty_in_it_mkProd Δ s B E :
    Forall (fun d => d.(decl_body) = None) Δ -> Sort.is_propositional s ->
    (forall bvals, #|bvals| = #|Δ| -> tsat g v (List.rev Δ) E bvals -> ∅ ∈ interp g v (tenv g v (List.rev Δ) E bvals) B) ->
    ∅ ∈ interp g v E (it_mkProd_or_LetIn Δ s B).
  Proof.
    induction Δ as [|d Δ IH] in s, B |- *; intros hΔ hs h.
    - exact (h [] eq_refl ttS).
    - inversion hΔ as [|? ? hd hΔ']; subst. rw it_mkProd_or_LetIn_cons. unfold mkProd_or_LetIn. rw hd.
      apply IH; [exact hΔ'|unfold sort_of_prod_or_LetIn; rw hd; now rw sort_of_product_propositional|].
      intros bvals hl hts. cbn [interp]. rw hs. apply empty_in_propPi. intros a ha.
      have h' := h (bvals ++ [a]) ltac:(rw length_app hl; cbn; lia).
      have hca : context_assumptions (List.rev Δ) = #|bvals| by (rw context_assumptions_rev hl; apply context_assumptions_ass; exact hΔ').
      cbn [List.rev] in h'.
      assert (hE : forall i, tenv g v (List.rev Δ ++ [d]) E (bvals ++ [a]) i ≡ scons a (tenv g v (List.rev Δ) E bvals) i).
      { intros i. refine (trans (tenv_app _ _ _ _ _ _ i) _). rw hca skipn_all_app. cbn. rw hd. cbn.
        apply scons_ext; [reflexivity|]. intros j. apply tenv_args_app. lia. }
      refine (transpS (fun X => ∅ ∈ X) (interp_ext _ _ _ _ _ hE) (h' _)).
      apply (sndS (tsat_app _ _ _ _ _ _)). split.
      + apply (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca))). exact hts.
      + rw hca skipn_all_app. cbn. rw hd. split; [|exact ttS].
        refine (transpS (fun X => a ∈ X) (interp_ext _ _ _ _ _ _) ha).
        intros i. apply sym, tenv_args_app. lia.
  Qed.
End Recargs.

(** The context of the induction hypotheses is satisfied by values each in
    its hypothesis's type, read after the ones before it. *)
Lemma sat_ass_ih_context g v brctx ihs E :
  (forall q e, nth_error ihs q = Some e ->
     E (#|ihs| - S q) ∈ interp g v (fun i => E (#|ihs| - q + i)) (FixShape.ih_type e)) ->
  sat_ass g v E (FixShape.ih_context brctx ihs).
Proof.
  unfold FixShape.ih_context.
  induction ihs as [|e0 l IH] in E |- *; intros h; [exact ttS|].
  cbn [map List.rev]. apply sat_ass_app_intro.
  - apply IH. intros q e hq. have h' := h (S q) e hq. cbn [length] in h'.
    replace (S #|l| - S (S q)) with (#|l| - S q) in h' by lia.
    replace (S #|l| - S q) with (#|l| - q) in h' by lia. exact h'.
  - rw List.length_rev length_map. cbn. split; [exact ttS|].
    have h' := h 0 e0 eq_refl. cbn [length] in h'.
    replace (S #|l| - 1) with (#|l| + 0) in h' by lia.
    refine (transpS (fun X => _ ∈ X) (interp_ext _ _ _ _ _ _) h').
    intros i. now replace (S #|l| - 0 + i) with (#|l| + S i) by lia.
Qed.

Lemma tclosed_nth P k T q d :
  tclosed P k T -> nth_error T q = Some d -> wfm P (q + k) d.(decl_type).
Proof.
  induction T as [|d0 T IH] in k, q |- *; [destruct q; discriminate|].
  cbn. intros h hq. apply andb_prop in h as [h hT]. apply andb_prop in h as [hty _].
  destruct q as [|q]; cbn in hq.
  - injection hq as <-. exact hty.
  - replace (S q + k) with (q + S k) by lia. exact (IH _ _ hT hq).
Qed.

(** A recursive argument of a constructor, as a branch context declares it:
    its arguments' values are those of the constructor's argument, and so
    are the arguments of its inductive type. *)
Lemma recarg_corr g (hg : genv_ok g) (P : kername -> bool) v ind mdecl cdecl p bnames cs N bs q decl dd
    Δd ind0 u0 args0 s0 Δ T sT i' u' args' sI bvals :
  let w := subst_instance_valuation p.(puinst) v in
  let E := tenv g w (ctel cdecl) (penv g w mdecl (map (interp g v N) p.(pparams))) bs in
  let BE := ctx_env #|cdecl.(cstr_args)| (map E (seq 0 #|cdecl.(cstr_args)|)) N in
  context_subst (subst_instance p.(puinst) mdecl.(ind_params)) p.(pparams) cs ->
  tclosed P 0 (List.rev mdecl.(ind_params)) -> tclosed P #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) ->
  #|bnames| = #|cdecl.(cstr_args)| ->
  nth_error (case_branch_context ind mdecl p bnames cdecl) q = Some decl ->
  nth_error cdecl.(cstr_args) q = Some dd ->
  FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind0 u0 args0, s0) ->
  FixShape.strip_prods_s #|Δd| decl.(decl_type) sProp = Some (Δ, T, sT) ->
  FixShape.strip_up_s T sT = (tInd i' u' args', sI) ->
  #|bvals| = #|Δd| ->
  Box ((tsat g v (List.rev Δ) (fun i => BE (S q + i)) bvals ↔
        tup bvals ∈ dsetp g w #|Δd| dd.(decl_type) (fun i => E (S q + i))) ∧
       map (interp g v (tenv g v (List.rev Δ) (fun i => BE (S q + i)) bvals)) args' ≡
       map (interp g w (tenvn #|Δd| (fun i => E (S q + i)) (tup bvals))) args0) × (i' = ind0).
Proof.
  intros w E BE hcs hcp hca hbn hdecl hdd hdec hs hup hbl.
  have hq := nth_error_Some_length hdd.
  have hty := branch_context_nth _ _ _ _ _ _ _ _ hbn hdecl hdd. rw hty in hs.
  have hwd : wfm P (#|cstr_args cdecl| - S q + #|ind_params mdecl|) dd.(decl_type).
  { apply (tclosed_nth P _ (List.rev (cstr_args cdecl)) _ dd hca).
    rw -nth_error_rev; [lia|exact hdd]. }
  destruct (decompose_prods_strip _ _ _ _ _ (recarg_type_spine _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hup) hdec)
    as [Tc [hstrip hTc]].
  assert (hrel : inst_rel g v p.(pparams) p.(puinst) mdecl.(ind_params) N (#|cstr_args cdecl| - S q)
                   (fun i => BE (S q + i)) (fun i => E (S q + i))).
  { split; [|split].
    - intros i hi. unfold BE, ctx_env. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : S q + i < #|cstr_args cdecl|)).
      rw nth_map_seq; [lia|]. reflexivity.
    - intros i. unfold BE. replace (S q + (#|cstr_args cdecl| - S q + i)) with (#|cstr_args cdecl| + i) by lia.
      rw ctx_env_after. reflexivity.
    - intros i hi. replace (S q + (#|cstr_args cdecl| - S q + i)) with (#|ctel cdecl| + i)
        by (unfold ctel; rw List.length_rev; lia).
      unfold E. refine (trans (tenv_shift _ _ _ _ _ _) _). reflexivity. }
  destruct (inst_ty_prods g hg P v _ _ _ cs N hcs hcp #|Δd| _ _ _ _ _ _ _ _ _ _ bvals hstrip hs hwd hrel hbl)
    as [[h12] [h3 h4]].
  destruct (inst_ty_ind (pparams p) (puinst p) (ind_params mdecl) (#|cstr_args cdecl| - S q + #|Δd|) ind0 u0 args0)
    as [u1 e1].
  have hT := FixShape.strip_up_s_fst T sT. rw hup in hT. cbn in hT.
  rw h3 (inst_ty_strip_up_ind _ _ _ _ _ _ _ _ hTc) e1 in hT. injection hT as -> _ ->.
  have h4' := wfm_strip_up _ _ _ h4. rw hTc in h4'. clear h4. rename h4' into h4.
  split; [|reflexivity]. constructor. destruct h12 as [h1 h2]. split; [exact h1|].
  rw map_map. apply map_eqS. cbn in h4. apply andb_prop in h4 as [_ h4].
  eapply All_impl; [exact (forallb_All _ _ h4)|]. intros t ht. constructor.
  refine (inst_ty_sem g hg P v _ _ _ cs N hcs hcp _ _ _ _ _ h2).
  replace (#|Δd| + (#|cstr_args cdecl| - S q + #|ind_params mdecl|)) with
    (#|cstr_args cdecl| - S q + #|Δd| + #|ind_params mdecl|) by lia.
  exact ht.
Qed.

End ModelFixOk.
