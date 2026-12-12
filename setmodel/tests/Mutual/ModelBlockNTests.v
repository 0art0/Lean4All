(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedDec.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedGen.

(** * A rose-tree block, nested through a container, in the parallel records
    (run 242, T4; opt-in, [_RocqTests.in])

    The constructor [node : A -> list (rose A) -> rose A] of a block [rose],
    nested through a container [ind_list] of another kernel name, is
    positive in the nested sense ([postel_n]) without the nested-to-mutual
    encoding: its last field is accessible ([acc_nested1]) from the
    container's least-tuple invariant ([container_inv]) and the block's own
    structural occurrence ([acc_of_mpos]). *)
Module ModelBlockNTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedGen.ModelNestedGen Z C.
Import L.
Set Default Goal Selector "!".

Section Rose.
Context (n : nat) (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body)
  (idecl : one_inductive_body).
Context (hat : mdecl_at_i kn mdecl idecl (mkInd kn 0)) (hreal : ind_realargs idecl = 0).
Context (ind_list : inductive) (hl : inductive_mind ind_list <> kn) (ul : Instance.t).
Context (ci : forall v, container_inv n g0 ind_list ul v).

Definition rose_self : term := tInd (mkInd kn 0) (abstract_ind_instance mdecl) [].
Definition rose_field : term := tInd ind_list ul [rose_self].

Lemma rose_self_small bnd (hb : forall j, bnd j ∈ 𝕍 n) v γ X :
  AC.TSp n X -> opT g0 kn bnd v γ rose_self X ∈ 𝕍 n.
Proof.
  intros _. unfold opT, rose_self. cbn [interp gfam g_ind map].
  destruct (inductive_mind (mkInd kn 0) == kn) eqn:e; cbn [inductive_mind] in e.
  - apply (sub_in_univ n _ (bnd 0)); [|exact (hb 0)]. intros x hx. apply ZFincomp in hx. exact (fstS hx).
  - rw eqb_refl in e. discriminate.
Qed.

Lemma rose_field_apos bnd (hb : forall j, bnd j ∈ 𝕍 n) : apos n g0 kn bnd rose_field.
Proof.
  intros v γ. unfold rose_field.
  refine (acc_nested1 n g0 kn bnd ind_list ul v γ rose_self [] (ci v) hl _ (rose_self_small bnd hb v γ) All_nil).
  refine (acc_of_mpos n g0 kn bnd mdecl [] rose_self _ v γ).
  unfold rose_self. apply (mpos_concl _ _ _ [] _ idecl); [cbn; now rw hreal|constructor|exact hat].
Defined.

Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.

Definition rose_ctor_tel (s : sort) : list context_decl :=
  [vass (bn "A") (Sort.super s) (tSort s); vass (bn "x") s (tRel 0); vass (bn "ts") s rose_field].

Lemma rose_postel_n s :
  postel_n kn mdecl 0 n g0 (rose_ctor_tel s) rose_self.
Proof.
  apply ptn_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
  apply ptn_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
  apply ptn_nest; [reflexivity|exact rose_field_apos|].
  apply (ptn_nil _ _ _ _ _ (empty_ext empty_global_env) []).
  intros ind u args e. inversion e. constructor.
Qed.

(** Run 243: a one-body, one-constructor block whose constructor telescope
    is [rose_ctor_tel s] gets the semantic positivity field [GM.bo_pos]
    (with [g0 := block_base g kn mdecl]) from [rose_postel_n] and the
    bridge premise [nest_bridge]; no nested-to-mutual encoding. *)
Lemma rose_ctor_mono s cdecl
  (hbodies : mdecl.(ind_bodies) = [idecl]) (hctors : idecl.(ind_ctors) = [cdecl])
  (htel : ptel mdecl ++ ctel cdecl = rose_ctor_tel s)
  (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hb : nest_bridge n g0 kn mdecl) :
  ctor_mono g0 kn mdecl.
Proof.
  apply (ctor_mono_of_postel_n n g0 kn mdecl hnpars hb).
  intros j jd k cd hj hk. rw hbodies in hj.
  destruct j as [|[|j]]; cbn in hj; [|discriminate|discriminate].
  injection hj as <-. rw hctors in hk.
  destruct k as [|[|k]]; cbn in hk; [|discriminate|discriminate].
  injection hk as <-. rw htel hconcl. exact (rose_postel_n s).
Qed.

(** Run 244: the bridge premise of [rose_ctor_mono] is unsatisfiable for a
    container that, like every recursive block of the model
    ([ModelBlockN.rec_block_params]), has values only at parameters of a
    level [m] ([hpar]), that is inhabited at the empty parameter ([hnil],
    e.g. [nil]), when the rose body is not propositional and its level at
    some valuation is [>= m] ([hlvl]; for the real [rose A : Type@{l}]
    over [list : Type@{l} -> Type@{l}], every valuation).  The full family
    makes the rose fibre the whole bound [𝕍 (lvl w' s)], at which the
    container is empty.  So [nest_bridge] / [ctor_mono] over all families
    cannot be discharged; see [design/R244-nested-env.md]. *)
Lemma rose_nest_bridge_false w m y
  (hbodies : mdecl.(ind_bodies) = [idecl])
  (hsort : Sort.is_propositional idecl.(ind_sort) = false)
  (hlvl : m <= lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) idecl.(ind_sort))
  (hpar : forall P z, z ∈ g0.(g_ind) ind_list ul w [P] -> P ∈ 𝕍 m)
  (hnil : forall P, (forall x, x ∈ P -> FalseS) -> y ∈ g0.(g_ind) ind_list ul w [P]) :
  nest_bridge n g0 kn mdecl -> FalseS.
Proof.
  intros hb.
  pose (R0 := fun (_ : valuation) (_ : nat) (_ : list ZFSet) (_ : ZFSet) => FalseS).
  pose (R1 := fun (_ : valuation) (_ : nat) (_ : list ZFSet) (_ : ZFSet) => TrueS).
  assert (hle : vfam_le R0 R1) by (intros w' j a x h; exact ttS).
  pose proof (hb R0 R1 w hle rose_field (fun bnd hbd => rose_field_apos bnd hbd) (fun _ => ∅)) as hs.
  unfold rose_field, rose_self in hs. cbn [interp map gV g_ind inductive_mind inductive_ind] in hs.
  destruct (ind_list.(inductive_mind) == kn) eqn:e; [apply eqb_eq in e; now destruct (hl e)|].
  rw eqb_refl in hs.
  set (w' := subst_instance_valuation (abstract_ind_instance mdecl) w) in *.
  refine (checked_container_not_mono g0 ind_list ul w [] m _ _ y hpar (hnil _ _) _ hs).
  - intros x hx. apply ZFincomp in hx. exact (sndS hx).
  - apply (univ_not_in_le (lvl w' idecl.(ind_sort)) m); [exact hlvl|].
    intros x hx. apply ZFincomp. split; [|exact ttS].
    unfold bbnd. rw hbodies. cbn. rw hsort. exact hx.
Qed.

End Rose.

(** Run 246 (design note R245): bounded positivity for the rose block.  The
    container's level may depend on the valuation; the semantic positivity
    field [ctor_mono] needs a closed invariant bound with small rose fibres. *)
Section RoseB.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (idecl : one_inductive_body).
Context (ind_list : inductive) (hl : inductive_mind ind_list <> kn) (ul : Instance.t).
(** The container's level may depend on the valuation (e.g. [list@{l}] at
    the rose's own level). *)
Context (nc : valuation -> nat) (ci : forall v, container_inv (nc v) g0 ind_list ul v).

(** [container_mono] is the generic one of ModelNestedMono (run 248). *)

Let wa (w : valuation) := subst_instance_valuation (abstract_ind_instance mdecl) w.

(** A bound whose rose fibre is small at every valuation. *)
Definition rose_small (B : vfam) : SProp :=
  forall w, fib (bbnd mdecl (wa w)) (B (wa w)) 0 [] ∈ 𝕍 (nc w).

Lemma rose_field_mono B R R' w γ : rose_small B -> vfam_le R R' -> vfam_le R' B ->
  interp (gV g0 kn mdecl R) w γ (rose_field kn mdecl ind_list ul) ⊂ interp (gV g0 kn mdecl R') w γ (rose_field kn mdecl ind_list ul).
Proof.
  intros hB hR hRB. unfold rose_field, rose_self. cbn [interp map gV g_ind inductive_mind inductive_ind].
  destruct (ind_list.(inductive_mind) == kn) eqn:e; [apply eqb_eq in e; now destruct (hl e)|].
  rw eqb_refl. fold (wa w).
  assert (h' : fib (bbnd mdecl (wa w)) (R' (wa w)) 0 [] ∈ 𝕍 (nc w)).
  { apply (sub_in_univ (nc w) _ _ (fib_mono _ _ _ _ _ (hRB (wa w))) (hB w)). }
  assert (h : fib (bbnd mdecl (wa w)) (R (wa w)) 0 [] ∈ 𝕍 (nc w)).
  { apply (sub_in_univ (nc w) _ _ (fib_mono _ _ _ _ _ (hR (wa w))) h'). }
  exact (container_mono _ _ _ _ _ (ci w) _ _ [] h h' (fib_mono _ _ _ _ _ (hR (wa w)))).
Qed.

Section Ctor.
Context (s : sort) (cdecl : constructor_body)
  (hbodies : mdecl.(ind_bodies) = [idecl]) (hctors : idecl.(ind_ctors) = [cdecl])
  (htel : ptel mdecl ++ ctel cdecl = rose_ctor_tel kn mdecl ind_list ul s)
  (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self kn mdecl)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).

Lemma rose_tel_mono_below B : rose_small B -> tel_mono_below g0 kn mdecl B.
Proof.
  intros hB R R' w j jd k cd hR hRB hj hk ind u l he γ bs.
  rw hbodies in hj. destruct j as [|[|j]]; cbn in hj; [|discriminate|discriminate].
  injection hj as <-. rw hctors in hk.
  destruct k as [|[|k]]; cbn in hk; [|discriminate|discriminate].
  injection hk as <-. rw hconcl in he. unfold rose_self in he. injection he as _ _ <-.
  split; [|reflexivity].
  rw htel. unfold rose_ctor_tel. cbn [tsat decl_body vass].
  intros [h1 [h2 [h3 _]]]. split; [exact h1|split; [exact h2|split; [|exact ttS]]].
  exact (rose_field_mono B R R' w _ hB hR hRB _ h3).
Qed.

Lemma rose_ctor_mono_below B : rose_small B -> ctor_mono_below g0 kn mdecl B.
Proof. intros hB. exact (ctor_mono_below_of_tel g0 kn mdecl hnpars B (rose_tel_mono_below B hB)). Qed.

(** The new [ctor_mono] (the [GM.bo_pos] field) of the rose block, from a
    small closed invariant bound: the remaining premise. *)
Theorem rose_ctor_mono_bounded B :
  vfam_inv B -> vfam_le (blockΨ g0 kn mdecl B) B -> rose_small B -> ctor_mono g0 kn mdecl.
Proof. intros hi hc hs. exact (ctor_mono_intro g0 kn mdecl B hi hc (rose_ctor_mono_below B hs)). Qed.
End Ctor.

(** The R244 counterexample is the full family, which is not small when the
    container's level is at most the rose's: it is excluded by [rose_small]. *)
Lemma rose_full_not_small w
  (hbodies : mdecl.(ind_bodies) = [idecl])
  (hsort : Sort.is_propositional idecl.(ind_sort) = false)
  (hlvl : nc w <= lvl (wa w) idecl.(ind_sort)) :
  rose_small vfam_full -> FalseS.
Proof.
  intros hs. refine (univ_not_in_le (lvl (wa w) idecl.(ind_sort)) (nc w) _ hlvl _ (hs w)).
  intros x hx. apply ZFincomp. split; [|exact ttS].
  unfold bbnd. rw hbodies. cbn. rw hsort. exact hx.
Qed.
(** When the container lives strictly above the rose, the full family is
    small: the remaining premise is discharged and the rose block gets the
    new field outright. *)
Lemma rose_full_small (hbodies : mdecl.(ind_bodies) = [idecl])
  (hlt : forall w, lvl (wa w) idecl.(ind_sort) < nc w) : rose_small vfam_full.
Proof.
  intros w. refine (sub_in_univ (nc w) _ (bbnd mdecl (wa w) 0) _ _).
  - intros x hx. apply ZFincomp in hx. exact (fstS hx).
  - unfold bbnd. rw hbodies. cbn. destruct (Sort.is_propositional (ind_sort idecl)).
    + apply oneS_in_univ.
    + have h := hlt w. refine (univ_le_incl h _ (ZFuniv_hierarchy _)).
Qed.

Theorem rose_ctor_mono_high (s : sort) (cdecl : constructor_body)
  (hbodies : mdecl.(ind_bodies) = [idecl]) (hctors : idecl.(ind_ctors) = [cdecl])
  (htel : ptel mdecl ++ ctel cdecl = rose_ctor_tel kn mdecl ind_list ul s)
  (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self kn mdecl)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hlt : forall w, lvl (wa w) idecl.(ind_sort) < nc w) : ctor_mono g0 kn mdecl.
Proof.
  refine (rose_ctor_mono_bounded s cdecl hbodies hctors htel hconcl hnpars vfam_full _ _
            (rose_full_small hbodies hlt)).
  - intros w w' _ j args x _. exact ttS.
  - intros w j args x _. exact ttS.
Qed.
End RoseB.

(** The old syntactic route still gives the new field (R245 Q3). *)
Lemma q3_postel g0 kn mdecl
  (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)) :
  ctor_mono g0 kn mdecl.
Proof. exact (ctor_mono_of_postel g0 kn mdecl hnp hpos). Qed.

(** The [ModelNestedLawfulSlices] repair, shape-checked: the unbounded
    operator monotonicity of a syntactically positive block. *)
Lemma slices_shape g0 kn md (hnp : md.(ind_npars) = context_assumptions md.(ind_params))
  (hpar : forall R R' w, tagree (gV g0 kn md R) w (gV g0 kn md R') w (ptel md))
  (hpos : forall j idecl k cdecl, nth_error md.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn md j (ptel md ++ ctel cdecl) (cstr_concl kn md j cdecl)) R S :
  vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S).
Proof.
  intros _ _ below. refine (blockΨ_mono_all g0 kn md hnp _ R S _ below).
  - exact hpar.
  - exact (ctor_fits_vmono g0 kn md hnp hpos).
Qed.

(** Run 246 (T2) proved the same-level case by hand (section RoseSL: the
    accessible least tuple [rs_T] as bound).  Run 248 (T2) replaced it by the
    generic [nested_ctor_mono] of ModelNestedMono; see [rose_hmono] below. *)

(** ** Run 247, T1: the container invariant of the real [list]

    [list (A : Type@{1}) : Type@{1}] with [nil] and [cons a l], declared
    under its own kernel name.  Since run 248 its container invariant
    [list_container_inv] is an instance of the generic [container_inv_gen]
    ([ModelContainerGen]): no hand-built operator or agreement proof. *)
Definition list_kn : kername := (MPfile ["SetModelR247"], "list").
Definition list_ind : inductive := mkInd list_kn 0.
Definition list_tA : term := tSort Sort.type1.
Definition list_nil : constructor_body :=
  {| cstr_name := "nil"; cstr_args := []; cstr_indices := []; cstr_type := list_tA; cstr_arity := 0 |}.
Definition list_cons : constructor_body :=
  {| cstr_name := "cons";
     cstr_args := [vass (bn "l") Sort.type1 (tInd list_ind [] [tRel 1]); vass (bn "a") Sort.type1 (tRel 0)];
     cstr_indices := []; cstr_type := list_tA; cstr_arity := 2 |}.
Definition list_body : one_inductive_body :=
  {| ind_name := "list"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd (bn "A") (Sort.super Sort.type1) (Sort.super Sort.type1) list_tA list_tA;
     ind_type_sort := Sort.super (Sort.super Sort.type1); ind_kelim := Some IntoAny;
     ind_ctors := [list_nil; list_cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition list_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass (bn "A") (Sort.super Sort.type1) list_tA];
     ind_bodies := [list_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.


(** The parameter [A] of [list], and the side conditions of the generic
    container invariant [container_inv_gen] (run 248, T1).  The joint
    operator, its accessibility and its agreement with the block's own
    operator all come from the telescopes. *)
Definition list_dP : context_decl := vass (bn "A") (Sort.super Sort.type1) list_tA.

Lemma list_hbodies j idecl : nth_error list_mdecl.(ind_bodies) j = Some idecl ->
  body_ok list_kn list_mdecl 0 idecl.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. vm_compute. reflexivity. Qed.

Lemma list_hlvl w j idecl : nth_error list_mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = 1.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. reflexivity. Qed.
Section ListBlock.
Context (gb : genv).

Lemma list_hnpars : list_mdecl.(ind_npars) = context_assumptions list_mdecl.(ind_params).
Proof. reflexivity. Qed.

Lemma list_hpar R R' w : tagree (gV gb list_kn list_mdecl R) w (gV gb list_kn list_mdecl R') w (ptel list_mdecl).
Proof. cbn. split; [intros γ; reflexivity|exact ttS]. Qed.

Lemma list_hpos j idecl k cdecl : nth_error list_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel list_kn list_mdecl j (ptel list_mdecl ++ ctel cdecl) (cstr_concl list_kn list_mdecl j cdecl).
Proof.
  intros hj hk. destruct j as [|j]; [|cbn in hj; destruct j; discriminate].
  cbn in hj. injection hj as <-. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate];
    injection hk as <-.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) [vass (bn "A") Sort.type1 list_tA]).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|refine (mpos_concl list_kn list_mdecl _ [tRel 1] list_ind list_body eq_refl _ _); [repeat constructor|split; reflexivity]|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 list_tA) 3)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
Qed.

Lemma list_hmono : ctor_mono gb list_kn list_mdecl.
Proof. exact (ctor_mono_of_postel gb list_kn list_mdecl list_hnpars list_hpos). Qed.

Lemma list_hΨ R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ gb list_kn list_mdecl R) (blockΨ gb list_kn list_mdecl S).
Proof.
  intros _ _ below. exact (blockΨ_mono_all gb list_kn list_mdecl list_hnpars list_hpar R S
    (ctor_fits_vmono gb list_kn list_mdecl list_hnpars list_hpos) below).
Qed.

Context (hgb : genv_ok gb).

Lemma list_hPin w P : P ∈ 𝕍 1 -> P ∈ interp gb w junk list_dP.(decl_type).
Proof. intros h. exact h. Qed.

Lemma list_hPout w P : P ∈ interp gb w junk list_dP.(decl_type) -> P ∈ 𝕍 1.
Proof. intros h. exact h. Qed.

Lemma list_hfs w j idecl k cdecl i d γ : nth_error list_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  is_par (0 + i) d.(decl_type) = false -> rview list_kn list_mdecl (0 + i) d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 1) -> interp gb w γ d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi hp hr _.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|[|k]]; [| |destruct k; discriminate]; injection hk as <-;
    destruct i as [|[|i]]; cbn in hi; try discriminate; try (destruct i; discriminate);
    injection hi as <-; vm_compute in hp, hr; discriminate.
Qed.

Lemma list_hqs w qs : #|qs| = 0 -> Gq gb [] w qs -> forall m, γq qs m ∈ 𝕍 1.
Proof. destruct qs; [|discriminate]. intros _ _ [|m]; apply empty_in_univ. Qed.

(** The container invariant of [list], by the generic theorem. *)
Theorem list_container_inv_gen (g : genv) u v
  (heq : forall args, g.(g_ind) list_ind u v args ≡
     fib (bbnd list_mdecl (subst_instance_valuation u v))
         (block_lfp gb list_kn list_mdecl (subst_instance_valuation u v)) 0 args) :
  container_inv 1 g list_ind u v.
Proof.
  exact (container_inv_gen gb list_kn list_mdecl 0 [] hgb (fun _ => 1) list_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl list_hbodies list_hPin list_hPout list_hlvl list_hfs list_hqs list_hnpars list_hpar
    list_hmono list_hΨ (fun _ _ _ => eq_refl) (fun _ => eq_refl) g list_ind 0 u v heq).
Qed.

Lemma list_fib_small w P idx : P ∈ 𝕍 1 ->
  fib (bbnd list_mdecl w) (block_lfp gb list_kn list_mdecl w) 0 (P :: idx) ∈ 𝕍 1.
Proof.
  exact (fib_lfp_small_gen gb list_kn list_mdecl 0 [] hgb (fun _ => 1) list_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl list_hbodies list_hPin list_hPout list_hlvl list_hfs list_hqs list_hnpars list_hpar
    list_hmono list_hΨ (fun _ _ _ => eq_refl) (fun _ => eq_refl) w 0 P idx).
Qed.
End ListBlock.


Definition list_env_g : genv := genv_of [(list_kn, InductiveDecl list_mdecl)].

(** The container invariant of [list] in the environment that declares it. *)
Theorem list_container_inv u v : container_inv 1 list_env_g list_ind u v.
Proof.
  apply (list_container_inv_gen (block_base (genv_of []) list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok []))).
  intros args. reflexivity.
Qed.

(** * Run 247, T2: the [block_ok] of [list] and of [rose] nested through [list]

    Concrete monomorphic declarations: [list (A : Type@{1}) : Type@{1}] and
    [rose : Type@{1}] with [node (A : Type@{0}) (x : A) (ts : list rose)].
    [rose_hmono] is the generic [nested_ctor_mono] (run 248) with [rose_ci]
    from the generic container invariant; every [block_ok] field is proved
    directly (no typing derivation, no [plain_decl]). *)


Definition r_univs : ContextSet.t := ContextSet.empty.
Lemma list_supported : supported_decl list_kn list_mdecl.
Proof. apply supported_declb_spec. vm_compute. reflexivity. Qed.

Definition list_Σr : global_env := mk_global_env r_univs [] Retroknowledge.empty.
Definition list_g : genv := genv_of [].

Lemma list_lfp_small w A idx : A ∈ 𝕍 1 ->
  fib (bbnd list_mdecl w) (block_lfp (block_base list_g list_kn list_mdecl) list_kn list_mdecl w) 0 (A :: idx) ∈ 𝕍 1.
Proof.
  exact (list_fib_small (block_base list_g list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok [])) w A idx).
Qed.

Lemma list_step_small v A : A ∈ 𝕍 1 -> g_ind (block_step list_g list_kn list_mdecl) list_ind [] v [A] ∈ 𝕍 1.
Proof. intros hA. exact (list_lfp_small _ A [] hA). Qed.

Lemma list_bo_small {cf : checker_flags} i idecl k cdecl v pv : nth_error list_mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions list_mdecl.(ind_params) ->
    tsat (block_step list_g list_kn list_mdecl) v (ptel list_mdecl) junk pv ->
    Box (tsmall (block_step list_g list_kn list_mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step list_g list_kn list_mdecl) v list_mdecl pv)).
Proof.
  intros hi hk hs hl hp. destruct i as [|i]; [|destruct i; discriminate]. cbn in hi. injection hi as <-.
  destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; injection hk as <-.
  - constructor. exact ttS.
  - constructor. destruct pv as [|A [|? ?]]; cbn in hl; try discriminate.
    cbn in hp. destruct hp as [hA _]. cbn -[block_step]. split; [exact hA|]. intros a _.
    split; [exact (list_step_small v A hA)|]. intros; exact ttS.
Qed.
Lemma r_udecl_mono : on_udecl r_univs Monomorphic_ctx.
Proof.
  split; [|split].
  - intros l hl. cbn in hl. apply LevelSet.empty_spec in hl. destruct hl.
  - intros c hc. cbn in hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
  - exists {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}.
    intros c hc. cbn in hc. apply UnivConstraintSet.union_spec in hc.
    destruct hc as [hc|hc]; apply UnivConstraintSet.empty_spec in hc; destruct hc.
Qed.

Ltac one_body hi := let i := match type of hi with nth_error _ ?i = _ => i end in
  destruct i as [|i]; [|destruct i; discriminate]; cbn in hi; injection hi as <-.

Definition list_block_ok {cf : checker_flags} : GM.block_ok list_Σr list_g list_kn list_mdecl.
Proof.
  constructor.
  - exact r_udecl_mono.
  - reflexivity.
  - intros i idecl hi. one_body hi. constructor; [reflexivity|reflexivity|].
    repeat constructor.
  - intros i idecl k cdecl v pv hi hk _. exact (list_bo_small i idecl k cdecl v pv hi hk).
  - intros i idecl s k cdecl hi. one_body hi. discriminate.
  - intros i idecl s cdecl v pv bs hi. one_body hi. discriminate.
  - intros i idecl hi. one_body hi. discriminate.
  - exact (list_hmono _).
  - intros i idecl hi. one_body hi. intros h; now destruct h.
  - intros i idecl cdecl v pv bs hi. one_body hi. intros h; now destruct h.
  - intros i idecl k cdecl q dd Δd ind' u' args' s' hi hk hq hb hd hm. one_body hi.
    destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; injection hk as <-.
    + destruct q; discriminate.
    + destruct q as [|[|q]]; cbn in hq; [| |destruct q; discriminate]; injection hq as <-;
        cbn in hd; inversion hd; subst.
      split; [reflexivity|split; reflexivity].
  - intros i idecl hi. one_body hi. reflexivity.
  - intros i idecl k cdecl v pv bs hi. one_body hi. intros. constructor. exact ttS.
  - intros vr i idecl u u' v v' args hv. discriminate.
Qed.
Definition rose_kn : kername := (MPfile ["SetModelR247"], "rose").
Definition rose_ind : inductive := mkInd rose_kn 0.
Definition rose_node : constructor_body :=
  {| cstr_name := "node";
     cstr_args := [vass (bn "ts") Sort.type0 (tInd list_ind [] [tInd rose_ind [] []]);
                   vass (bn "x") Sort.type0 (tRel 0);
                   vass (bn "A") (Sort.super Sort.type0) (tSort Sort.type0)];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 3 |}.
Definition rose_body : one_inductive_body :=
  {| ind_name := "rose"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [rose_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition rose_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [rose_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition rose_Σr : global_env := mk_global_env r_univs [(list_kn, InductiveDecl list_mdecl)] Retroknowledge.empty.
Definition rose_g : genv := genv_of [(list_kn, InductiveDecl list_mdecl)].
Definition rose_g0 : genv := block_base rose_g rose_kn rose_mdecl.
Definition rose_nc : valuation -> nat := fun _ => 1.

Definition rose_ci v : container_inv (rose_nc v) rose_g0 list_ind [] v :=
  list_container_inv_gen (block_base list_g list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok [])) rose_g0 [] v (fun args => eqS_refl _).

Lemma rose_hU w : interp_sort w Sort.type0 ∈ 𝕍 (rose_nc w).
Proof. exact (ZFuniv_hierarchy 0). Qed.
Lemma rose_hg0 : genv_ok rose_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.
Lemma rose_hnc w w' : vagree w w' -> rose_nc w = rose_nc w'.
Proof. reflexivity. Qed.

(** Run 248, T2: [rose_hmono] is an instance of the generic [nested_ctor_mono]. *)
Definition rose_cs : list (inductive × Instance.t) := [(list_ind, [])].

Definition rose_cis w k :
  container_inv (rose_nc w) rose_g0 (fst (nth k rose_cs (list_ind, []))) (snd (nth k rose_cs (list_ind, []))) w.
Proof. destruct k as [|[|k]]; exact (rose_ci w). Defined.

Lemma rose_hfs w j idecl k cdecl i d γ :
  nth_error rose_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  self_view rose_kn rose_mdecl d.(decl_type) = None -> nest_view rose_kn rose_mdecl rose_cs d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 (rose_nc w)) -> interp rose_g0 w γ d.(decl_type) ∈ 𝕍 (rose_nc w).
Proof.
  intros hj hk hi hs hn hγ.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|[|[|i]]]]; vm_compute in hi; try discriminate; injection hi as <-.
  - exact (rose_hU w).
  - exact (hγ 0).
  - vm_compute in hn. discriminate.
Qed.

Lemma rose_hbodies j idecl : nth_error rose_mdecl.(ind_bodies) j = Some idecl ->
  nbody_ok rose_kn rose_mdecl rose_cs idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

Lemma rose_hmono : ctor_mono rose_g0 rose_kn rose_mdecl.
Proof.
  exact (nested_ctor_mono rose_g0 rose_kn rose_mdecl rose_cs (list_ind, []) rose_nc rose_cis rose_hfs
           rose_hbodies rose_hg0 rose_hnc (fun _ => eq_refl) eq_refl eq_refl).
Qed.

Lemma rose_lfp_small v :
  fib (bbnd rose_mdecl (subst_instance_valuation [] v)) (block_lfp rose_g0 rose_kn rose_mdecl (subst_instance_valuation [] v)) 0 [] ∈ 𝕍 1.
Proof.
  exact (nested_lfp_small rose_g0 rose_kn rose_mdecl rose_cs (list_ind, []) rose_nc rose_cis rose_hfs
           rose_hbodies rose_hg0 rose_hnc (fun _ => eq_refl) eq_refl eq_refl v 0 []).
Qed.
Lemma rose_supported : supported_decl rose_kn rose_mdecl.
Proof. apply supported_declb_spec. vm_compute. reflexivity. Qed.

Lemma rose_bo_small i idecl k cdecl v pv : nth_error rose_mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions rose_mdecl.(ind_params) ->
    tsat (block_step rose_g rose_kn rose_mdecl) v (ptel rose_mdecl) junk pv ->
    Box (tsmall (block_step rose_g rose_kn rose_mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step rose_g rose_kn rose_mdecl) v rose_mdecl pv)).
Proof.
  intros hi hk _ _ _.
  refine (nested_bo_small rose_g0 rose_kn rose_mdecl rose_cs (list_ind, []) rose_nc rose_cis rose_hfs
           rose_hbodies rose_hg0 rose_hnc (fun _ => eq_refl) eq_refl eq_refl rose_g eq_refl
           eq_refl _ i idecl k cdecl v pv hi hk).
  intros w j jd hj. destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-. reflexivity.
Qed.

Definition rose_block_ok {cf : checker_flags} : GM.block_ok rose_Σr rose_g rose_kn rose_mdecl.
Proof.
  constructor.
  - exact r_udecl_mono.
  - reflexivity.
  - intros i idecl hi. one_body hi. constructor; [reflexivity|reflexivity|].
    repeat constructor.
  - intros i idecl k cdecl v pv hi hk _. exact (rose_bo_small i idecl k cdecl v pv hi hk).
  - intros i idecl s k cdecl hi. one_body hi. discriminate.
  - intros i idecl s cdecl v pv bs hi. one_body hi. discriminate.
  - intros i idecl hi. one_body hi. discriminate.
  - exact rose_hmono.
  - intros i idecl hi. one_body hi. intros h; now destruct h.
  - intros i idecl cdecl v pv bs hi. one_body hi. intros h; now destruct h.
  - intros i idecl k cdecl q dd Δd ind' u' args' s' hi hk hq hb hd hm. one_body hi.
    destruct k as [|k]; cbn in hk; [|destruct k; discriminate]; injection hk as <-.
    destruct q as [|[|[|q]]]; cbn in hq; [| | |destruct q; discriminate]; injection hq as <-;
      cbn in hd; inversion hd; subst; discriminate.
  - intros i idecl hi. one_body hi. reflexivity.
  - intros i idecl k cdecl v pv bs hi. one_body hi. intros. constructor. exact ttS.
  - intros vr i idecl u u' v v' args hv. discriminate.
Qed.

(** * Run 247, T3: [env_model] of the environment [list; rose]

    Two applications of [env_model_cons] from the empty environment.  The
    premise [wf Σ0] of [env_model_cons] is discharged for the empty global
    environment with no universe constraints; the typeclass instances stay
    as theorem arguments. *)

Definition r_Σ0 : global_env := mk_global_env r_univs [] Retroknowledge.empty.

Lemma r_Σ0_wf {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} : wf r_Σ0.
Proof.
  split; [|constructor]. constructor. split; [|split].
  - intros c hc. cbn in hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
  - intros l hl. cbn in hl. unfold global_levels in hl. apply LevelSet.union_spec in hl.
    destruct hl as [hl|hl]; [cbn in hl; apply LevelSet.empty_spec in hl; destruct hl|].
    apply LevelSet.singleton_spec in hl. subst l. reflexivity.
  - exists {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}. intros c hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
Qed.

Lemma r_env0 {cf : checker_flags} : env_model (mk_global_env r_univs [] Retroknowledge.empty).
Proof. constructor; try reflexivity; intros *; intros hc; exfalso; first [exact hc|exact (proj1 hc)]. Qed.

Theorem list_env_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  env_model (mk_global_env r_univs [(list_kn, InductiveDecl list_mdecl)] Retroknowledge.empty).
Proof.
  refine (env_model_cons r_univs Retroknowledge.empty list_kn (InductiveDecl list_mdecl) [] r_Σ0
            r_Σ0_wf eq_refl _ r_env0 _).
  - constructor.
  - split; [exact list_supported|exact list_block_ok].
Qed.
(** The environment [list; rose]: [rose] is nested through [list] at the
    level of [list] itself, without the nested-to-mutual encoding. *)
Theorem list_rose_env_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  env_model (mk_global_env r_univs [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)]
               Retroknowledge.empty).
Proof.
  refine (env_model_cons r_univs Retroknowledge.empty rose_kn (InductiveDecl rose_mdecl) _ r_Σ0
            r_Σ0_wf eq_refl _ list_env_model _).
  - constructor; [|constructor]. cbn. discriminate.
  - split; [exact rose_supported|exact rose_block_ok].
Qed.

(** * Run 250, T3: [rose] through the generic [GMB.block_ok_of]

    [GMB.block_ok_of] accepts a block given by its semantic data
    ([GMB.nested_shape]): the run-248 [nested_ctor_mono] and
    [nested_lfp_small] supply its constructors' monotonicity and the
    smallness of its least tuple; [ctor_kfree] and [recarg_ok] are
    computed.  The checker's verdict ([on_inductive]) and [wf] of the
    environment [list] stay premises: no derivation of them is in the tree
    for a block nested through a container, and [on_inductive] holds an
    abstract [positive_inductive]. *)
Lemma rose_kfree i idecl k cdecl : nth_error rose_mdecl.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> ctor_kfree rose_kn rose_mdecl i cdecl.
Proof.
  intros hi hk. one_body hi. destruct k as [|k]; cbn in hk; [|destruct k; discriminate].
  injection hk as <-. vm_compute. reflexivity.
Qed.

Lemma rose_recarg : recarg_ok rose_kn rose_mdecl.
Proof.
  intros i idecl k cdecl q dd Δd ind' u' args' s' hi hk hq hb hd hm. one_body hi.
  destruct k as [|k]; cbn in hk; [|destruct k; discriminate]; injection hk as <-.
  destruct q as [|[|[|q]]]; cbn in hq; [| | |destruct q; discriminate]; injection hq as <-;
    cbn in hd; inversion hd; subst; discriminate.
Qed.

Lemma rose_shape {cf : checker_flags} :
  GMB.nested_shape (g:=rose_g) r_univs Retroknowledge.empty rose_kn rose_mdecl
    [(list_kn, InductiveDecl list_mdecl)].
Proof.
  split; [apply rel_blockb_spec; vm_compute; reflexivity|].
  split; [constructor; exact rose_hmono|].
  split; [|split; [exact rose_kfree|exact rose_recarg]].
  constructor. intros u v j idecl args hu _ hj _ _.
  destruct u as [|? ?]; [|discriminate]. one_body hj.
  exact (nested_lfp_small rose_g0 rose_kn rose_mdecl rose_cs (list_ind, []) rose_nc rose_cis rose_hfs
           rose_hbodies rose_hg0 rose_hnc (fun _ => eq_refl) eq_refl eq_refl v 0 args).
Qed.

Theorem rose_block_ok_generic {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} :
  wf rose_Σr ->
  on_inductive (lift_typing typing) (rose_Σr, Monomorphic_ctx) rose_kn rose_mdecl ->
  GM.block_ok rose_Σr rose_g rose_kn rose_mdecl.
Proof.
  intros wfr hoi.
  refine (GMB.block_ok_of (g:=rose_g) (fun _ _ _ => True) (fun _ _ _ _ => I) (fun _ _ _ _ _ _ x => x)
            (fun _ => shape_guard_sound) r_univs Retroknowledge.empty rose_kn rose_mdecl _ wfr _
            (env_gm _ list_env_model) r_udecl_mono hoi rose_supported (conj (or_intror rose_shape) _)).
  - constructor; [|constructor]. cbn. discriminate.
  - apply sprop_elim_proofsb_spec. vm_compute. reflexivity.
Qed.

(** * Run 252, A3: [rose; list] through the env-level theorem

    The semantic half of [env_model_wf_pos] is discharged: [shape_env] holds
    for [rose; list] (the nested shape of [rose], the plain shape of
    [list]).  What is left are the premises [positivity_sound] and
    [on_global_decls (lift_typing typing)] at one criterion; under a
    [PositivityShape] criterion (where [positivity_sound] is proved) the
    second fails for [rose], whose constructor is not
    [comparison_positive_constructor] (no nesting case).  The hand proof
    [list_rose_env_model] stays. *)
Lemma rose_list_shape_env {cf : checker_flags} :
  shape_env r_univs Retroknowledge.empty
    [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)].
Proof.
  split; [split; [exact rose_supported|split; [right; exact rose_shape|]]|].
  - apply sprop_elim_proofsb_spec. vm_compute. reflexivity.
  - split; [|exact I]. split; [exact list_supported|].
    apply GMB.shape_of_plain. apply plain_declb_spec. vm_compute. reflexivity.
Qed.

Theorem list_rose_env_model_wf {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  positivity_sound ->
  on_global_decls (lift_typing typing) r_univs Retroknowledge.empty
    [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)] ->
  env_model (mk_global_env r_univs [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)]
               Retroknowledge.empty).
Proof.
  intros hpos hdecls. destruct (fst r_Σ0_wf) as [hu].
  exact (env_model_wf_pos (fun _ _ => False) r_univs Retroknowledge.empty _ hpos eq_refl
           (fun _ _ _ _ _ _ hf _ => match hf with end) hu hdecls rose_list_shape_env I).
Qed.

(** * A block nested through two containers, one with two parameters
    (run 248, T4)

    The container [alist A B := anil | acons : A -> B -> alist A B -> alist A B]
    has two parameters; its container invariant in the recursive parameter
    [A] is the generic [container_inv_gen] (the field [b : B] is free and
    reads the second parameter).  The block
    [pt := pnode : list pt -> alist pt Type₀ -> pt] is nested through [list]
    and [alist]; its [ctor_mono], least-tuple smallness and [bo_small] field
    are the generic [nested_ctor_mono], [nested_lfp_small] and
    [nested_bo_small]. *)

(** ** The two-parameter container [alist] *)

Definition al_kn : kername := (MPfile ["SetModelR248"], "alist").
Definition al_ind : inductive := mkInd al_kn 0.
Definition al_tA : term := tSort Sort.type1.
Definition al_s : sort := Sort.super Sort.type1.
Definition al_nil : constructor_body :=
  {| cstr_name := "anil"; cstr_args := []; cstr_indices := []; cstr_type := al_tA; cstr_arity := 0 |}.
Definition al_cons : constructor_body :=
  {| cstr_name := "acons";
     cstr_args := [vass (bn "r") Sort.type1 (tInd al_ind [] [tRel 3; tRel 2]);
                   vass (bn "b") Sort.type1 (tRel 1); vass (bn "a") Sort.type1 (tRel 1)];
     cstr_indices := []; cstr_type := al_tA; cstr_arity := 3 |}.
Definition al_body : one_inductive_body :=
  {| ind_name := "alist"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd (bn "A") al_s al_s al_tA (tProd (bn "B") al_s al_s al_tA al_tA);
     ind_type_sort := Sort.super al_s; ind_kelim := Some IntoAny;
     ind_ctors := [al_nil; al_cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition al_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass (bn "B") al_s al_tA; vass (bn "A") al_s al_tA];
     ind_bodies := [al_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition al_dP : context_decl := vass (bn "A") al_s al_tA.
Definition al_ptQ : list context_decl := [vass (bn "B") al_s al_tA].

Lemma al_hbodies j idecl : nth_error al_mdecl.(ind_bodies) j = Some idecl ->
  body_ok al_kn al_mdecl 1 idecl.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. vm_compute. reflexivity. Qed.

Lemma al_hlvl w j idecl : nth_error al_mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = 1.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. reflexivity. Qed.

Section AlBlock.
Context (gb : genv).

Lemma al_hnpars : al_mdecl.(ind_npars) = context_assumptions al_mdecl.(ind_params).
Proof. reflexivity. Qed.

Lemma al_hpar R R' w : tagree (gV gb al_kn al_mdecl R) w (gV gb al_kn al_mdecl R') w (ptel al_mdecl).
Proof. cbn. split; [intros γ; reflexivity|split; [intros γ; reflexivity|exact ttS]]. Qed.

Lemma al_hpos j idecl k cdecl : nth_error al_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel al_kn al_mdecl j (ptel al_mdecl ++ ctel cdecl) (cstr_concl al_kn al_mdecl j cdecl).
Proof.
  intros hj hk. destruct j as [|j]; [|cbn in hj; destruct j; discriminate].
  cbn in hj. injection hj as <-. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate];
    injection hk as <-.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 al_tA) 2)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|refine (mpos_concl al_kn al_mdecl _ [tRel 3; tRel 2] al_ind al_body eq_refl _ _); [repeat constructor|split; reflexivity]|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 al_tA) 5)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
Qed.

Lemma al_hmono : ctor_mono gb al_kn al_mdecl.
Proof. exact (ctor_mono_of_postel gb al_kn al_mdecl al_hnpars al_hpos). Qed.

Lemma al_hΨ R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ gb al_kn al_mdecl R) (blockΨ gb al_kn al_mdecl S).
Proof.
  intros _ _ below. exact (blockΨ_mono_all gb al_kn al_mdecl al_hnpars al_hpar R S
    (ctor_fits_vmono gb al_kn al_mdecl al_hnpars al_hpos) below).
Qed.

Context (hgb : genv_ok gb).

Lemma al_hPin w P : P ∈ 𝕍 1 -> P ∈ interp gb w junk al_dP.(decl_type).
Proof. intros h. exact h. Qed.

Lemma al_hPout w P : P ∈ interp gb w junk al_dP.(decl_type) -> P ∈ 𝕍 1.
Proof. intros h. exact h. Qed.

(** The free field [b : B] reads the second parameter. *)
Lemma al_hfs w j idecl k cdecl i d γ : nth_error al_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  is_par (1 + i) d.(decl_type) = false -> rview al_kn al_mdecl (1 + i) d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 1) -> interp gb w γ d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi hp hr hγ.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|[|k]]; [| |destruct k; discriminate]; injection hk as <-;
    destruct i as [|[|[|i]]]; cbn in hi; try discriminate; try (destruct i; discriminate);
    injection hi as <-; vm_compute in hp, hr; try discriminate.
  exact (hγ 1).
Qed.

Lemma al_hqs w qs : #|qs| = 1 -> Gq gb al_ptQ w qs -> forall m, γq qs m ∈ 𝕍 1.
Proof.
  destruct qs as [|B [|? ?]]; cbn; try discriminate. intros _ [hB _].
  intros [|[|m]]; [exact hB|apply empty_in_univ|apply empty_in_univ].
Qed.

(** The container invariant of [alist], by the generic theorem. *)
Theorem al_container_inv_gen (g : genv) u v
  (heq : forall args, g.(g_ind) al_ind u v args ≡
     fib (bbnd al_mdecl (subst_instance_valuation u v))
         (block_lfp gb al_kn al_mdecl (subst_instance_valuation u v)) 0 args) :
  container_inv 1 g al_ind u v.
Proof.
  exact (container_inv_gen gb al_kn al_mdecl 1 al_ptQ hgb (fun _ => 1) al_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl al_hbodies al_hPin al_hPout al_hlvl al_hfs al_hqs al_hnpars al_hpar
    al_hmono al_hΨ (fun _ _ _ => eq_refl) (fun _ => eq_refl) g al_ind 0 u v heq).
Qed.
End AlBlock.

(** ** The block [pt], nested through [list] and [alist] *)

Definition pt_kn : kername := (MPfile ["SetModelR248"], "pt").
Definition pt_ind : inductive := mkInd pt_kn 0.
Definition pt_node : constructor_body :=
  {| cstr_name := "pnode";
     cstr_args := [vass (bn "p") Sort.type1 (tInd al_ind [] [tInd pt_ind [] []; tSort Sort.type0]);
                   vass (bn "l") Sort.type1 (tInd list_ind [] [tInd pt_ind [] []])];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 2 |}.
Definition pt_body : one_inductive_body :=
  {| ind_name := "pt"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [pt_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition pt_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [pt_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition pt_g : genv := genv_of [(al_kn, InductiveDecl al_mdecl); (list_kn, InductiveDecl list_mdecl)].
Definition pt_g0 : genv := block_base pt_g pt_kn pt_mdecl.
Definition pt_nc : valuation -> nat := fun _ => 1.
Definition pt_cs : list (inductive × Instance.t) := [(list_ind, []); (al_ind, [])].

Definition pt_list_ci v : container_inv (pt_nc v) pt_g0 list_ind [] v :=
  list_container_inv_gen (block_base list_g list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok []))
    pt_g0 [] v (fun args => eqS_refl _).

Definition pt_al_ci v : container_inv (pt_nc v) pt_g0 al_ind [] v :=
  al_container_inv_gen (block_base (genv_of [(list_kn, InductiveDecl list_mdecl)]) al_kn al_mdecl)
    (block_base_ok _ _ _ (genv_of_ok _)) pt_g0 [] v (fun args => eqS_refl _).

Definition pt_cis w k :
  container_inv (pt_nc w) pt_g0 (fst (nth k pt_cs (list_ind, []))) (snd (nth k pt_cs (list_ind, []))) w.
Proof. destruct k as [|[|k]]; [exact (pt_list_ci w)|exact (pt_al_ci w)|destruct k; exact (pt_list_ci w)]. Defined.

Lemma pt_hfs w j idecl k cdecl i d γ :
  nth_error pt_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  self_view pt_kn pt_mdecl d.(decl_type) = None -> nest_view pt_kn pt_mdecl pt_cs d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 (pt_nc w)) -> interp pt_g0 w γ d.(decl_type) ∈ 𝕍 (pt_nc w).
Proof.
  intros hj hk hi hs hn hγ.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|[|i]]]; vm_compute in hi; try discriminate; injection hi as <-;
    vm_compute in hn; discriminate.
Qed.

Lemma pt_hbodies j idecl : nth_error pt_mdecl.(ind_bodies) j = Some idecl ->
  nbody_ok pt_kn pt_mdecl pt_cs idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

Lemma pt_hg0 : genv_ok pt_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.

Lemma pt_hmono : ctor_mono pt_g0 pt_kn pt_mdecl.
Proof.
  exact (nested_ctor_mono pt_g0 pt_kn pt_mdecl pt_cs (list_ind, []) pt_nc pt_cis pt_hfs
           pt_hbodies pt_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) eq_refl eq_refl).
Qed.

Lemma pt_lfp_small v :
  fib (bbnd pt_mdecl (subst_instance_valuation [] v)) (block_lfp pt_g0 pt_kn pt_mdecl (subst_instance_valuation [] v)) 0 [] ∈ 𝕍 1.
Proof.
  exact (nested_lfp_small pt_g0 pt_kn pt_mdecl pt_cs (list_ind, []) pt_nc pt_cis pt_hfs
           pt_hbodies pt_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) eq_refl eq_refl v 0 []).
Qed.

Lemma pt_bo_small i idecl k cdecl v pv : nth_error pt_mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    Box (tsmall (block_step pt_g pt_kn pt_mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step pt_g pt_kn pt_mdecl) v pt_mdecl pv)).
Proof.
  intros hi hk.
  refine (nested_bo_small pt_g0 pt_kn pt_mdecl pt_cs (list_ind, []) pt_nc pt_cis pt_hfs
           pt_hbodies pt_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) eq_refl eq_refl pt_g eq_refl
           eq_refl _ i idecl k cdecl v pv hi hk).
  intros w j jd hj. destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-. reflexivity.
Qed.

(** ** An indexed container
    [ix (A : Type₁) : Type₁ -> Type₁ := ixc : A -> ix A Type₀ | ixs : ix A Type₀ -> ix A Type₀]
    (one parameter, one index); its container invariant is the generic
    [container_inv_gen], and the block [it := inode : ix it Type₀ -> it] is
    nested through it. *)

Definition ix_kn : kername := (MPfile ["SetModelR248"], "ix").
Definition ix_ind : inductive := mkInd ix_kn 0.
Definition ix_c : constructor_body :=
  {| cstr_name := "ixc"; cstr_args := [vass (bn "a") Sort.type1 (tRel 0)];
     cstr_indices := [tSort Sort.type0]; cstr_type := al_tA; cstr_arity := 1 |}.
Definition ix_s : constructor_body :=
  {| cstr_name := "ixs";
     cstr_args := [vass (bn "r") Sort.type1 (tInd ix_ind [] [tRel 0; tSort Sort.type0])];
     cstr_indices := [tSort Sort.type0]; cstr_type := al_tA; cstr_arity := 1 |}.
Definition ix_body : one_inductive_body :=
  {| ind_name := "ix"; ind_indices := [vass (bn "X") al_s al_tA]; ind_sort := Sort.type1;
     ind_type := tProd (bn "A") al_s al_s al_tA (tProd (bn "X") al_s al_s al_tA al_tA);
     ind_type_sort := Sort.super al_s; ind_kelim := Some IntoAny;
     ind_ctors := [ix_c; ix_s]; ind_projs := []; ind_relevance := Relevant |}.
Definition ix_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass (bn "A") al_s al_tA];
     ind_bodies := [ix_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition ix_dP : context_decl := vass (bn "A") al_s al_tA.

Lemma ix_hbodies j idecl : nth_error ix_mdecl.(ind_bodies) j = Some idecl ->
  body_ok ix_kn ix_mdecl 0 idecl.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. vm_compute. reflexivity. Qed.

Lemma ix_hlvl w j idecl : nth_error ix_mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = 1.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. reflexivity. Qed.

Section IxBlock.
Context (gb : genv).

Lemma ix_hnpars : ix_mdecl.(ind_npars) = context_assumptions ix_mdecl.(ind_params).
Proof. reflexivity. Qed.

Lemma ix_hpar R R' w : tagree (gV gb ix_kn ix_mdecl R) w (gV gb ix_kn ix_mdecl R') w (ptel ix_mdecl).
Proof. cbn. split; [intros γ; reflexivity|exact ttS]. Qed.

Lemma ix_hpos j idecl k cdecl : nth_error ix_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel ix_kn ix_mdecl j (ptel ix_mdecl ++ ctel cdecl) (cstr_concl ix_kn ix_mdecl j cdecl).
Proof.
  intros hj hk. destruct j as [|j]; [|cbn in hj; destruct j; discriminate].
  cbn in hj. injection hj as <-. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate];
    injection hk as <-.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 al_tA) 2)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|refine (mpos_concl ix_kn ix_mdecl _ [tRel 0; tSort Sort.type0] ix_ind ix_body eq_refl _ _); [repeat constructor|split; reflexivity]|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 al_tA) 2)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
Qed.

Lemma ix_hmono : ctor_mono gb ix_kn ix_mdecl.
Proof. exact (ctor_mono_of_postel gb ix_kn ix_mdecl ix_hnpars ix_hpos). Qed.

Lemma ix_hΨ R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ gb ix_kn ix_mdecl R) (blockΨ gb ix_kn ix_mdecl S).
Proof.
  intros _ _ below. exact (blockΨ_mono_all gb ix_kn ix_mdecl ix_hnpars ix_hpar R S
    (ctor_fits_vmono gb ix_kn ix_mdecl ix_hnpars ix_hpos) below).
Qed.

Context (hgb : genv_ok gb).

Lemma ix_hPin w P : P ∈ 𝕍 1 -> P ∈ interp gb w junk ix_dP.(decl_type).
Proof. intros h. exact h. Qed.

Lemma ix_hPout w P : P ∈ interp gb w junk ix_dP.(decl_type) -> P ∈ 𝕍 1.
Proof. intros h. exact h. Qed.

(** No free field. *)
Lemma ix_hfs w j idecl k cdecl i d γ : nth_error ix_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  is_par (0 + i) d.(decl_type) = false -> rview ix_kn ix_mdecl (0 + i) d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 1) -> interp gb w γ d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi hp hr _.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|[|k]]; [| |destruct k; discriminate]; injection hk as <-;
    destruct i as [|i]; cbn in hi; try discriminate; try (destruct i; discriminate);
    injection hi as <-; vm_compute in hp, hr; discriminate.
Qed.

Lemma ix_hqs w qs : #|qs| = 0 -> Gq gb [] w qs -> forall m, γq qs m ∈ 𝕍 1.
Proof. destruct qs; [|discriminate]. intros _ _ [|m]; apply empty_in_univ. Qed.

(** The container invariant of the indexed [ix], by the generic theorem. *)
Theorem ix_container_inv_gen (g : genv) u v
  (heq : forall args, g.(g_ind) ix_ind u v args ≡
     fib (bbnd ix_mdecl (subst_instance_valuation u v))
         (block_lfp gb ix_kn ix_mdecl (subst_instance_valuation u v)) 0 args) :
  container_inv 1 g ix_ind u v.
Proof.
  exact (container_inv_gen gb ix_kn ix_mdecl 0 [] hgb (fun _ => 1) ix_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl ix_hbodies ix_hPin ix_hPout ix_hlvl ix_hfs ix_hqs ix_hnpars ix_hpar
    ix_hmono ix_hΨ (fun _ _ _ => eq_refl) (fun _ => eq_refl) g ix_ind 0 u v heq).
Qed.

End IxBlock.

Theorem ix_container_inv u v :
  container_inv 1 (genv_of [(ix_kn, InductiveDecl ix_mdecl)]) ix_ind u v.
Proof.
  apply (ix_container_inv_gen (block_base (genv_of []) ix_kn ix_mdecl) (block_base_ok _ _ _ (genv_of_ok []))).
  intros args. reflexivity.
Qed.

(** The block [it := inode : ix it Type₀ -> it], nested through the indexed container. *)
Definition it_kn : kername := (MPfile ["SetModelR248"], "it").
Definition it_ind : inductive := mkInd it_kn 0.
Definition it_node : constructor_body :=
  {| cstr_name := "inode";
     cstr_args := [vass (bn "x") Sort.type1 (tInd ix_ind [] [tInd it_ind [] []; tSort Sort.type0])];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 1 |}.
Definition it_body : one_inductive_body :=
  {| ind_name := "it"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [it_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition it_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [it_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition it_g : genv := genv_of [(ix_kn, InductiveDecl ix_mdecl)].
Definition it_g0 : genv := block_base it_g it_kn it_mdecl.
Definition it_nc : valuation -> nat := fun _ => 1.
Definition it_cs : list (inductive × Instance.t) := [(ix_ind, [])].

Definition it_ci v : container_inv (it_nc v) it_g0 ix_ind [] v :=
  ix_container_inv_gen (block_base (genv_of []) ix_kn ix_mdecl) (block_base_ok _ _ _ (genv_of_ok []))
    it_g0 [] v (fun args => eqS_refl _).

Definition it_cis w k :
  container_inv (it_nc w) it_g0 (fst (nth k it_cs (ix_ind, []))) (snd (nth k it_cs (ix_ind, []))) w.
Proof. destruct k as [|k]; [exact (it_ci w)|destruct k; exact (it_ci w)]. Defined.

Lemma it_hfs w j idecl k cdecl i d γ :
  nth_error it_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  self_view it_kn it_mdecl d.(decl_type) = None -> nest_view it_kn it_mdecl it_cs d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 (it_nc w)) -> interp it_g0 w γ d.(decl_type) ∈ 𝕍 (it_nc w).
Proof.
  intros hj hk hi hs hn hγ.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|i]]; vm_compute in hi; try discriminate; injection hi as <-;
    vm_compute in hn; discriminate.
Qed.

Lemma it_hbodies j idecl : nth_error it_mdecl.(ind_bodies) j = Some idecl ->
  nbody_ok it_kn it_mdecl it_cs idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

Lemma it_hg0 : genv_ok it_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.

Lemma it_hmono : ctor_mono it_g0 it_kn it_mdecl.
Proof.
  exact (nested_ctor_mono it_g0 it_kn it_mdecl it_cs (ix_ind, []) it_nc it_cis it_hfs
           it_hbodies it_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) eq_refl eq_refl).
Qed.

Lemma it_bo_small i idecl k cdecl v pv : nth_error it_mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    Box (tsmall (block_step it_g it_kn it_mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step it_g it_kn it_mdecl) v it_mdecl pv)).
Proof.
  intros hi hk.
  refine (nested_bo_small it_g0 it_kn it_mdecl it_cs (ix_ind, []) it_nc it_cis it_hfs
           it_hbodies it_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) eq_refl eq_refl it_g eq_refl
           eq_refl _ i idecl k cdecl v pv hi hk).
  intros w j jd hj. destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-. reflexivity.
Qed.

End ModelBlockNTests.
