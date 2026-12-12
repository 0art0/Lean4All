(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelBlockLfp.

(** * A rose-tree block, nested through a container, in the parallel records
    (run 242, T4; opt-in, [_RocqTests.in])

    The constructor [node : A -> list (rose A) -> rose A] of a block [rose],
    nested through a container [ind_list] of another kernel name, is
    positive in the nested sense ([postel_n]) without the nested-to-mutual
    encoding: its last field is accessible ([acc_nested1]) from the
    container's least-tuple invariant ([container_inv]) and the block's own
    structural occurrence ([acc_of_mpos]). *)
Module ModelBlockNTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlockLfp.ModelBlockLfp Z C.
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

(** The container is monotone on small parameters (from its accessibility). *)
Lemma container_mono v P P' : P ∈ 𝕍 (nc v) -> P' ∈ 𝕍 (nc v) -> P ⊂ P' ->
  g0.(g_ind) ind_list ul v [P] ⊂ g0.(g_ind) ind_list ul v [P'].
Proof.
  intros hP hP' hs z hz. set (c := ci v).
  have e := ci_eq _ _ _ _ _ c P [] hP. have e' := ci_eq _ _ _ _ _ c P' [] hP'.
  have hm := AC.AccC_mono _ _ _ _ _ (AC.lfpP_acc _ _ _ _ (ci_hAX _ _ _ _ _ c) (ci_hAY _ _ _ _ _ c)
               _ _ _ _ (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)).
  refine (transpS (fun X => z ∈ X) (sym e') _).
  refine (hm (fun _ => P) (fun _ => P') (fun _ => hP) (fun _ => hP') (fun _ => hs) _ z _).
  exact (transpS (fun X => z ∈ X) e hz).
Qed.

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
  exact (container_mono w _ _ h h' (fib_mono _ _ _ _ _ (hR (wa w)))).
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

(** Run 246 (T2): the same-level case.  When the container ([list]) lives
    at the rose's own level, the full family is not small
    ([rose_full_not_small]); the small closed invariant bound is the
    accessible least tuple [rs_T] of the rose's tuple operator [rs_Φ],
    built from the container's accessibility ([container_inv]) with
    [AC.lfpP_acc]/[AC.acc_comp], small by [AC.mu_small_C].  Remaining
    premises: [ci] (the container's interpretation is an accessible nested
    least tuple), [hU] (the field sort is below the container's level), the
    valuation conditions [hnc]/[hwa_*] and [hg0]. *)
Section RoseSL.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (idecl : one_inductive_body).
Context (ind_list : inductive) (hl : inductive_mind ind_list <> kn) (ul : Instance.t).
Context (nc : valuation -> nat) (ci : forall v, container_inv (nc v) g0 ind_list ul v).
Context (s : sort).

Let wa (w : valuation) := subst_instance_valuation (abstract_ind_instance mdecl) w.

Definition rs_c0 : ZFSet := AC.fcode 0 [].
Definition rs_P (w : valuation) (X : ZFSet -> ZFSet) : ZFSet := fib (bbnd mdecl (wa w)) (AC.famT X) 0 [].
Definition rs_L (w : valuation) (X : ZFSet -> ZFSet) : ZFSet := g0.(g_ind) ind_list ul w [rs_P w X].
Definition rs_node (A x ts : ZFSet) : ZFSet := ctor_val idecl 0 [A; x; ts].
Definition rs_Φ (w : valuation) (X : ZFSet -> ZFSet) (_ : ZFSet) : ZFSet :=
  repl (AC.dpairs (interp_sort w s) (fun A => A ⨯ rs_L w X))
    (fun p => rs_node (pfst p) (pfst (psnd p)) (psnd (psnd p))).
Definition rs_T (w : valuation) : ZFSet -> ZFSet := AC.mu (nc w) (rs_Φ w).
Definition rs_B : vfam := fun w _ _ x => x ∈ rs_T w rs_c0.

Lemma rs_P_small n w X : AC.TSp n X -> rs_P w X ∈ 𝕍 n.
Proof.
  intros hX. refine (sub_in_univ n _ (X rs_c0) _ (hX rs_c0)).
  intros z hz. apply ZFincomp in hz. exact (sndS hz).
Qed.

Lemma rs_L_eq w X : AC.TSp (nc w) X ->
  rs_L w X ≡ AC.Nest (nc w) (ci_Θ _ _ _ _ _ (ci w)) (fun _ => rs_P w X) (ci_code _ _ _ _ _ (ci w) []).
Proof. intros hX. exact (ci_eq _ _ _ _ _ (ci w) (rs_P w X) [] (rs_P_small _ w X hX)). Qed.

Lemma rs_L_small w X : AC.TSp (nc w) X -> rs_L w X ∈ 𝕍 (nc w).
Proof.
  intros hX. set (c := ci w).
  refine (transpS (fun Z => Z ∈ 𝕍 (nc w)) (sym (rs_L_eq w X hX)) _).
  exact (AC.Nest_maps _ _ _ _ (ci_hAY _ _ _ _ _ c) _ _ _ _ (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)
           (fun _ => rs_P w X) (fun _ => rs_P_small _ w X hX) _).
Qed.

Context (hsortp : Sort.is_propositional idecl.(ind_sort) = false).
Context (hU : forall w, interp_sort w s ∈ 𝕍 (nc w)).

Lemma rs_node_eq A x ts : rs_node A x ts ≡ ⟨ tag 0 ; enc [A; x; ts] ⟩.
Proof. unfold rs_node, ctor_val. rw hsortp. reflexivity. Qed.

Lemma rs_in_Φ w X i y : y ∈ rs_Φ w X i ↔
  (∃ A ∈ interp_sort w s, ∃ x ∈ A, ∃ t ∈ rs_L w X, y ≡ rs_node A x t).
Proof.
  unfold rs_Φ. split.
  - intros h. apply in_repl in h. destruct h as [p [hp e]].
    apply AC.in_dpairs in hp. destruct hp as [A [hA [q [hq e1]]]].
    apply AC.in_prod in hq. destruct hq as [x [hx [t [ht e2]]]].
    exists A. split; [exact hA|]. exists x. split; [exact hx|]. exists t. split; [exact ht|].
    refine (trans e _).
    refine (transpS (fun r => rs_node (pfst r) (pfst (psnd r)) (psnd (psnd r)) ≡ rs_node A x t) (sym e1) _).
    refine (transpS (fun r => rs_node r (pfst (psnd ⟨A; q⟩)) (psnd (psnd ⟨A; q⟩)) ≡ rs_node A x t) (sym (pfst_pair A q)) _).
    refine (transpS (fun r => rs_node A (pfst r) (psnd r) ≡ rs_node A x t) (sym (psnd_pair A q)) _).
    refine (transpS (fun r => rs_node A (pfst r) (psnd r) ≡ rs_node A x t) (sym e2) _).
    refine (transpS (fun r => rs_node A r (psnd ⟨x; t⟩) ≡ rs_node A x t) (sym (pfst_pair x t)) _).
    refine (transpS (fun r => rs_node A x r ≡ rs_node A x t) (sym (psnd_pair x t)) _).
    reflexivity.
  - intros [A [hA [x [hx [t [ht e]]]]]]. apply in_repl. exists ⟨A; ⟨x; t⟩⟩. split.
    + apply AC.dpairs_intro; [exact hA|]. apply AC.in_prod. exists x. split; [exact hx|]. exists t. split; [exact ht|reflexivity].
    + refine (trans e _).
      refine (transpS (fun r => rs_node A x t ≡ rs_node r (pfst (psnd ⟨A; ⟨x; t⟩⟩)) (psnd (psnd ⟨A; ⟨x; t⟩⟩))) (sym (pfst_pair _ _)) _).
      refine (transpS (fun r => rs_node A x t ≡ rs_node A (pfst r) (psnd r)) (sym (psnd_pair _ _)) _).
      refine (transpS (fun r => rs_node A x t ≡ rs_node A r (psnd ⟨x; t⟩)) (sym (pfst_pair _ _)) _).
      refine (transpS (fun r => rs_node A x t ≡ rs_node A x r) (sym (psnd_pair _ _)) _).
      reflexivity.
Qed.

Lemma rs_maps w : AC.Maps (nc w) (rs_Φ w).
Proof.
  intros X hX i. unfold rs_Φ. apply repl_in_univ.
  - refine (sub_in_univ _ _ ((interp_sort w s) ⨯ ((⋃ (interp_sort w s)) ⨯ rs_L w X)) _ _).
    + apply AC.dpairs_sub. intros A hA p hp. apply AC.in_prod in hp.
      destruct hp as [x [hx [t [ht e]]]]. refine (transpS (fun q => q ∈ _) (sym e) _).
      apply setMkPair_typing; [|exact ht]. apply ZFinunion. exists A. split; [exact hA|exact hx].
    + apply setProd_typing; [exact (hU w)|apply setProd_typing; [|exact (rs_L_small w X hX)]].
      apply union_in_univ; [exact (hU w)|]. intros a ha. exact (ZFuniv_trans _ _ _ ha (hU w)).
  - intros p hp. assert (hy : rs_node (pfst p) (pfst (psnd p)) (psnd (psnd p)) ∈ rs_Φ w X i).
    { apply in_repl. exists p. split; [exact hp|reflexivity]. }
    apply rs_in_Φ in hy. destruct hy as [A [hA [x [hx [t [ht e]]]]]].
    refine (transpS (fun r => r ∈ 𝕍 (nc w)) (sym e) _).
    have hA' := ZFuniv_trans _ _ _ hA (hU w).
    refine (transpS (fun r => r ∈ 𝕍 (nc w)) (sym (rs_node_eq _ _ _)) _).
    apply setMkPair_sorting; [apply tag_in_univ|apply enc_in_univ].
    split; [exact hA'|split; [exact (ZFuniv_trans _ _ _ hx hA')|split; [|exact ttS]]].
    exact (ZFuniv_trans _ _ _ ht (rs_L_small w X hX)).
Qed.

Lemma rs_L_acc w : accd (nc w) (rs_L w).
Proof.
  set (c := ci w).
  pose (Ψ := fun X (_ : ZFSet) => rs_P w X).
  assert (hmaps : AC.Maps (nc w) Ψ) by (intros X hX i; exact (rs_P_small _ w X hX)).
  assert (hΨ : AC.AccC (nc w) Ψ oneS (fun _ x => oneS) (fun _ x _ => ⟨AC.fcode 0 []; x⟩)).
  { intros j. exact (acc_fib (nc w) (bbnd mdecl (wa w)) 0 []). }
  pose proof (AC.lfpP_acc (nc w) (ci_Θ _ _ _ _ _ c) (ci_AX _ _ _ _ _ c) (ci_AY _ _ _ _ _ c)
     (ci_hAX _ _ _ _ _ c) (ci_hAY _ _ _ _ _ c)
     (ci_BX _ _ _ _ _ c) (ci_BY _ _ _ _ _ c) (ci_gX _ _ _ _ _ c) (ci_gY _ _ _ _ _ c)
     (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)) as hC.
  refine (accd_ext_T _ _ _ _ (mk_accd _ _ _ _ _
            (AC.acc_comp (nc w) _ Ψ _ _ _ _ _ _ (ci_code _ _ _ _ _ c []) hC hmaps hΨ))).
  intros X hX. exact (sym (rs_L_eq w X hX)).
Defined.

Lemma rs_A_small w : ad_A _ _ (rs_L_acc w) ∈ 𝕍 (nc w).
Proof.
  cbn. apply setProd_typing; [|apply oneS_in_univ].
  apply AC.Paths_small; [exact (ci_hAX _ _ _ _ _ (ci w))|exact (ci_hAY _ _ _ _ _ (ci w))].
Qed.

Definition rs_t (y : ZFSet) : ZFSet := dnth 2 (psnd y).

Lemma rs_t_node A x t : rs_t (rs_node A x t) ≡ t.
Proof.
  unfold rs_t. refine (transpS (fun r => dnth 2 (psnd r) ≡ t) (sym (rs_node_eq A x t)) _).
  refine (transpS (fun r => dnth 2 r ≡ t) (sym (psnd_pair _ _)) _).
  exact (dnth_enc 2 [A; x; t] ltac:(cbn; lia)).
Qed.

Lemma rs_acc w : AC.AccC (nc w) (rs_Φ w) (ad_A _ _ (rs_L_acc w))
  (fun _ y => ad_B _ _ (rs_L_acc w) (rs_t y)) (fun _ y b => ad_g _ _ (rs_L_acc w) (rs_t y) b).
Proof.
  intros j X hX y hy. pose proof (rs_in_Φ w X j y) as hc. pose proof (fstS hc hy) as h.
  destruct h as [A [hA [x [hx [t [ht e]]]]]].
  assert (et : rs_t y ≡ t) by (refine (trans (fequal rs_t e) _); exact (rs_t_node A x t)).
  refine (transpS (fun r => ad_B _ _ (rs_L_acc w) r ⊂ _ ∧
     (forall b, b ∈ ad_B _ _ (rs_L_acc w) r -> AC.InT X (ad_g _ _ (rs_L_acc w) r b)) ∧
     (forall X', AC.TSp (nc w) X' -> (forall b, b ∈ ad_B _ _ (rs_L_acc w) r -> AC.InT X' (ad_g _ _ (rs_L_acc w) r b)) ->
        y ∈ rs_Φ w X' j)) (sym et) _).
  destruct (ad_acc _ _ (rs_L_acc w) X hX t ht) as [h1 [h2 h3]].
  split; [exact h1|split; [exact h2|]].
  intros X' hX' hb. apply rs_in_Φ. exists A. split; [exact hA|]. exists x. split; [exact hx|].
  exists t. split; [exact (h3 X' hX' hb)|exact e].
Qed.

Lemma rs_T_small w : AC.TSp (nc w) (rs_T w).
Proof. exact (AC.mu_small_C _ _ _ _ _ (rs_A_small w) (rs_maps w) (rs_acc w)). Qed.

Lemma rs_T_closed w : AC.tle (rs_Φ w (rs_T w)) (rs_T w).
Proof. exact (AC.mu_closed _ _ (rs_maps w) (rs_T_small w)). Qed.


Lemma rs_mu_ext n Φ Φ' : (forall X i, Φ X i ≡ Φ' X i) -> forall j, AC.mu n Φ j ≡ AC.mu n Φ' j.
Proof.
  intros e.
  assert (hlp : forall Φ1 Φ2, (forall X i, Φ1 X i ≡ Φ2 X i) -> forall j x, AC.Lp n Φ1 j x -> AC.Lp n Φ2 j x).
  { intros Φ1 Φ2 e12 j x hx P hP. apply hx. intros X hX hz j' y hy.
    apply (hP X hX hz j' y). exact (transpS (fun Z => y ∈ Z) (e12 X j') hy). }
  intros j. apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; split; try exact (fstS hx).
  - exact (hlp Φ Φ' e j x (sndS hx)).
  - exact (hlp Φ' Φ (fun X i => sym (e X i)) j x (sndS hx)).
Qed.

Lemma rs_T_eq w w' : nc w = nc w' -> interp_sort w s ≡ interp_sort w' s ->
  (forall P, g0.(g_ind) ind_list ul w [P] ≡ g0.(g_ind) ind_list ul w' [P]) ->
  (forall j, bbnd mdecl (wa w) j = bbnd mdecl (wa w') j) ->
  forall i, rs_T w i ≡ rs_T w' i.
Proof.
  intros en es eg eb i. unfold rs_T. rw -en. apply rs_mu_ext. intros X k.
  unfold rs_Φ, rs_L, rs_P.
  assert (ef : fib (bbnd mdecl (wa w)) (AC.famT X) 0 [] ≡ fib (bbnd mdecl (wa w')) (AC.famT X) 0 []).
  { unfold fib. rw (eb 0). reflexivity. }
  refine (transpS (fun Z => _ ≡ repl (AC.dpairs Z (fun A => A ⨯ g_ind g0 ind_list ul w' [fib (bbnd mdecl (wa w')) (AC.famT X) 0 []])) _) es _).
  refine (transpS (fun Z => _ ≡ repl (AC.dpairs _ (fun A => A ⨯ g_ind g0 ind_list ul w' [Z])) _) ef _).
  refine (transpS (fun Z => _ ≡ repl (AC.dpairs _ (fun A => A ⨯ Z)) _) (eg _) _).
  reflexivity.
Qed.

Context (hg0 : genv_ok g0) (hnc : forall w w', vagree w w' -> nc w = nc w').

Lemma rs_T_vagree w w' i : vagree w w' -> rs_T w i ≡ rs_T w' i.
Proof.
  intros h. apply rs_T_eq.
  - exact (hnc w w' h).
  - unfold interp_sort. rw (to_csort_agree w w' s h). reflexivity.
  - intros P. exact (fstS (sndS hg0) ind_list ul ul w w' [P] (inst_agree_vagree w w' ul h)).
  - intros j. apply bbnd_vagree. apply vagree_inst'. exact (inst_agree_vagree w w' _ h).
Qed.

Lemma rs_B_inv : vfam_inv rs_B.
Proof. intros w w' h j args x hx. exact (transpS (fun Z => x ∈ Z) (rs_T_vagree w w' rs_c0 h) hx). Qed.

Context (hwa_nc : forall w, nc (wa w) = nc w)
  (hwa_s : forall w, interp_sort (wa w) s = interp_sort w s)
  (hwa_ul : forall w, inst_agree ul ul (wa w) w)
  (hwa_wa : forall w, vagree (wa (wa w)) (wa w)).

Lemma rs_T_wa w i : rs_T (wa w) i ≡ rs_T w i.
Proof.
  apply rs_T_eq.
  - exact (hwa_nc w).
  - rw (hwa_s w). reflexivity.
  - intros P. exact (fstS (sndS hg0) ind_list ul ul (wa w) w [P] (hwa_ul w)).
  - intros j. apply bbnd_vagree. exact (hwa_wa w).
Qed.

Lemma rs_B_small : rose_small mdecl nc rs_B.
Proof.
  intros w. refine (sub_in_univ (nc w) _ (rs_T w rs_c0) _ (rs_T_small w rs_c0)).
  intros z hz. apply ZFincomp in hz.
  exact (transpS (fun Z => z ∈ Z) (rs_T_wa w rs_c0) (sndS hz)).
Qed.

Context (cdecl : constructor_body)
  (hbodies : mdecl.(ind_bodies) = [idecl]) (hctors : idecl.(ind_ctors) = [cdecl])
  (hparams : mdecl.(ind_params) = []) (hnpars : mdecl.(ind_npars) = 0)
  (htel : ctel cdecl = rose_ctor_tel kn mdecl ind_list ul s).

Lemma rs_B_closed : vfam_le (blockΨ g0 kn mdecl rs_B) rs_B.
Proof.
  intros w j args x h. unfold blockΨ in h. rw hbodies in h.
  destruct j as [|[|j]]; cbn [nth_error] in h; [|destruct h|destruct h].
  destruct h as [_ [_ [hx _]]]. apply in_ind_sem_v in hx.
  destruct hx as [k [bs [e hf]]].
  unfold ctor_fits in hf. rw hctors in hf.
  destruct k as [|[|k]]; cbn [nth_error] in hf; [|destruct hf|destruct hf].
  rw htel in hf. destruct hf as [hlen [ht _]].
  assert (ea : cstr_args cdecl = List.rev (rose_ctor_tel kn mdecl ind_list ul s)).
  { rw -htel. unfold ctel. now rw List.rev_involutive. }
  rw ea in hlen. cbn in hlen.
  destruct bs as [|a [|b [|c [|d bs]]]]; cbn in hlen; try (pose proof (eqS_nat _ _ hlen) as hl'; discriminate).
  unfold rose_ctor_tel in ht. cbn [tsat decl_body vass hd tl] in ht.
  destruct ht as [h1 [h2 [h3 _]]].
  cbn [decl_type vass] in h3. unfold rose_field, rose_self in h3. cbn [interp map gV g_ind inductive_mind inductive_ind] in h3.
  destruct (ind_list.(inductive_mind) == kn) eqn:el; [apply eqb_eq in el; now destruct (hl el)|].
  try rw eqb_refl in h3. try fold (wa w) in h3.
  unfold rs_B. apply (rs_T_closed w rs_c0). apply rs_in_Φ.
  exists a. split; [exact h1|]. exists b. split; [exact h2|]. exists c. split; [|exact e].
  unfold rs_L, rs_P, fib, AC.famT.
  refine (transpS (fun Z => c ∈ g_ind g0 ind_list ul w [{ y ϵ bbnd mdecl (wa w) 0 ∣ y ∈ Z }]) (rs_T_wa w rs_c0) _).
  exact h3.
Qed.

(** The same-level case: the accessible least tuple is a small closed
    invariant bound, so the rose block gets [ctor_mono] even when [list]
    lives at the rose's own level (where the full family is not small). *)
Theorem rose_ctor_mono_same (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self kn mdecl) :
  ctor_mono g0 kn mdecl.
Proof.
  refine (rose_ctor_mono_bounded g0 kn mdecl idecl ind_list hl ul nc ci s cdecl hbodies hctors _ hconcl _
            rs_B rs_B_inv rs_B_closed rs_B_small).
  - unfold ptel. rw hparams. exact htel.
  - rw hnpars hparams. reflexivity.
Qed.
End RoseSL.

(** Side conditions of [rose_ctor_mono_same] that hold for a monomorphic
    block over a monomorphic container instance. *)
Lemma rs_wa_mono_ul w : inst_agree [] [] (subst_instance_valuation [] w) w.
Proof. split; [reflexivity|]. intros i. destruct i; reflexivity. Qed.

Lemma rs_wa_mono_wa w :
  vagree (subst_instance_valuation [] (subst_instance_valuation [] w)) (subst_instance_valuation [] w).
Proof. split; [reflexivity|]. intros i. destruct i; reflexivity. Qed.

End ModelBlockNTests.
