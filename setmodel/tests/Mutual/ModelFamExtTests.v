(* Distributed under the terms of the MIT license. *)
(** * Run 253: tests of [ModelFamExt]

    - A1: a container with two family arguments of different arities (the
      shape of [case_side_conditions wf_local_fun typing]: a 2-ary and a
      4-ary family), through [qacc_fam2N] with the codes [pk1 enc]/[pk2 enc];
    - A2: the [option_default] match of [lift_sorting] on a variable: a
      [None] branch without the block and a [Some] branch with it;
    - A3: a constant of a modelled environment ([genv_of]) whose body is a
      [tLambda], read by [g_const_genv_of_lam], and [qacc_delta] through it. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContainerFam ModelFamExt.

Module ModelFamExtTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelFamExt.ModelFamExt Z C.
Import L.
Set Default Goal Selector "!".

Section Tests.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation).

(** ** A1: two families, arities [m1] and [m2] *)
Section TwoFams.
Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 l3 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true)
  (hl2 : forallb (no_ind_occ kn) l2 = true) (hl3 : forallb (no_ind_occ kn) l3 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2 ++ l3).

Lemma qacc_two_fams m1 m2 (Ds1 Ds2 : list ZFSet -> list ZFSet) Es1 Es2 (hDs1 : Ds1 idx = Es1) (hDs2 : Ds2 idx = Es2)
    (hm1 : #|Es1| = m1) (hm2 : #|Es2| = m2)
    (cc : ccomp n (g0.(g_ind) ic uc w) (mkfam2 #|l1| (#|l1| + S #|l2|) Ds1 Ds2 (pk1 enc) (pk2 enc)))
    bs1 b1 bs2 b2 A2 B1 G1 B2 G2 :
  Forall (lbind_ok kn) bs1 -> doms_eq g0 w γ bs1 Es1 -> Forall (lbind_ok kn) bs2 -> doms_eq g0 w γ bs2 Es2 ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (dec m1 (psnd c)) γ) b1) A2 (B1 c) (G1 c)) ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (dec m2 (psnd c)) γ) b2) A2 (B2 c) (G2 c)) ->
  (forall c X, AC.TSp n X -> Qop g0 kn mdecl w X (pushs (dec m1 (psnd c)) γ) b1 ∈ 𝕍 n) ->
  (forall c X, AC.TSp n X -> Qop g0 kn mdecl w X (pushs (dec m2 (psnd c)) γ) b2 ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs1 b1 :: l2 ++ lams bs2 b2 :: l3)))
    (cc_A cc ⨯ A2)
    (cc_compB cc idx (fun c x => AC.pick (pfst c) (B1 c x) (B2 c x)) (fun c x b => AC.pick (pfst c) (G1 c x b) (G2 c x b)))
    (cc_compG cc idx (fun c x => AC.pick (pfst c) (B1 c x) (B2 c x)) (fun c x b => AC.pick (pfst c) (G1 c x b) (G2 c x b))).
Proof.
  intros hok1 eD1 hok2 eD2 ha1 ha2 hs1 hs2.
  refine (qacc_fam2N g0 kn mdecl n w ic uc hic l1 l2 l3 hl1 hl2 hl3 γ Ds1 Ds2 Es1 Es2 hDs1 hDs2
            (pk1 enc) (pk2 enc) pfst (fun c => dec m1 (psnd c)) (fun c => dec m2 (psnd c))
            (fun l => pfst_pair _ _) (fun l => pfst_pair _ _) _ _ cc bs1 b1 bs2 b2 A2 B1 G1 B2 G2
            hok1 eD1 hok2 eD2 ha1 ha2 hs1 hs2).
  - intros l hl. refine (trans (fequal (dec m1) (psnd_pair _ _)) _). rw -hm1 -hl. exact (dec_enc l).
  - intros l hl. refine (trans (fequal (dec m2) (psnd_pair _ _)) _). rw -hm2 -hl. exact (dec_enc l).
Qed.
End TwoFams.

(** ** A3: the real [wf_local] family shape [fun Γ => lift_typing0 (fun t T => block Σ Γ t T)]

    One outer binder, the constant, two inner binders; codes [enc]/[dec 3]. *)
Section WfLocalShape.
Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2).

Lemma qacc_wf_local_shape (Ds1 Ds2 : list ZFSet -> list ZFSet) E1 E2 E3 (hDs1 : Ds1 idx = [E1]) (hDs2 : Ds2 idx = [E2; E3])
    Dc Hc (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamC2 #|l1| Hc Ds1 Ds2 enc)) lt ult nat sAt sBt At Bt
    na1 sA1 sB1 D1 Bt1 na2 sA2 sB2 D2 Bt2 na3 sA3 sB3 D3 Bt3 b A2 B2 g2 :
  Sort.is_propositional sBt = false -> g0.(g_const) lt ult w ≡ lam Dc Hc ->
  Sort.is_propositional sB1 = false -> Sort.is_propositional sB2 = false -> Sort.is_propositional sB3 = false ->
  no_ind_occ kn D1 = true -> no_ind_occ kn D2 = true -> no_ind_occ kn D3 = true ->
  interp g0 w γ D1 ≡ E1 -> (forall a, interp g0 w (scons a γ) D2 ≡ E2) ->
  (forall a a', interp g0 w (scons a' (scons a γ)) D3 ≡ E3) ->
  (forall X, AC.TSp n X -> forall m1, #|m1| = 1 ->
     lamN [E2; E3] (fun m2 => Qop g0 kn mdecl w X (pushs (dec 3 (enc (m1 ++ m2))) γ) b) ∈ Dc) ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (dec 3 c) γ) b) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> Qop g0 kn mdecl w X (pushs (dec 3 c) γ) b ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ
      (tInd ic uc (l1 ++ tLambda na1 sA1 sB1 D1 Bt1 (tApp nat sAt sBt At Bt (tConst lt ult)
         (tLambda na2 sA2 sB2 D2 Bt2 (tLambda na3 sA3 sB3 D3 Bt3 b))) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hst eC hs1 hs2 hs3 hD1 hD2 hD3 e1 e2 e3 hDc ha hm.
  refine (qacc_famC2 g0 kn mdecl n w ic uc hic l1 l2 hl1 hl2 γ Ds1 Ds2 [E1] [E2; E3] hDs1 hDs2 enc (dec 3) _
            Dc Hc cc lt ult nat sAt sBt At Bt [(na1, sA1, sB1, D1, Bt1)]
            [(na2, sA2, sB2, D2, Bt2); (na3, sA3, sB3, D3, Bt3)] b A2 B2 g2 hst eC hDc _ _ _ _ ha hm).
  - intros l hl. cbn in hl. rw -hl. exact (dec_enc l).
  - repeat constructor; assumption.
  - exact (mkAndS e1 (fun _ => ttS)).
  - repeat constructor; assumption.
  - intros [|a [|]] hl; cbn in hl; try discriminate. cbn.
    exact (mkAndS (e2 a) (fun a' => mkAndS (e3 a a') (fun _ => ttS))).
Qed.
End WfLocalShape.

(** ** A2: [option_default (fun x => T x) o unit] on a variable [o]

    Branch 0 ([None]) is block-free, branch 1 ([Some x]) is an occurrence
    of the block. *)
Lemma qacc_option_default γ ci (p : predicate term) br0 br1 j args :
  Sort.is_propositional p.(psort) = false -> forallb (no_ind_occ kn) p.(pparams) = true ->
  no_ind_occ kn br0.(bbody) = true ->
  br1.(bbody) = tInd {| inductive_mind := kn; inductive_ind := j |} (abstract_ind_instance mdecl) args ->
  forallb (no_ind_occ kn) args = true ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tCase ci p (tRel 0) [br0; br1])) oneS
    (fun x => case_sel (γ 0) (mapi (fun k _ => match k with 0 => ∅ | _ => oneS end) [br0; br1]))
    (fun x b => case_sel (γ 0) (mapi (fun k _ => match k with 0 => ∅ | _ =>
        ⟨ AC.fcode j (map (interp g0 w (br_env g0 w γ ci p (tRel 0) 1 br1)) args) ; x ⟩ end) [br0; br1])).
Proof.
  intros hs hps h0 e1 hargs.
  refine (qacc_case_var g0 kn mdecl n w γ ci p (tRel 0) [br0; br1] oneS
            (fun k _ => match k with 0 => ∅ | _ => oneS end)
            (fun k x _ => match k with 0 => ∅ | _ =>
               ⟨ AC.fcode j (map (interp g0 w (br_env g0 w γ ci p (tRel 0) 1 br1)) args) ; x ⟩ end)
            hs eq_refl hps _).
  intros [|[|k]] br hbr _; cbn in hbr; [| |destruct k; discriminate].
  - injection hbr as <-. refine (acc_widen n _ ∅ oneS _ _ _ (qacc_free g0 kn mdecl n w _ _ h0)).
    intros z hz. destruct (ZFinempty z hz).
  - injection hbr as <-. rw e1. exact (qacc_self g0 kn mdecl n w _ j args hargs).
Qed.

(** ** A3: a constant in a modelled environment

    [idc := fun (x : D) => x], the last declaration of
    [genv_of [(c, ConstantDecl idc)]]: its value applied to [a] is [a], and
    [idc arg] is accessible as [arg] is. *)
Definition bn0 : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition idc_body (D : term) : constant_body :=
  {| cst_type := tProd bn0 Sort.type1 Sort.type1 D D;
     cst_body := Some (tLambda bn0 Sort.type1 Sort.type1 D D (tRel 0));
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant;
     cst_quot := None; cst_height := 0; cst_abbrev := false; cst_opaque := false |}.

Lemma idc_value c D u v a :
  a ∈ interp (genv_of []) (subst_instance_valuation u v) (fun _ => ∅) D ->
  app ((genv_of [(c, ConstantDecl (idc_body D))]).(g_const) c u v) a ≡ a.
Proof.
  intros ha. exact (g_const_genv_of_lam c (idc_body D) [] u v _ _ _ D D (tRel 0) a eq_refl eq_refl ha).
Qed.

Lemma qacc_idc γ c u na sA sB A B arg Dc A2 B2 g2 :
  Sort.is_propositional sB = false ->
  (forall a, a ∈ Dc -> app (g0.(g_const) c u w) a ≡ a) ->
  (forall X, AC.TSp n X -> Qop g0 kn mdecl w X γ arg ∈ Dc) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ arg) A2 B2 g2 ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tApp na sA sB A B (tConst c u) arg)) A2 B2 g2.
Proof.
  intros hs eC hD ha.
  refine (qacc_delta g0 kn mdecl n w γ c u na sA sB A B arg (tRel 0) Dc A2 B2 g2 hs eq_refl eC hD _).
  have e : (tRel 0) {0 := arg} = arg by (cbn; exact (lift0_p arg)).
  rw e. exact ha.
Qed.
End Tests.
End ModelFamExtTests.
