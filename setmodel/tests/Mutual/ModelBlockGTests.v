(** Run 249: tests of the generic nested interface [ModelNestedGen] (block with parameters and indices,
    non-recursive container [prod], family container [sigT], nesting under a product).
    Kept apart from [ModelBlockNTests] for size; it reuses that file's [list] fixtures. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedGen ModelBlockNTests.
Module ModelBlockGTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlockNTests.ModelBlockNTests Z C.
Import L.
Set Default Goal Selector "!".

(** ixr (A : Type0) : A -> Type1 := c (a : A) (ts : list (ixr A a)) : ixr A a *)
Definition ixr_kn : kername := (MPfile ["SetModelR249"], "ixr").
Definition ixr_ind : inductive := mkInd ixr_kn 0.
Definition ixr_c : constructor_body :=
  {| cstr_name := "c";
     cstr_args := [vass (bn "ts") Sort.type1 (tInd list_ind [] [tInd ixr_ind [] [tRel 1; tRel 0]]);
                   vass (bn "a") Sort.type0 (tRel 0)];
     cstr_indices := [tRel 1]; cstr_type := tSort Sort.type1; cstr_arity := 2 |}.
Definition ixr_body : one_inductive_body :=
  {| ind_name := "ixr"; ind_indices := [vass (bn "x") Sort.type0 (tRel 0)]; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [ixr_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition ixr_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass (bn "A") (Sort.super Sort.type0) (tSort Sort.type0)];
     ind_bodies := [ixr_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition ixr_g0 : genv := block_base (genv_of [(list_kn, InductiveDecl list_mdecl)]) ixr_kn ixr_mdecl.
Lemma ixr_hg0 : genv_ok ixr_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.

Definition ixr_cc w : ccomp 1 (ixr_g0.(g_ind) list_ind [] w) (mkpos 0) :=
  ccomp_of_inv 1 ixr_g0 list_ind [] w
    (list_container_inv_gen (block_base list_g list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok [])) ixr_g0 [] w
       (fun args => eqS_refl _)).

Definition ixr_Gp (w : valuation) (pv : list ZFSet) : SProp := #|pv| ≡ 1 ∧ (forall b, In b pv -> b ∈ 𝕍 1).
Definition ixr_Ab w : ZFSet := cc_A (ixr_cc w) ⨯ oneS.
Lemma ixr_hAb w : ixr_Ab w ∈ 𝕍 1.
Proof. exact (setProd_typing 1 (cc_hA (ixr_cc w)) (oneS_in_univ 1)). Qed.

(** Field [i] of [c] (telescope order: [a] then [ts]). *)
Definition ixr_B w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match i with
  | 0 => fun _ => ∅
  | _ => cc_compB (ixr_cc w) [] (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [γ 1; γ 0] ; x ⟩)
  end.
Definition ixr_G w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match i with
  | 0 => fun _ _ => ∅
  | _ => cc_compG (ixr_cc w) [] (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [γ 1; γ 0] ; x ⟩)
  end.

Ltac ixr_one hj hk :=
  destruct ?j as [|j]; [|destruct j; discriminate]; injection hj as <-;
  destruct ?k as [|k]; [|destruct k; discriminate]; injection hk as <-.

Lemma ixr_hacc w j idecl k cdecl i d γ :
  nth_error ixr_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  AC.AccR 1 (fun X => Qop ixr_g0 ixr_kn ixr_mdecl w X γ d.(decl_type)) (ixr_Ab w) (ixr_B w j k i γ) (ixr_G w j k i γ).
Proof.
  intros hj hk hi.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|i]]; cbn in hi; [| |destruct i; discriminate]; injection hi as <-.
  - refine (acc_widen 1 _ _ _ _ _ _ (qacc_free ixr_g0 ixr_kn ixr_mdecl 1 w γ (tRel 0) eq_refl)).
    exact (empty_subS _).
  - exact (qacc_cont ixr_g0 ixr_kn ixr_mdecl 1 w list_ind [] eq_refl [] [] eq_refl eq_refl γ (ixr_cc w)
             _ oneS _ _ (qacc_self ixr_g0 ixr_kn ixr_mdecl 1 w γ 0 [tRel 1; tRel 0] eq_refl)
             (fun X hX => qself_small ixr_g0 ixr_kn ixr_mdecl 1 w X γ 0 [tRel 1; tRel 0] hX eq_refl)).
Qed.

Lemma ixr_hfs w j idecl k cdecl i d X pv bs :
  nth_error ixr_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> ixr_Gp w pv -> #|bs| = i ->
  (forall b, In b bs -> b ∈ 𝕍 1) -> AC.TSp 1 X ->
  Qop ixr_g0 ixr_kn ixr_mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi [hl hp] hb _ hX.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct pv as [|A [|? ?]]; cbn in hl; [discriminate (nat_eqS_eq _ _ hl)| |discriminate (nat_eqS_eq _ _ hl)].
  destruct i as [|[|i]]; cbn in hi; [| |destruct i; discriminate]; injection hi as <-.
  - destruct bs; [|discriminate]. exact (hp A (or_introl eq_refl)).
  - exact (qcont_small ixr_g0 ixr_kn ixr_mdecl 1 w list_ind [] eq_refl [] [] eq_refl eq_refl _ (ixr_cc w) X _ hX
             (fun X' hX' => qself_small ixr_g0 ixr_kn ixr_mdecl 1 w X' _ 0 [tRel 1; tRel 0] hX' eq_refl)).
Qed.

Lemma ixr_hbodies j idecl : nth_error ixr_mdecl.(ind_bodies) j = Some idecl -> qbody_ok ixr_kn ixr_mdecl idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

Lemma ixr_hGp_in R w pv : #|pv| = ixr_mdecl.(ind_npars) -> tsat (gV ixr_g0 ixr_kn ixr_mdecl R) w (ptel ixr_mdecl) junk pv -> ixr_Gp w pv.
Proof.
  intros hl ht. destruct pv as [|A [|? ?]]; try discriminate. split; [reflexivity|].
  intros b [<-|[]]. destruct ht as [hA _]. exact (ZFuniv_trans _ _ _ hA (ZFuniv_hierarchy 0)).
Qed.

(** T2: a block with a parameter and an index, nested through [list]. *)
Theorem ixr_hmono : ctor_mono ixr_g0 ixr_kn ixr_mdecl.
Proof.
  exact (ctor_mono_of_on_true _ _ _ (qnested_ctor_mono ixr_g0 ixr_kn ixr_mdecl ixr_Gp (fun _ => True) gclosed_true (fun _ => 1)
           ixr_Ab (fun w _ => ixr_hAb w) ixr_B ixr_G (fun w j idecl k cdecl i d γ _ => ixr_hacc w j idecl k cdecl i d γ)
           (fun w j idecl k cdecl i d X pv bs _ => ixr_hfs w j idecl k cdecl i d X pv bs)
           ixr_hbodies ixr_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ h => h)
           (fun _ _ => mkAndS (fun h => h) (fun h => h)) eq_refl eq_refl ixr_hGp_in)).
Qed.

(** rr : Type1 := node (ll : list (list rr)) (f : forall x : Type0, list rr) :
    a composition [list (list T)] and a nesting under a product. *)
Definition rr_kn : kername := (MPfile ["SetModelR249"], "rr").
Definition rr_ind : inductive := mkInd rr_kn 0.
Definition rr_self : term := tInd rr_ind [] [].
Definition rr_tll : term := tInd list_ind [] [tInd list_ind [] [rr_self]].
Definition rr_tf : term := tProd (bn "x") (Sort.super Sort.type0) Sort.type1 (tSort Sort.type0) (tInd list_ind [] [rr_self]).
Definition rr_node : constructor_body :=
  {| cstr_name := "node"; cstr_args := [vass (bn "f") Sort.type1 rr_tf; vass (bn "ll") Sort.type1 rr_tll];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 2 |}.
Definition rr_body : one_inductive_body :=
  {| ind_name := "rr"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [rr_node]; ind_projs := []; ind_relevance := Relevant |}.
Definition rr_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [rr_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition rr_g0 : genv := block_base (genv_of [(list_kn, InductiveDecl list_mdecl)]) rr_kn rr_mdecl.
Lemma rr_hg0 : genv_ok rr_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.

Definition rr_cc w : ccomp 1 (rr_g0.(g_ind) list_ind [] w) (mkpos 0) :=
  ccomp_of_inv 1 rr_g0 list_ind [] w
    (list_container_inv_gen (block_base list_g list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok [])) rr_g0 [] w
       (fun args => eqS_refl _)).

Definition rr_D w : ZFSet := interp_sort w Sort.type0.
Definition rr_Ab w : ZFSet := (cc_A (rr_cc w) ∪ rr_D w) ⨯ (cc_A (rr_cc w) ⨯ oneS).
Lemma rr_hAb w : rr_Ab w ∈ 𝕍 1.
Proof.
  exact (setProd_typing 1 (setUnion_typing 1 (cc_hA (rr_cc w)) (ZFuniv_hierarchy 0))
           (setProd_typing 1 (cc_hA (rr_cc w)) (oneS_in_univ 1))).
Qed.

(** The self field, inside [list]. *)
Definition rr_Bi w : ZFSet -> ZFSet := cc_compB (rr_cc w) [] (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [] ; x ⟩).
Definition rr_Gi w : ZFSet -> ZFSet -> ZFSet := cc_compG (rr_cc w) [] (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [] ; x ⟩).
Definition rr_m w : nat := lvl w (Sort.sort_of_product (Sort.super Sort.type0) Sort.type1).

Definition rr_B w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match i with
  | 0 => cc_compB (rr_cc w) [] (fun _ => rr_Bi w) (fun _ => rr_Gi w)
  | _ => fun f => AC.dpairs (rr_D w) (fun d => rr_Bi w (setAppArr (rr_D w) (𝕍 (rr_m w)) f d))
  end.
Definition rr_G w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match i with
  | 0 => cc_compG (rr_cc w) [] (fun _ => rr_Bi w) (fun _ => rr_Gi w)
  | _ => fun f p => rr_Gi w (setAppArr (rr_D w) (𝕍 (rr_m w)) f (pfst p)) (psnd p)
  end.

Lemma rr_acc_in w γ : AC.AccR 1 (fun X => Qop rr_g0 rr_kn rr_mdecl w X γ (tInd list_ind [] [rr_self]))
  (cc_A (rr_cc w) ⨯ oneS) (rr_Bi w) (rr_Gi w).
Proof.
  exact (qacc_cont rr_g0 rr_kn rr_mdecl 1 w list_ind [] eq_refl [] [] eq_refl eq_refl γ (rr_cc w)
           _ oneS _ _ (qacc_self rr_g0 rr_kn rr_mdecl 1 w γ 0 [] eq_refl)
           (fun X hX => qself_small rr_g0 rr_kn rr_mdecl 1 w X γ 0 [] hX eq_refl)).
Qed.

Lemma rr_small_in w γ X : AC.TSp 1 X -> Qop rr_g0 rr_kn rr_mdecl w X γ (tInd list_ind [] [rr_self]) ∈ 𝕍 1.
Proof.
  intros hX. exact (qcont_small rr_g0 rr_kn rr_mdecl 1 w list_ind [] eq_refl [] [] eq_refl eq_refl γ (rr_cc w) X _ hX
                      (fun X' hX' => qself_small rr_g0 rr_kn rr_mdecl 1 w X' γ 0 [] hX' eq_refl)).
Qed.

Lemma rr_hacc w j idecl k cdecl i d γ :
  nth_error rr_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  AC.AccR 1 (fun X => Qop rr_g0 rr_kn rr_mdecl w X γ d.(decl_type)) (rr_Ab w) (rr_B w j k i γ) (rr_G w j k i γ).
Proof.
  intros hj hk hi.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|i]]; cbn in hi; [| |destruct i; discriminate]; injection hi as <-.
  - refine (acc_widen 1 _ _ _ _ _ _ (qacc_cont rr_g0 rr_kn rr_mdecl 1 w list_ind [] eq_refl [] [] eq_refl eq_refl γ
             (rr_cc w) _ _ _ _ (rr_acc_in w γ) (fun X hX => rr_small_in w γ X hX))).
    apply setProd_incl; [intros x hx; apply inSetUnion; left; exact hx|intros x hx; exact hx].
  - refine (acc_widen 1 _ _ _ _ _ _ (qacc_pi rr_g0 rr_kn rr_mdecl 1 w γ (bn "x") (Sort.super Sort.type0) Sort.type1 (tSort Sort.type0) _ _ _ _
             eq_refl eq_refl (fun d _ => rr_acc_in w (scons d γ)))).
    apply setProd_incl; [intros x hx; apply inSetUnion; right; exact hx|intros x hx; exact hx].
Qed.

Lemma rr_hfs w j idecl k cdecl i d X pv bs :
  nth_error rr_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> (fun _ _ => TrueS) w pv -> #|bs| = i ->
  (forall b, In b bs -> b ∈ 𝕍 1) -> AC.TSp 1 X ->
  Qop rr_g0 rr_kn rr_mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi _ _ _ hX.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|i]]; cbn in hi; [| |destruct i; discriminate]; injection hi as <-.
  - exact (qcont_small rr_g0 rr_kn rr_mdecl 1 w list_ind [] eq_refl [] [] eq_refl eq_refl _ (rr_cc w) X _ hX
             (fun X' hX' => rr_small_in w _ X' hX')).
  - unfold Qop. cbn [decl_type rr_tf interp]. cbn [Sort.is_propositional].
    change (setPi 1 (rr_D w) (fun a => Qop rr_g0 rr_kn rr_mdecl w X (scons a (pushl bs (pushl pv junk)))
              (tInd list_ind [] [rr_self])) ∈ 𝕍 1).
    exact (setPi_typing 1 (ZFuniv_hierarchy 0) (fun a _ => rr_small_in w _ X hX)).
Qed.

Lemma rr_hbodies j idecl : nth_error rr_mdecl.(ind_bodies) j = Some idecl -> qbody_ok rr_kn rr_mdecl idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

(** T2/T3: composition [list (list T)] and nesting under a product. *)
Theorem rr_hmono : ctor_mono rr_g0 rr_kn rr_mdecl.
Proof.
  exact (ctor_mono_of_on_true _ _ _ (qnested_ctor_mono rr_g0 rr_kn rr_mdecl (fun _ _ => TrueS) (fun _ => True) gclosed_true (fun _ => 1)
           rr_Ab (fun w _ => rr_hAb w) rr_B rr_G (fun w j idecl k cdecl i d γ _ => rr_hacc w j idecl k cdecl i d γ)
           (fun w j idecl k cdecl i d X pv bs _ => rr_hfs w j idecl k cdecl i d X pv bs)
           rr_hbodies rr_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ h => h)
           (fun _ _ => mkAndS (fun h => h) (fun h => h)) eq_refl eq_refl (fun _ _ _ _ _ => ttS))).
Qed.

(** ** T1: a non-recursive container, [prod (A B : Type1) : Type1 := pair (a : A) (b : B)].
    Its environment reads [ind_sem] (block_noocc), not a least fixed point. *)
Definition prod_kn : kername := (MPfile ["SetModelR249p"], "prod").
Definition prod_ind : inductive := mkInd prod_kn 0.
Definition prod_pair : constructor_body :=
  {| cstr_name := "pair"; cstr_args := [vass (bn "b") Sort.type1 (tRel 1); vass (bn "a") Sort.type1 (tRel 1)];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 2 |}.
Definition prod_body : one_inductive_body :=
  {| ind_name := "prod"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [prod_pair]; ind_projs := []; ind_relevance := Relevant |}.
Definition prod_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass (bn "B") (Sort.super Sort.type1) (tSort Sort.type1);
                    vass (bn "A") (Sort.super Sort.type1) (tSort Sort.type1)];
     ind_bodies := [prod_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** The pairs of [A] and [B], tagged as values of [pair]. *)
Definition PS (A B : ZFSet) : ZFSet := AC.dpairs A (fun _ => AC.dpairs B (fun _ => setSingl ∅)).
Definition PT (A B : ZFSet) : ZFSet := AC.tagsum [tt] (fun _ _ _ => PS A B) (fun _ => ∅).
Definition prod_guard (args : list ZFSet) : SProp :=
  #|args| ≡ 2 ∧ nth 0 args ∅ ∈ 𝕍 1 ∧ nth 1 args ∅ ∈ 𝕍 1.

Lemma list_nil_eqS (l : list ZFSet) : [] ≡ l -> l = [].
Proof. destruct l as [|r l]; [reflexivity|]. intros h. destruct (transpS (fun l => match l with [] => TrueS | _ => FalseS end) h ttS). Qed.

Lemma prod_sem g u v args : g_ind (genv_of ((prod_kn, InductiveDecl prod_mdecl) :: g)) prod_ind u v args ≡
  {x ϵ PT (nth 0 args ∅) (nth 1 args ∅) ∣ prod_guard args}.
Proof.
  cbn -[ind_sem pars_fit projs_ok PT]. unfold ind_of. cbn -[ind_sem pars_fit projs_ok PT].
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [hx hg].
  - destruct hg as [[hl hp] _]. unfold ind_sem in hx. apply ZFincomp in hx. destruct hx as [_ [k [bs [ex hf]]]].
    destruct args as [|A [|B rest]]; cbn in hl; try destruct hl.
    cbn in hp. destruct hp as [hA [hB _]].
    destruct k as [|k]; [|destruct k; destruct hf].
    cbn in hf. destruct hf as [hbs [hts hi]].
    destruct bs as [|a [|b [|? ?]]]; cbn in hbs; try discriminate (nat_eqS_eq _ _ hbs).
    pose proof (list_nil_eqS _ hi) as erest; subst rest. cbn in hts. destruct hts as [ha [hb _]].
    split; [|split; [reflexivity|split; [exact hA|exact hB]]].
    refine (transpS (fun y => y ∈ _) (sym ex) _). cbn.
    refine (AC.tagsum_intro [tt] (fun _ _ _ => PS A B) (fun _ => ∅) 0 tt _ eq_refl _); unfold PS.
    refine (AC.dpairs_intro _ _ _ _ ha (AC.dpairs_intro _ _ _ _ hb _)). apply inSetSingl. reflexivity.
  - destruct hg as [hl [hA hB]].
    destruct args as [|A [|B [|? ?]]]; cbn in hl; try discriminate (nat_eqS_eq _ _ hl).
    cbn in hA, hB. destruct (AC.in_tagsum _ _ _ _ hx) as [k hk].
    destruct k as [|k]; [|destruct k; destruct hk]. cbn in hk. destruct hk as [_ [hp ex]].
    apply AC.in_dpairs in hp. destruct hp as [a [ha [e [he ee]]]].
    apply AC.in_dpairs in he. destruct he as [b [hb [s [hs es]]]]. apply inSetSingl in hs.
    assert (ex' : x ≡ ctor_val prod_body 0 [a; b]).
    { refine (trans ex _). cbn. refine (fequal (fun y => ⟨ tag 0 ; y ⟩) (trans ee _)).
      refine (fequal (fun y => ⟨ a ; y ⟩) (trans es _)). exact (fequal (fun y => ⟨ b ; y ⟩) hs). }
    assert (hfit : ctor_fits (genv_of g) (subst_instance_valuation u v) prod_mdecl prod_body [A; B] [] 0 [a; b]).
    { cbn. split; [reflexivity|split; [split; [exact ha|split; [exact hb|exact ttS]]|reflexivity]]. }
    split.
    + unfold ind_sem. apply ZFincomp. split.
      * exact (transpS (fun y => y ∈ _) (sym ex') (ctor_in_carrier _ _ _ _ _ _ _ _ hfit)).
      * exists 0. exists [a; b]. split; [exact ex'|exact hfit].
    + split.
      * split; [exact ttS|]. cbn. split; [exact hA|split; [exact hB|exact ttS]].
      * cbn. intros i pdecl hi. destruct i; discriminate.
Qed.

(** The accessibility data of [prod] in its first argument, the second free. *)
Definition PS0 (B : ZFSet) : ZFSet := AC.dpairs B (fun _ => setSingl ∅).
Definition prod_B (x : ZFSet) : ZFSet := AC.selk [tt] (fun _ _ => AC.tinj oneS ∅) (pfst x).
Definition prod_g (x b : ZFSet) : ZFSet :=
  AC.selk [tt] (fun _ _ => AC.pick (pfst b) ⟨ ∅ ; pfst (psnd x) ⟩ ∅) (pfst x).

Lemma prod_acc0 g u w idx :
  AC.AccR 1 (fun F => g_ind (genv_of ((prod_kn, InductiveDecl prod_mdecl) :: g)) prod_ind u w (F ∅ :: idx))
    (AC.tsumS oneS ∅) (fun x => prod_B x) (fun x b => prod_g x b).
Proof.
  refine (AccR_ext_T 1 (fun F => {x ϵ AC.tagsum [tt] (fun _ _ X => AC.dpairs (X ∅) (fun _ => PS0 (nth 0 idx ∅))) F ∣
                                  #|idx| ≡ 1 ∧ nth 0 idx ∅ ∈ 𝕍 1}) _ _ _ _ _ _).
  - intros F hF. refine (sym (trans (prod_sem g u w (F ∅ :: idx)) _)). apply comp_ext; [reflexivity| |].
    + intros _ [hl [_ hB]]. split; [cbn in hl; exact (fequal Nat.pred hl)|exact hB].
    + intros _ [hl hB]. split; [cbn; exact (fequal S hl)|split; [exact (hF ∅)|exact hB]].
  - apply acc_guard. refine (AC.acc_tagsum 1 [tt] _ _ (fun _ _ _ => AC.tinj oneS ∅) (fun _ _ y p => AC.pick (pfst p) ⟨ ∅ ; pfst y ⟩ ∅) _). intros k t _.
    exact (AC.acc_sigma 1 _ _ _ _ (fun _ _ => PS0 (nth 0 idx ∅)) _ _ _ (AC.acc_hole _ ∅) (fun _ => AC.acc_const _ _)).
Qed.

Lemma PT_small A B : A ∈ 𝕍 1 -> B ∈ 𝕍 1 -> PT A B ∈ 𝕍 1.
Proof.
  intros hA hB.
  assert (hPS : PS A B ∈ 𝕍 1).
  { apply dpairs_in_univ; [exact hA|intros a _]. apply dpairs_in_univ; [exact hB|intros b _].
    exact (setSingl_sorting (empty_in_univ 1)). }
  unfold PT. apply union_list_in_univ. apply (all_in_mapi 1 _ [tt] 0). intros k t _. apply repl_in_univ; [exact hPS|].
  intros e he. apply setMkPair_sorting; [apply tag_in_univ|exact (ZFuniv_trans _ _ _ he hPS)].
Qed.

Lemma prod_small_any g u w args :
  g_ind (genv_of ((prod_kn, InductiveDecl prod_mdecl) :: g)) prod_ind u w args ∈ 𝕍 1.
Proof.
  refine (transpS (fun s => s ∈ 𝕍 1) (sym (prod_sem g u w _)) _).
  apply comp_guard_small. intros [_ [hA hB]]. exact (PT_small _ _ hA hB).
Qed.

(** T1: [prod] as a [ccomp] in its first argument. *)
Definition prod_cc g u w : ccomp 1 (g_ind (genv_of ((prod_kn, InductiveDecl prod_mdecl) :: g)) prod_ind u w) (mkpos 0) :=
  {| cc_A := AC.tsumS oneS ∅; cc_hA := AC.tsumS_small _ _ _ (oneS_in_univ 1) (empty_in_univ 1);
     cc_B := fun _ => prod_B; cc_g := fun _ => prod_g;
     cc_acc := fun idx => prod_acc0 g u w idx;
     cc_small := fun F idx _ => prod_small_any g u w _ |}.

(** pb : Type1 := c (x : prod pb pb): nesting through a non-recursive
    container at two positions at once ([typing × typing] in [lift_typing]). *)
Definition pb_kn : kername := (MPfile ["SetModelR249"], "pb").
Definition pb_ind : inductive := mkInd pb_kn 0.
Definition pb_self : term := tInd pb_ind [] [].
Definition pb_c : constructor_body :=
  {| cstr_name := "c"; cstr_args := [vass (bn "x") Sort.type1 (tInd prod_ind [] [pb_self; pb_self])];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 1 |}.
Definition pb_body : one_inductive_body :=
  {| ind_name := "pb"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [pb_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition pb_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [pb_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition pb_g0 : genv := block_base (genv_of [(prod_kn, InductiveDecl prod_mdecl)]) pb_kn pb_mdecl.
Lemma pb_hg0 : genv_ok pb_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.

Lemma pb_Qop w X γ : Qop pb_g0 pb_kn pb_mdecl w X γ (tInd prod_ind [] [pb_self; pb_self]) ≡
  pb_g0.(g_ind) prod_ind [] w [Qop pb_g0 pb_kn pb_mdecl w X γ pb_self; Qop pb_g0 pb_kn pb_mdecl w X γ pb_self].
Proof. unfold Qop. cbn [interp gV g_ind map]. assert (e : (prod_kn == pb_kn) = false) by (vm_compute; reflexivity). rewrite e. reflexivity. Qed.

Definition pb_accd w γ : accd 1 (fun X => Qop pb_g0 pb_kn pb_mdecl w X γ (tInd prod_ind [] [pb_self; pb_self])).
Proof.
  econstructor.
  refine (AccR_ext_T 1 (fun X => {x ϵ AC.tagsum [tt] (fun _ _ X => AC.dpairs (Qop pb_g0 pb_kn pb_mdecl w X γ pb_self)
             (fun _ => PS0 (Qop pb_g0 pb_kn pb_mdecl w X γ pb_self))) X ∣ TrueS}) _ _ _ _ _ _).
  - intros X hX. refine (sym (trans (pb_Qop w X γ) (trans (prod_sem [] [] w _) _))). apply comp_ext; [reflexivity| |].
    + intros _ _. exact ttS.
    + intros _ _. split; [reflexivity|split; exact (qself_small pb_g0 pb_kn pb_mdecl 1 w X γ 0 [] hX eq_refl)].
  - apply acc_guard. refine (AC.acc_tagsum 1 [tt] _ _ _ _ _). intros k t _.
    refine (AC.acc_sigma 1 _ _ _ _ _ _ _ _ (qacc_self pb_g0 pb_kn pb_mdecl 1 w γ 0 [] eq_refl) (fun _ => _)).
    refine (AC.acc_sigma 1 _ _ _ _ (fun _ _ => setSingl ∅) _ _ _ (qacc_self pb_g0 pb_kn pb_mdecl 1 w γ 0 [] eq_refl)
              (fun _ => AC.acc_const _ _)).
Defined.

Definition pb_Ab (w : valuation) : ZFSet := ad_A 1 _ (pb_accd w (fun _ => ∅)).
Lemma pb_hAb w : pb_Ab w ∈ 𝕍 1.
Proof. unfold pb_Ab. cbn. apply AC.tsumS_small; [exact (oneS_in_univ 1)|]. apply AC.tsumS_small; [exact (oneS_in_univ 1)|exact (empty_in_univ 1)]. Qed.
Definition pb_B w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet := ad_B 1 _ (pb_accd w γ).
Definition pb_G w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet := ad_g 1 _ (pb_accd w γ).

Lemma pb_hacc w j idecl k cdecl i d γ :
  nth_error pb_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  AC.AccR 1 (fun X => Qop pb_g0 pb_kn pb_mdecl w X γ d.(decl_type)) (pb_Ab w) (pb_B w j k i γ) (pb_G w j k i γ).
Proof.
  intros hj hk hi.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|i]; cbn in hi; [|destruct i; discriminate]; injection hi as <-.
  exact (ad_acc 1 _ (pb_accd w γ)).
Qed.

Lemma pb_hfs w j idecl k cdecl i d X pv bs :
  nth_error pb_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> (fun _ _ => TrueS) w pv -> #|bs| = i ->
  (forall b, In b bs -> b ∈ 𝕍 1) -> AC.TSp 1 X ->
  Qop pb_g0 pb_kn pb_mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi _ _ _ hX.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|i]; cbn in hi; [|destruct i; discriminate]; injection hi as <-.
  refine (transpS (fun s => s ∈ 𝕍 1) (sym (pb_Qop w X _)) _). exact (prod_small_any [] [] w _).
Qed.

Lemma pb_hbodies j idecl : nth_error pb_mdecl.(ind_bodies) j = Some idecl -> qbody_ok pb_kn pb_mdecl idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

(** T1+T2: nesting through the non-recursive [prod] at both positions. *)
Theorem pb_hmono : ctor_mono pb_g0 pb_kn pb_mdecl.
Proof.
  exact (ctor_mono_of_on_true _ _ _ (qnested_ctor_mono pb_g0 pb_kn pb_mdecl (fun _ _ => TrueS) (fun _ => True) gclosed_true (fun _ => 1)
           pb_Ab (fun w _ => pb_hAb w) pb_B pb_G (fun w j idecl k cdecl i d γ _ => pb_hacc w j idecl k cdecl i d γ)
           (fun w j idecl k cdecl i d X pv bs _ => pb_hfs w j idecl k cdecl i d X pv bs)
           pb_hbodies pb_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ h => h)
           (fun _ _ => mkAndS (fun h => h) (fun h => h)) eq_refl eq_refl (fun _ _ _ _ _ => ttS))).
Qed.

(** ** T3: a family container, [sigT (A : Type1) (P : A -> Type1) : Type1 := existT (a : A) (b : P a)]. *)
Definition sig_kn : kername := (MPfile ["SetModelR249s"], "sigT").
Definition sig_ind : inductive := mkInd sig_kn 0.
Definition sig_PT : term := tProd (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 0) (tSort Sort.type1).
Definition sig_c : constructor_body :=
  {| cstr_name := "existT";
     cstr_args := [vass (bn "b") Sort.type1 (tApp (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 2) (tSort Sort.type1) (tRel 1) (tRel 0));
                   vass (bn "a") Sort.type1 (tRel 1)];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 2 |}.
Definition sig_body : one_inductive_body :=
  {| ind_name := "sigT"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [sig_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition sig_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass (bn "P") (Sort.super Sort.type1) sig_PT;
                    vass (bn "A") (Sort.super Sort.type1) (tSort Sort.type1)];
     ind_bodies := [sig_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition SS (A P : ZFSet) : ZFSet := AC.dpairs A (fun a => AC.dpairs (app P a) (fun _ => setSingl ∅)).
Definition ST (A P : ZFSet) : ZFSet := AC.tagsum [tt] (fun _ _ _ => SS A P) (fun _ => ∅).

Definition sig_guard (args : list ZFSet) : SProp :=
  #|args| ≡ 2 ∧ nth 0 args ∅ ∈ 𝕍 1 ∧ nth 1 args ∅ ∈ setPi 2 (nth 0 args ∅) (fun _ => 𝕍 1).

Lemma sig_sem g u v args : g_ind (genv_of ((sig_kn, InductiveDecl sig_mdecl) :: g)) sig_ind u v args ≡
  {x ϵ ST (nth 0 args ∅) (nth 1 args ∅) ∣ sig_guard args}.
Proof.
  cbn -[ind_sem pars_fit projs_ok ST]. unfold ind_of. cbn -[ind_sem pars_fit projs_ok ST].
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [hx hg].
  - destruct hg as [[hl hp] _]. unfold ind_sem in hx. apply ZFincomp in hx. destruct hx as [_ [k [bs [ex hf]]]].
    destruct args as [|A [|P rest]]; cbn in hl; try destruct hl.
    cbn in hp. destruct hp as [hA [hP _]].
    destruct k as [|k]; [|destruct k; destruct hf].
    cbn in hf. destruct hf as [hbs [hts hi]].
    destruct bs as [|a [|b [|? ?]]]; cbn in hbs; try discriminate (nat_eqS_eq _ _ hbs).
    pose proof (list_nil_eqS _ hi) as erest; subst rest. cbn in hts. destruct hts as [ha [hb _]].
    split; [|split; [reflexivity|split; [exact hA|exact hP]]].
    refine (transpS (fun y => y ∈ _) (sym ex) _). cbn.
    refine (AC.tagsum_intro [tt] (fun _ _ _ => SS A P) (fun _ => ∅) 0 tt _ eq_refl _); unfold SS.
    refine (AC.dpairs_intro _ _ _ _ ha (AC.dpairs_intro _ _ _ _ hb _)). apply inSetSingl. reflexivity.
  - destruct hg as [hl [hA hP]].
    destruct args as [|A [|P [|? ?]]]; cbn in hl; try discriminate (nat_eqS_eq _ _ hl).
    cbn in hA, hP. destruct (AC.in_tagsum _ _ _ _ hx) as [k hk].
    destruct k as [|k]; [|destruct k; destruct hk]. cbn in hk. destruct hk as [_ [hp ex]].
    apply AC.in_dpairs in hp. destruct hp as [a [ha [e [he ee]]]].
    apply AC.in_dpairs in he. destruct he as [b [hb [s [hs es]]]]. apply inSetSingl in hs.
    assert (ex' : x ≡ ctor_val sig_body 0 [a; b]).
    { refine (trans ex _). cbn. refine (fequal (fun y => ⟨ tag 0 ; y ⟩) (trans ee _)).
      refine (fequal (fun y => ⟨ a ; y ⟩) (trans es _)). exact (fequal (fun y => ⟨ b ; y ⟩) hs). }
    assert (hfit : ctor_fits (genv_of g) (subst_instance_valuation u v) sig_mdecl sig_body [A; P] [] 0 [a; b]).
    { cbn. split; [reflexivity|split; [split; [exact ha|split; [exact hb|exact ttS]]|reflexivity]]. }
    split.
    + unfold ind_sem. apply ZFincomp. split.
      * exact (transpS (fun y => y ∈ _) (sym ex') (ctor_in_carrier _ _ _ _ _ _ _ _ hfit)).
      * exists 0. exists [a; b]. split; [exact ex'|exact hfit].
    + split.
      * split; [exact ttS|]. cbn. split; [exact hA|split; [exact hP|exact ttS]].
      * cbn. intros i pdecl hi. destruct i; discriminate.
Qed.

Lemma ST_small A P : A ∈ 𝕍 1 -> P ∈ setPi 2 A (fun _ => 𝕍 1) -> ST A P ∈ 𝕍 1.
Proof.
  intros hA hP.
  assert (hSS : SS A P ∈ 𝕍 1).
  { apply dpairs_in_univ; [exact hA|intros a ha]. apply dpairs_in_univ; [exact (app_in_pi _ _ _ _ _ hP ha)|intros b _].
    exact (setSingl_sorting (empty_in_univ 1)). }
  unfold ST. apply union_list_in_univ. apply (all_in_mapi 1 _ [tt] 0). intros k t _. apply repl_in_univ; [exact hSS|].
  intros e he. apply setMkPair_sorting; [apply tag_in_univ|exact (ZFuniv_trans _ _ _ he hSS)].
Qed.

Lemma sig_small_any g u w args :
  g_ind (genv_of ((sig_kn, InductiveDecl sig_mdecl) :: g)) sig_ind u w args ∈ 𝕍 1.
Proof.
  refine (transpS (fun s => s ∈ 𝕍 1) (sym (sig_sem g u w _)) _).
  apply comp_guard_small. intros [_ [hA hP]]. exact (ST_small _ _ hA hP).
Qed.

Lemma comp_false A A' (Q Q' : SProp) : (Q -> FalseS) -> (Q' -> FalseS) -> {x ϵ A ∣ Q} ≡ {x ϵ A' ∣ Q'}.
Proof.
  intros h h'. apply ZFext; intros x hx; apply ZFincomp in hx; destruct hx as [_ hq];
    [destruct (h hq)|destruct (h' hq)].
Qed.

Lemma dpairs_ext_in A F F' : (forall a, a ∈ A -> F a ≡ F' a) -> AC.dpairs A F ≡ AC.dpairs A F'.
Proof.
  intros eF. apply ZFext; intros p hp; apply AC.in_dpairs in hp; destruct hp as [a [ha [b [hb e]]]];
    apply AC.in_dpairs; exists a; (split; [exact ha|]); exists b; (split; [|exact e]).
  - exact (transpS (fun s => b ∈ s) (eF a ha) hb).
  - exact (transpS (fun s => b ∈ s) (sym (eF a ha)) hb).
Qed.

(** The accessibility data of [sigT] in its family argument [P := lam A F]. *)
Definition sig_accd g u w idx :
  accd 1 (fun F => g_ind (genv_of ((sig_kn, InductiveDecl sig_mdecl) :: g)) sig_ind u w (mkfam 1 0 F idx)).
Proof.
  econstructor.
  refine (AccR_ext_T 1 (fun F => {x ϵ AC.tagsum [tt] (fun _ _ X => AC.dpairs (nth 0 idx ∅)
             (fun a => AC.dpairs (X a) (fun _ => setSingl ∅))) F ∣ #|idx| ≡ 1 ∧ nth 0 idx ∅ ∈ 𝕍 1}) _ _ _ _ _ _).
  - intros F hF. apply sym. refine (trans (sig_sem g u w _) _).
    destruct idx as [|A [|B rest]].
    + apply comp_false; intros [hl _]; cbn in hl; discriminate (nat_eqS_eq _ _ hl).
    + cbn. apply comp_ext.
      * refine (fequal (fun D => AC.tagsum [tt] (fun _ _ _ => D) (fun _ => ∅)) _).
        apply dpairs_ext_in. intros a ha.
        exact (fequal (fun D => AC.dpairs D (fun _ => setSingl ∅)) (app_lam A F a ha)).
      * intros _ [_ [hA _]]. split; [reflexivity|exact hA].
      * intros _ [_ hA]. split; [reflexivity|split; [exact hA|]].
        exact (lam_in_pi 2 A (fun _ => 𝕍 1) F (fun _ _ => ZFuniv_hierarchy 1) (fun a _ => hF a)).
    + apply comp_false; intros [hl _]; cbn in hl; discriminate (nat_eqS_eq _ _ hl).
  - apply acc_guard. refine (AC.acc_tagsum 1 [tt] _ _ _ _ _). intros k t _.
    refine (AC.acc_sigma 1 _ _ _ _ _ _ _ _ (AC.acc_const _ _) (fun a => _)).
    exact (AC.acc_sigma 1 _ _ _ _ (fun _ _ => setSingl ∅) _ _ _ (AC.acc_hole _ a) (fun _ => AC.acc_const _ _)).
Defined.

(** T3: [sigT] as a [ccomp] in its family argument. *)
Definition sig_cc g u w : ccomp 1 (g_ind (genv_of ((sig_kn, InductiveDecl sig_mdecl) :: g)) sig_ind u w) (mkfam 1 0) :=
  {| cc_A := AC.tsumS ∅ (AC.tsumS oneS ∅);
     cc_hA := AC.tsumS_small _ _ _ (empty_in_univ 1) (AC.tsumS_small _ _ _ (oneS_in_univ 1) (empty_in_univ 1));
     cc_B := fun idx => ad_B 1 _ (sig_accd g u w idx); cc_g := fun idx => ad_g 1 _ (sig_accd g u w idx);
     cc_acc := fun idx => ad_acc 1 _ (sig_accd g u w idx);
     cc_small := fun F idx _ => sig_small_any g u w _ |}.

(** sg : Type1 := c (x : sigT Type0 (fun _ => sg)): a block in the predicate of a family container. *)
Definition sg_kn : kername := (MPfile ["SetModelR249"], "sg").
Definition sg_ind : inductive := mkInd sg_kn 0.
Definition sg_self : term := tInd sg_ind [] [].
Definition sg_fld : term :=
  tInd sig_ind [] [tSort Sort.type0;
                   tLambda (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1) sg_self].
Definition sg_c : constructor_body :=
  {| cstr_name := "c"; cstr_args := [vass (bn "x") Sort.type1 sg_fld];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 1 |}.
Definition sg_body : one_inductive_body :=
  {| ind_name := "sg"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [sg_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition sg_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [sg_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition sg_g0 : genv := block_base (genv_of [(sig_kn, InductiveDecl sig_mdecl)]) sg_kn sg_mdecl.
Lemma sg_hg0 : genv_ok sg_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.
Lemma sg_ne : (inductive_mind sig_ind == sg_kn) = false.
Proof. vm_compute. reflexivity. Qed.

Definition sg_cc w : ccomp 1 (g_ind sg_g0 sig_ind [] w) (mkfam #|[tSort Sort.type0]| 0) := sig_cc [] [] w.
Definition sg_Ab (w : valuation) : ZFSet := AC.tsumS ∅ (AC.tsumS oneS ∅) ⨯ oneS.
Lemma sg_hAb w : sg_Ab w ∈ 𝕍 1.
Proof. exact (setProd_typing 1 (cc_hA (sg_cc w)) (oneS_in_univ 1)). Qed.
Definition sg_idx w (γ : nat -> ZFSet) : list ZFSet := map (interp sg_g0 w γ) ([tSort Sort.type0] ++ []).
Definition sg_B w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  cc_compB (sg_cc w) (sg_idx w γ) (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [] ; x ⟩).
Definition sg_G w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  cc_compG (sg_cc w) (sg_idx w γ) (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [] ; x ⟩).

Lemma sg_acc w γ : AC.AccR 1 (fun X => Qop sg_g0 sg_kn sg_mdecl w X γ sg_fld) (sg_Ab w) (sg_B w 0 0 0 γ) (sg_G w 0 0 0 γ).
Proof.
  exact (qacc_fam sg_g0 sg_kn sg_mdecl 1 w sig_ind [] sg_ne [tSort Sort.type0] [] eq_refl eq_refl γ 0 (sg_cc w)
           (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1) sg_self _ _ _ eq_refl eq_refl (eqS_refl _)
           (fun d => qacc_self sg_g0 sg_kn sg_mdecl 1 w (scons d γ) 0 [] eq_refl)
           (fun d X hX => qself_small sg_g0 sg_kn sg_mdecl 1 w X (scons d γ) 0 [] hX eq_refl)).
Qed.

Lemma sg_hacc w j idecl k cdecl i d γ :
  nth_error sg_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  AC.AccR 1 (fun X => Qop sg_g0 sg_kn sg_mdecl w X γ d.(decl_type)) (sg_Ab w) (sg_B w j k i γ) (sg_G w j k i γ).
Proof.
  intros hj hk hi.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|i]; cbn in hi; [|destruct i; discriminate]; injection hi as <-.
  exact (sg_acc w γ).
Qed.

Lemma sg_hfs w j idecl k cdecl i d X pv bs :
  nth_error sg_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> (fun _ _ => TrueS) w pv -> #|bs| = i ->
  (forall b, In b bs -> b ∈ 𝕍 1) -> AC.TSp 1 X ->
  Qop sg_g0 sg_kn sg_mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi _ _ _ hX.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|i]; cbn in hi; [|destruct i; discriminate]; injection hi as <-.
  unfold Qop, vass. cbn [decl_type]. unfold sg_fld. cbn [interp map]. unfold gV. cbn [g_ind]. rewrite (sg_ne : (sig_kn == sg_kn) = false). exact (sig_small_any [] [] w _).
Qed.

Lemma sg_hbodies j idecl : nth_error sg_mdecl.(ind_bodies) j = Some idecl -> qbody_ok sg_kn sg_mdecl idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

(** T3: a block occurring in the predicate argument of a family container. *)
Theorem sg_hmono : ctor_mono sg_g0 sg_kn sg_mdecl.
Proof.
  exact (ctor_mono_of_on_true _ _ _ (qnested_ctor_mono sg_g0 sg_kn sg_mdecl (fun _ _ => TrueS) (fun _ => True) gclosed_true (fun _ => 1)
           sg_Ab (fun w _ => sg_hAb w) sg_B sg_G (fun w j idecl k cdecl i d γ _ => sg_hacc w j idecl k cdecl i d γ)
           (fun w j idecl k cdecl i d X pv bs _ => sg_hfs w j idecl k cdecl i d X pv bs)
           sg_hbodies sg_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ h => h)
           (fun _ _ => mkAndS (fun h => h) (fun h => h)) eq_refl eq_refl (fun _ _ _ _ _ => ttS))).
Qed.

End ModelBlockGTests.
