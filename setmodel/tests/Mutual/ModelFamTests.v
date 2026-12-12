(* Distributed under the terms of the MIT license. *)
(** Run 251: tests of the family container theorem [ccomp_fam_gen]
    ([ModelContainerFam]): the real [All] block, a block nested through
    [All] in its predicate argument, and an indexed variant.  The [list]
    fixture is copied from [ModelBlockNTests] (that file cannot be
    included next to [ModelContainerFam]). *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedDec.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContainerFam.

Module ModelFamTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContainerFam.ModelContainerFam Z C.
Import L.
Set Default Goal Selector "!".

(** ** The [list] fixture (copied from [ModelBlockNTests]) *)
Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.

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

(** ** T1: the real [All] block

    [All (A : Type@{1}) (P : A -> Type@{1}) : list A -> Type@{1}] with
    [All_nil : All A P nil] and
    [All_cons x l : P x -> All A P l -> All A P (cons x l)]. *)
Definition al_kn : kername := (MPfile ["SetModelR251"], "All").
Definition al_ind : inductive := mkInd al_kn 0.
Definition al_Pty : term := tProd (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 0) (tSort Sort.type1).
Definition al_nil : constructor_body :=
  {| cstr_name := "All_nil"; cstr_args := [];
     cstr_indices := [tConstruct list_ind 0 [] [tRel 1]]; cstr_type := tSort Sort.type1; cstr_arity := 0 |}.
Definition al_cons : constructor_body :=
  {| cstr_name := "All_cons";
     cstr_args := [vass (bn "r") Sort.type1 (tInd al_ind [] [tRel 4; tRel 3; tRel 1]);
                   vass (bn "p") Sort.type1
                     (tApp (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 3) (tSort Sort.type1) (tRel 2) (tRel 1));
                   vass (bn "l") Sort.type1 (tInd list_ind [] [tRel 2]);
                   vass (bn "x") Sort.type1 (tRel 1)];
     cstr_indices := [tConstruct list_ind 1 [] [tRel 5; tRel 3; tRel 2]];
     cstr_type := tSort Sort.type1; cstr_arity := 4 |}.
Definition al_body : one_inductive_body :=
  {| ind_name := "All"; ind_indices := [vass (bn "l") Sort.type1 (tInd list_ind [] [tRel 1])];
     ind_sort := Sort.type1;
     ind_type := tProd (bn "A") (Sort.super Sort.type1) (Sort.super Sort.type1) list_tA
                   (tProd (bn "P") (Sort.super Sort.type1) (Sort.super Sort.type1) al_Pty
                      (tProd (bn "l") Sort.type1 (Sort.super Sort.type1) (tInd list_ind [] [tRel 1]) (tSort Sort.type1)));
     ind_type_sort := Sort.super (Sort.super Sort.type1);
     ind_kelim := Some IntoAny; ind_ctors := [al_nil; al_cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition al_dP : context_decl := vass (bn "P") (Sort.super Sort.type1) al_Pty.
Definition al_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [al_dP; vass (bn "A") (Sort.super Sort.type1) list_tA];
     ind_bodies := [al_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition al_Q1 : list context_decl := [vass (bn "A") (Sort.super Sort.type1) list_tA].

Lemma al_hbodies j idecl : nth_error al_mdecl.(ind_bodies) j = Some idecl ->
  body_okF al_kn al_mdecl 1 0 1 idecl.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. vm_compute. reflexivity. Qed.

Lemma al_hlvl w j idecl : nth_error al_mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = 1.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. reflexivity. Qed.

Section AlBlock.
Context (gb : genv).

Lemma al_hnpars : al_mdecl.(ind_npars) = context_assumptions al_mdecl.(ind_params).
Proof. reflexivity. Qed.

Lemma al_hpar R R' w : tagree (gV gb al_kn al_mdecl R) w (gV gb al_kn al_mdecl R') w (ptel al_mdecl).
Proof. cbn. repeat split; intros; reflexivity. Qed.

Lemma al_hpos j idecl k cdecl : nth_error al_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel al_kn al_mdecl j (ptel al_mdecl ++ ctel cdecl) (cstr_concl al_kn al_mdecl j cdecl).
Proof.
  intros hj hk. destruct j as [|j]; [|cbn in hj; destruct j; discriminate].
  cbn in hj. injection hj as <-. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate];
    injection hk as <-.
  - do 2 (apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|]).
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 list_tA) 2)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
  - do 5 (apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|]).
    apply pt_ass with (Γ := []); [reflexivity|refine (mpos_concl al_kn al_mdecl _ [tRel 4; tRel 3; tRel 1] al_ind al_body eq_refl _ _); [repeat constructor|split; reflexivity]|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 list_tA) 6)).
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

End AlBlock.

(** An application of a dependent function with a small domain is small at
    a level its values are small at, also outside its domain. *)
Lemma pi_app_small n m A B F a : F ∈ setPi n A B -> A ∈ 𝕍 m -> (forall a, a ∈ A -> app F a ∈ 𝕍 m) ->
  app F a ∈ 𝕍 m.
Proof.
  intros hF hA hv.
  apply (sub_in_univ m _ (⋃ (repl A (app F)))).
  - intros z hz. have hz' := hz. apply ZFinunion in hz'. destruct hz' as [b [hb _]].
    apply ZFincomp in hb. destruct hb as [_ hab].
    have hF' := hF. apply ZFincomp in hF'. destruct hF' as [harr _].
    apply ZFincomp in harr. destruct harr as [hsub _]. apply ZFinpower in hsub.
    have ha := fstS (setMkPair_detyping (hsub _ hab)).
    apply ZFinunion. exists (app F a). split; [exact (repl_in A (app F) a ha)|exact hz].
  - apply union_in_univ; [exact (repl_in_univ m A (app F) hA hv)|].
    intros y hy. apply in_repl in hy. destruct hy as [x [hx e]].
    exact (transpS (fun s => s ∈ 𝕍 m) (sym e) (hv x hx)).
Qed.

Definition al_gb : genv := block_base (genv_of [(list_kn, InductiveDecl list_mdecl)]) al_kn al_mdecl.
Lemma al_hgb : genv_ok al_gb.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.

Lemma list_g_ind u w args : g_ind al_gb list_ind u w args =
  fib (bbnd list_mdecl (subst_instance_valuation u w))
      (block_lfp (block_base (genv_of []) list_kn list_mdecl) list_kn list_mdecl (subst_instance_valuation u w)) 0 args.
Proof. reflexivity. Qed.

Lemma al_hpc vs : #|vs| = 1 -> [hd ∅ vs] ≡ vs.
Proof. destruct vs as [|a [|b vs]]; try discriminate. intros _. reflexivity. Qed.

Lemma al_hfs w j idecl k cdecl i d γ : nth_error al_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  fview al_kn al_mdecl (0 + i) d.(decl_type) = None -> rviewF al_kn al_mdecl 1 (0 + i) d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 1) -> interp al_gb w γ d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi hf hr hγ.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|[|k]]; [| |destruct k; discriminate]; injection hk as <-;
    destruct i as [|[|[|[|i]]]]; cbn in hi; try discriminate; try (destruct i; discriminate);
    injection hi as <-; try (vm_compute in hf, hr; discriminate).
  - exact (hγ 1).
  - cbn [decl_type vass interp map]. rewrite list_g_ind.
    exact (list_fib_small _ (block_base_ok _ _ _ (genv_of_ok [])) _ (γ 2) [] (hγ 2)).
Qed.

Lemma al_hqs w q1 q2 : #|q1| = 1 -> #|q2| = 0 -> GqF al_gb al_Q1 [] w q1 q2 -> forall i, γF q1 q2 i ∈ 𝕍 1.
Proof.
  destruct q1 as [|A [|]]; try discriminate. destruct q2; [|discriminate]. intros _ _ [[hA _] _] [|[|i]].
  - apply empty_in_univ.
  - exact hA.
  - apply empty_in_univ.
Qed.

Lemma al_hPokF w q Pv : PokF al_gb 1 al_Q1 al_dP w q Pv -> AC.TSp 1 (Fof (fun c => [c]) Pv).
Proof.
  intros [hA hP] c. cbn [Fof appN].
  destruct q as [|A q]; cbn in hA, hP.
  - exact (pi_app_small _ 1 _ _ Pv c hP (empty_in_univ 1) (fun a ha => app_in_pi _ _ _ _ _ hP ha)).
  - exact (pi_app_small _ 1 _ _ Pv c hP (fstS hA) (fun a ha => app_in_pi _ _ _ _ _ hP ha)).
Qed.

Definition al_Ds (w : valuation) (idx : list ZFSet) : list ZFSet := [nth 0 idx ∅].
Definition al_Gidx (w : valuation) (idx : list ZFSet) : SProp := leS 1 #|idx| ∧ nth 0 idx ∅ ∈ 𝕍 1.

Lemma al_hG1 w F idx : AC.TSp 1 F -> al_Gidx w idx ->
  leS 1 #|idx| ∧ PokF al_gb 1 al_Q1 al_dP w (firstn 1 idx) (lamN (al_Ds w idx) (fun l => F (hd ∅ l))).
Proof.
  intros hF [hl hA]. split; [exact hl|]. destruct idx as [|A idx]; [destruct hl|].
  split; [split; [exact hA|exact ttS]|].
  exact (lam_in_pi 2 A (fun _ => 𝕍 1) _ (fun _ _ => ZFuniv_hierarchy 1) (fun a _ => hF a)).
Qed.

Lemma al_hG2 w F idx : AC.TSp 1 F -> leS 1 #|idx| ->
  PokF al_gb 1 al_Q1 al_dP w (firstn 1 idx) (lamN (al_Ds w idx) (fun l => F (hd ∅ l))) -> al_Gidx w idx.
Proof.
  intros _ hl [[hA _] _]. split; [exact hl|]. destruct idx as [|A idx]; [destruct hl|]. exact hA.
Qed.

Definition al_g : genv := genv_of [(al_kn, InductiveDecl al_mdecl); (list_kn, InductiveDecl list_mdecl)].

(** T1: the real [All] as a [ccomp] in its family argument, by [ccomp_fam_gen]. *)
Definition al_cc w : ccomp 1 (g_ind al_g al_ind [] w) (mkfam 1 0) :=
  ccomp_fam_gen al_gb al_kn al_mdecl 1 0 1 (hd ∅) al_Q1 [] (fun c => [c]) al_hpc al_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl al_hbodies al_hgb eq_refl (fun _ => 1) al_hlvl al_hfs al_hqs
    al_hnpars (al_hpar al_gb) (al_hmono al_gb) (al_hΨ al_gb) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
    (fun _ => eq_refl) al_hPokF al_Ds (fun _ _ => eq_refl) al_Gidx al_hG1 al_hG2
    al_g al_ind 0 [] w (fun args => eqS_refl _).

Lemma al_small_any w Pv idx : g_ind al_g al_ind [] w (insF 1 Pv idx) ∈ 𝕍 1.
Proof.
  exact (fib_lfp_small_famF al_gb al_kn al_mdecl 1 0 1 (hd ∅) al_Q1 [] (fun c => [c]) al_hpc al_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl al_hbodies al_hgb eq_refl (fun _ => 1) al_hlvl al_hfs al_hqs
    al_hnpars (al_hpar al_gb) (al_hmono al_gb) (al_hΨ al_gb) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
    al_hPokF _ Pv 0 idx).
Qed.

(** ** T1: a block nested through [All] in its predicate argument

    [T : Type@{1} := c (l : list Type@{0}) (a : All Type@{0} (fun _ => T) l)]. *)
Definition t_kn : kername := (MPfile ["SetModelR251"], "T").
Definition t_ind : inductive := mkInd t_kn 0.
Definition t_fld : term :=
  tInd al_ind [] [tSort Sort.type0;
                  tLambda (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
                    (tInd t_ind [] []);
                  tRel 0].
Definition t_lfld : term := tInd list_ind [] [tSort Sort.type0].
Definition t_c : constructor_body :=
  {| cstr_name := "c"; cstr_args := [vass (bn "a") Sort.type1 t_fld; vass (bn "l") Sort.type1 t_lfld];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 2 |}.
Definition t_body : one_inductive_body :=
  {| ind_name := "T"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [t_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition t_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [t_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition t_g0 : genv := block_base al_g t_kn t_mdecl.
Lemma t_hg0 : genv_ok t_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.
Lemma t_list_g_ind u w args : g_ind t_g0 list_ind u w args =
  fib (bbnd list_mdecl (subst_instance_valuation u w))
      (block_lfp (block_base (genv_of []) list_kn list_mdecl) list_kn list_mdecl (subst_instance_valuation u w)) 0 args.
Proof. reflexivity. Qed.
Lemma t_ne : (inductive_mind al_ind == t_kn) = false.
Proof. vm_compute. reflexivity. Qed.

Definition t_Ab (w : valuation) : ZFSet := cc_A (al_cc w) ⨯ oneS.
Lemma t_hAb w : t_Ab w ∈ 𝕍 1.
Proof. exact (setProd_typing 1 (cc_hA (al_cc w)) (oneS_in_univ 1)). Qed.
Definition t_idx w (γ : nat -> ZFSet) : list ZFSet := map (interp t_g0 w γ) ([tSort Sort.type0] ++ [tRel 0]).
Definition t_B w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match i with
  | 1 => cc_compB (al_cc w) (t_idx w γ) (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [] ; x ⟩)
  | _ => fun _ => ∅
  end.
Definition t_G w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match i with
  | 1 => cc_compG (al_cc w) (t_idx w γ) (fun _ _ => oneS) (fun _ x _ => ⟨ AC.fcode 0 [] ; x ⟩)
  | _ => fun _ _ => ∅
  end.

Lemma t_acc w γ : AC.AccR 1 (fun X => Qop t_g0 t_kn t_mdecl w X γ t_fld) (t_Ab w) (t_B w 0 0 1 γ) (t_G w 0 0 1 γ).
Proof.
  exact (qacc_fam t_g0 t_kn t_mdecl 1 w al_ind [] t_ne [tSort Sort.type0] [tRel 0] eq_refl eq_refl γ 0 (al_cc w)
           (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1) (tInd t_ind [] [])
           _ _ _ eq_refl eq_refl (eqS_refl _)
           (fun d => qacc_self t_g0 t_kn t_mdecl 1 w (scons d γ) 0 [] eq_refl)
           (fun d X hX => qself_small t_g0 t_kn t_mdecl 1 w X (scons d γ) 0 [] hX eq_refl)).
Qed.

Lemma t_hacc w j idecl k cdecl i d γ :
  nth_error t_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  AC.AccR 1 (fun X => Qop t_g0 t_kn t_mdecl w X γ d.(decl_type)) (t_Ab w) (t_B w j k i γ) (t_G w j k i γ).
Proof.
  intros hj hk hi.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|i]]; cbn in hi; [| |destruct i; discriminate]; injection hi as <-.
  - exact (acc_widen _ _ _ _ _ _ (empty_subS _) (qacc_free t_g0 t_kn t_mdecl 1 w γ t_lfld eq_refl)).
  - exact (t_acc w γ).
Qed.

Lemma t_hfs w j idecl k cdecl i d X pv bs :
  nth_error t_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> (fun _ _ => TrueS) w pv -> #|bs| = i ->
  (forall b, In b bs -> b ∈ 𝕍 1) -> AC.TSp 1 X ->
  Qop t_g0 t_kn t_mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi _ _ _ hX.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|i]]; cbn in hi; [| |destruct i; discriminate]; injection hi as <-.
  - refine (transpS (fun s => s ∈ 𝕍 1) (sym (Qop_free t_g0 t_kn t_mdecl w X _ t_lfld eq_refl)) _).
    cbn [interp map t_lfld]. rewrite t_list_g_ind.
    exact (list_fib_small _ (block_base_ok _ _ _ (genv_of_ok [])) _ _ [] (ZFuniv_hierarchy 0)).
  - unfold Qop, vass. cbn [decl_type]. unfold t_fld. cbn [interp map]. unfold gV. cbn [g_ind].
    rewrite t_ne. exact (al_small_any w _ [_; _]).
Qed.

Lemma t_hbodies j idecl : nth_error t_mdecl.(ind_bodies) j = Some idecl -> qbody_ok t_kn t_mdecl idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

(** T1: a block occurring in the predicate argument of the real [All] is
    monotone, from [ccomp_fam_gen] and [qnested_ctor_mono]. *)
Theorem t_hmono : ctor_mono t_g0 t_kn t_mdecl.
Proof.
  exact (qnested_ctor_mono t_g0 t_kn t_mdecl (fun _ _ => TrueS) (fun _ => 1) t_Ab t_hAb t_B t_G t_hacc t_hfs
           t_hbodies t_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ h => h)
           (fun _ _ => mkAndS (fun h => h) (fun h => h)) eq_refl eq_refl (fun _ _ _ _ _ => ttS)).
Qed.

(** ** T1, indexed variant (close to O8): the predicate mentions the block at
    an index taken from the constructor telescope, plus a direct self field.

    [Ti : list Type@{0} -> Type@{1} :=
       c (l : list Type@{0}) (a : All Type@{0} (fun _ => Ti l) l) (r : Ti l) : Ti l]. *)
Definition ti_kn : kername := (MPfile ["SetModelR251"], "Ti").
Definition ti_ind : inductive := mkInd ti_kn 0.
Definition ti_fld : term :=
  tInd al_ind [] [tSort Sort.type0;
                  tLambda (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
                    (tInd ti_ind [] [tRel 1]);
                  tRel 0].
Definition ti_c : constructor_body :=
  {| cstr_name := "c";
     cstr_args := [vass (bn "r") Sort.type1 (tInd ti_ind [] [tRel 1]); vass (bn "a") Sort.type1 ti_fld;
                   vass (bn "l") Sort.type1 t_lfld];
     cstr_indices := [tRel 2]; cstr_type := tSort Sort.type1; cstr_arity := 3 |}.
Definition ti_body : one_inductive_body :=
  {| ind_name := "Ti"; ind_indices := [vass (bn "l") Sort.type1 t_lfld]; ind_sort := Sort.type1;
     ind_type := tProd (bn "l") Sort.type1 (Sort.super Sort.type1) t_lfld (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [ti_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition ti_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [ti_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition ti_g0 : genv := block_base al_g ti_kn ti_mdecl.
Lemma ti_hg0 : genv_ok ti_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.
Lemma ti_list_g_ind u w args : g_ind ti_g0 list_ind u w args =
  fib (bbnd list_mdecl (subst_instance_valuation u w))
      (block_lfp (block_base (genv_of []) list_kn list_mdecl) list_kn list_mdecl (subst_instance_valuation u w)) 0 args.
Proof. reflexivity. Qed.
Lemma ti_ne : (inductive_mind al_ind == ti_kn) = false.
Proof. vm_compute. reflexivity. Qed.

Definition ti_idx w (γ : nat -> ZFSet) : list ZFSet := map (interp ti_g0 w γ) ([tSort Sort.type0] ++ [tRel 0]).
Definition ti_B w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match i with
  | 2 => fun _ => oneS
  | 1 => cc_compB (al_cc w) (ti_idx w γ) (fun _ _ => oneS) (fun d x _ => ⟨ AC.fcode 0 [d] ; x ⟩)
  | _ => fun _ => ∅
  end.
Definition ti_G w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match i with
  | 2 => fun x _ => ⟨ AC.fcode 0 [γ 1] ; x ⟩
  | 1 => cc_compG (al_cc w) (ti_idx w γ) (fun _ _ => oneS) (fun d x _ => ⟨ AC.fcode 0 [γ 0] ; x ⟩)
  | _ => fun _ _ => ∅
  end.

Definition ti_Ab (w : valuation) : ZFSet := (cc_A (al_cc w) ⨯ oneS) ∪ oneS.
Lemma ti_hAb w : ti_Ab w ∈ 𝕍 1.
Proof. exact (setUnion_typing 1 (setProd_typing 1 (cc_hA (al_cc w)) (oneS_in_univ 1)) (oneS_in_univ 1)). Qed.
Lemma ti_sub_l w : cc_A (al_cc w) ⨯ oneS ⊂ ti_Ab w.
Proof. intros z hz. apply inSetUnion. left. exact hz. Qed.
Lemma ti_sub_r w : oneS ⊂ ti_Ab w.
Proof. intros z hz. apply inSetUnion. right. exact hz. Qed.

Lemma ti_hacc w j idecl k cdecl i d γ :
  nth_error ti_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  AC.AccR 1 (fun X => Qop ti_g0 ti_kn ti_mdecl w X γ d.(decl_type)) (ti_Ab w) (ti_B w j k i γ) (ti_G w j k i γ).
Proof.
  intros hj hk hi.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|[|i]]]; cbn in hi; [| | |destruct i; discriminate]; injection hi as <-.
  - exact (acc_widen _ _ _ _ _ _ (empty_subS _) (qacc_free ti_g0 ti_kn ti_mdecl 1 w γ t_lfld eq_refl)).
  - refine (acc_widen _ _ _ _ _ _ (ti_sub_l w) _).
    exact (qacc_fam ti_g0 ti_kn ti_mdecl 1 w al_ind [] ti_ne [tSort Sort.type0] [tRel 0] eq_refl eq_refl γ 0 (al_cc w)
           (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1) (tInd ti_ind [] [tRel 1])
           _ _ _ eq_refl eq_refl (eqS_refl _)
           (fun d => qacc_self ti_g0 ti_kn ti_mdecl 1 w (scons d γ) 0 [tRel 1] eq_refl)
           (fun d X hX => qself_small ti_g0 ti_kn ti_mdecl 1 w X (scons d γ) 0 [tRel 1] hX eq_refl)).
  - exact (acc_widen _ _ _ _ _ _ (ti_sub_r w) (qacc_self ti_g0 ti_kn ti_mdecl 1 w γ 0 [tRel 1] eq_refl)).
Qed.

Lemma ti_hfs w j idecl k cdecl i d X pv bs :
  nth_error ti_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> (fun _ _ => TrueS) w pv -> #|bs| = i ->
  (forall b, In b bs -> b ∈ 𝕍 1) -> AC.TSp 1 X ->
  Qop ti_g0 ti_kn ti_mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi _ _ _ hX.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|[|i]]]; cbn in hi; [| | |destruct i; discriminate]; injection hi as <-.
  - refine (transpS (fun s => s ∈ 𝕍 1) (sym (Qop_free ti_g0 ti_kn ti_mdecl w X _ t_lfld eq_refl)) _).
    cbn [interp map t_lfld]. rewrite ti_list_g_ind.
    exact (list_fib_small _ (block_base_ok _ _ _ (genv_of_ok [])) _ _ [] (ZFuniv_hierarchy 0)).
  - unfold Qop, vass. cbn [decl_type]. unfold ti_fld. cbn [interp map]. unfold gV. cbn [g_ind].
    rewrite ti_ne. exact (al_small_any w _ [_; _]).
  - exact (qself_small ti_g0 ti_kn ti_mdecl 1 w X _ 0 [tRel 1] hX eq_refl).
Qed.

Lemma ti_hbodies j idecl : nth_error ti_mdecl.(ind_bodies) j = Some idecl -> qbody_ok ti_kn ti_mdecl idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

(** T1, indexed variant: [ctor_mono] for [Ti]. *)
Theorem ti_hmono : ctor_mono ti_g0 ti_kn ti_mdecl.
Proof.
  exact (qnested_ctor_mono ti_g0 ti_kn ti_mdecl (fun _ _ => TrueS) (fun _ => 1) ti_Ab ti_hAb ti_B ti_G ti_hacc ti_hfs
           ti_hbodies ti_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ h => h)
           (fun _ _ => mkAndS (fun h => h) (fun h => h)) eq_refl eq_refl (fun _ _ _ _ _ => ttS)).
Qed.


(** ** T2: a faithful small copy of [All_local_env] (assumption case)

    [ALE (A : Type@{1}) (P : list A -> A -> Type@{1}) : list A -> Type@{1} :=
     | ale_nil : ALE A P nil
     | ale_cons (Γ : list A) (a : A) (r : ALE A P Γ) (p : P Γ a) : ALE A P (a :: Γ)].

    The family [P] is binary and is applied to the container's own index
    [Γ] and a field [a]; the real [All_local_env] additionally has a let
    constructor and a [judgment] record argument (see R251). *)
Definition ale_kn : kername := (MPfile ["SetModelR251"], "ALE").
Definition ale_ind : inductive := mkInd ale_kn 0.
Definition ale_Pty : term :=
  tProd (bn "Γ") Sort.type1 (Sort.super Sort.type1) (tInd list_ind [] [tRel 0])
    (tProd (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 1) (tSort Sort.type1)).
Definition ale_nil : constructor_body :=
  {| cstr_name := "ale_nil"; cstr_args := []; cstr_indices := [tConstruct list_ind 0 [] [tRel 1]];
     cstr_type := tSort Sort.type1; cstr_arity := 0 |}.
Definition ale_papp : term :=
  tApp (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 4) (tSort Sort.type1)
    (tApp (bn "Γ") Sort.type1 (Sort.super Sort.type1) (tInd list_ind [] [tRel 4])
       (tProd (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 5) (tSort Sort.type1)) (tRel 3) (tRel 2))
    (tRel 1).
Definition ale_cons : constructor_body :=
  {| cstr_name := "ale_cons";
     cstr_args := [vass (bn "p") Sort.type1 ale_papp;
                   vass (bn "r") Sort.type1 (tInd ale_ind [] [tRel 3; tRel 2; tRel 1]);
                   vass (bn "a") Sort.type1 (tRel 2);
                   vass (bn "Γ") Sort.type1 (tInd list_ind [] [tRel 1])];
     cstr_indices := [tConstruct list_ind 1 [] [tRel 5; tRel 2; tRel 3]];
     cstr_type := tSort Sort.type1; cstr_arity := 4 |}.
Definition ale_body : one_inductive_body :=
  {| ind_name := "ALE"; ind_indices := [vass (bn "l") Sort.type1 (tInd list_ind [] [tRel 1])];
     ind_sort := Sort.type1;
     ind_type := tProd (bn "A") (Sort.super Sort.type1) (Sort.super Sort.type1) list_tA
                   (tProd (bn "P") (Sort.super Sort.type1) (Sort.super Sort.type1) ale_Pty
                      (tProd (bn "l") Sort.type1 (Sort.super Sort.type1) (tInd list_ind [] [tRel 1]) (tSort Sort.type1)));
     ind_type_sort := Sort.super (Sort.super Sort.type1);
     ind_kelim := Some IntoAny; ind_ctors := [ale_nil; ale_cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition ale_dP : context_decl := vass (bn "P") (Sort.super Sort.type1) ale_Pty.
Definition ale_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [ale_dP; vass (bn "A") (Sort.super Sort.type1) list_tA];
     ind_bodies := [ale_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Lemma ale_hbodies j idecl : nth_error ale_mdecl.(ind_bodies) j = Some idecl ->
  body_okF ale_kn ale_mdecl 1 0 2 idecl.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. vm_compute. reflexivity. Qed.

Lemma ale_hlvl w j idecl : nth_error ale_mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = 1.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. reflexivity. Qed.

Section AleBlock.
Context (gb : genv).

Lemma ale_hnpars : ale_mdecl.(ind_npars) = context_assumptions ale_mdecl.(ind_params).
Proof. reflexivity. Qed.

Lemma ale_hpar R R' w : tagree (gV gb ale_kn ale_mdecl R) w (gV gb ale_kn ale_mdecl R') w (ptel ale_mdecl).
Proof. cbn. repeat split; intros; reflexivity. Qed.

Lemma ale_hpos j idecl k cdecl : nth_error ale_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel ale_kn ale_mdecl j (ptel ale_mdecl ++ ctel cdecl) (cstr_concl ale_kn ale_mdecl j cdecl).
Proof.
  intros hj hk. destruct j as [|j]; [|cbn in hj; destruct j; discriminate].
  cbn in hj. injection hj as <-. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate];
    injection hk as <-.
  - do 2 (apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|]).
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 list_tA) 2)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
  - do 4 (apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|]).
    apply pt_ass with (Γ := []); [reflexivity|refine (mpos_concl ale_kn ale_mdecl _ [tRel 3; tRel 2; tRel 1] ale_ind ale_body eq_refl _ _); [repeat constructor|split; reflexivity]|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 list_tA) 6)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
Qed.

Lemma ale_hmono : ctor_mono gb ale_kn ale_mdecl.
Proof. exact (ctor_mono_of_postel gb ale_kn ale_mdecl ale_hnpars ale_hpos). Qed.

Lemma ale_hΨ R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ gb ale_kn ale_mdecl R) (blockΨ gb ale_kn ale_mdecl S).
Proof.
  intros _ _ below. exact (blockΨ_mono_all gb ale_kn ale_mdecl ale_hnpars ale_hpar R S
    (ctor_fits_vmono gb ale_kn ale_mdecl ale_hnpars ale_hpos) below).
Qed.

End AleBlock.

Definition ale_Q1 : list context_decl := [vass (bn "A") (Sort.super Sort.type1) list_tA].
Definition ale_gb : genv := block_base (genv_of [(list_kn, InductiveDecl list_mdecl)]) ale_kn ale_mdecl.
Lemma ale_hgb : genv_ok ale_gb.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.
Lemma ale_list_g_ind u w args : g_ind ale_gb list_ind u w args =
  fib (bbnd list_mdecl (subst_instance_valuation u w))
      (block_lfp (block_base (genv_of []) list_kn list_mdecl) list_kn list_mdecl (subst_instance_valuation u w)) 0 args.
Proof. reflexivity. Qed.

Lemma ale_hpc vs : #|vs| = 2 -> dec 2 (enc vs) ≡ vs.
Proof. intros e. rewrite <- e. exact (dec_enc vs). Qed.

Lemma ale_hfs w j idecl k cdecl i d γ : nth_error ale_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  fview ale_kn ale_mdecl (0 + i) d.(decl_type) = None -> rviewF ale_kn ale_mdecl 1 (0 + i) d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 1) -> interp ale_gb w γ d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi hf hr hγ.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|[|k]]; [| |destruct k; discriminate]; injection hk as <-;
    destruct i as [|[|[|[|i]]]]; cbn in hi; try discriminate; try (destruct i; discriminate);
    injection hi as <-; try (vm_compute in hf, hr; discriminate).
  - exact (list_fib_small _ (block_base_ok _ _ _ (genv_of_ok [])) _ (γ 1) [] (hγ 1)).
  - exact (hγ 2).
Qed.

Lemma ale_hqs w q1 q2 : #|q1| = 1 -> #|q2| = 0 -> GqF ale_gb ale_Q1 [] w q1 q2 -> forall i, γF q1 q2 i ∈ 𝕍 1.
Proof.
  destruct q1 as [|A [|]]; try discriminate. destruct q2; [|discriminate]. intros _ _ [[hA _] _] [|[|i]].
  - apply empty_in_univ.
  - exact hA.
  - apply empty_in_univ.
Qed.

(** A two-argument application of a dependent function with a small domain
    is small at a level its values are small at, for any arguments. *)
Lemma pi_app2_small n m A B F a1 a2 : F ∈ setPi n A B -> A ∈ 𝕍 m ->
  (forall a, a ∈ A -> forall a2, app (app F a) a2 ∈ 𝕍 m) -> app (app F a1) a2 ∈ 𝕍 m.
Proof.
  intros hF hA hv.
  apply (sub_in_univ m _ (⋃ (repl A (fun a => app (app F a) a2)))).
  - intros z hz. have hz' := hz. apply ZFinunion in hz'. destruct hz' as [b [hb _]].
    apply ZFincomp in hb. destruct hb as [_ hab].
    apply ZFinunion in hab. destruct hab as [b' [hb' _]].
    apply ZFincomp in hb'. destruct hb' as [_ hab'].
    have hF' := hF. apply ZFincomp in hF'. destruct hF' as [harr _].
    apply ZFincomp in harr. destruct harr as [hsub _]. apply ZFinpower in hsub.
    have ha := fstS (setMkPair_detyping (hsub _ hab')).
    apply ZFinunion. exists (app (app F a1) a2). split; [exact (repl_in A (fun a => app (app F a) a2) a1 ha)|exact hz].
  - apply union_in_univ; [exact (repl_in_univ m A _ hA (fun a ha => hv a ha a2))|].
    intros y hy. apply in_repl in hy. destruct hy as [x [hx e]].
    exact (transpS (fun s => s ∈ 𝕍 m) (sym e) (hv x hx a2)).
Qed.

Lemma ale_hPokF w q Pv : PokF ale_gb 1 ale_Q1 ale_dP w q Pv -> AC.TSp 1 (Fof (dec 2) Pv).
Proof.
  intros [hA hP] c. cbn [Fof appN dec].
  assert (hA1 : nth 0 (padF 1 q) ∅ ∈ 𝕍 1).
  { destruct q as [|A q]; [exact (empty_in_univ 1)|exact (fstS hA)]. }
  destruct q as [|A q]; cbn in hP, hA1;
  (refine (pi_app2_small _ 1 _ _ Pv _ _ hP _ _);
   [exact (list_fib_small _ (block_base_ok _ _ _ (genv_of_ok [])) _ _ [] hA1)
   |intros a ha a2; exact (pi_app_small _ 1 _ _ _ a2 (app_in_pi _ _ _ _ _ hP ha) hA1
                            (fun x hx => app_in_pi _ _ _ _ _ (app_in_pi _ _ _ _ _ hP ha) hx))]).
Qed.

Definition ale_Ds (w : valuation) (idx : list ZFSet) : list ZFSet :=
  [g_ind ale_gb list_ind [] w [nth 0 idx ∅]; nth 0 idx ∅].
Definition ale_Gidx (w : valuation) (idx : list ZFSet) : SProp := leS 1 #|idx| ∧ nth 0 idx ∅ ∈ 𝕍 1.

Lemma ale_hG1 w F idx : AC.TSp 1 F -> ale_Gidx w idx ->
  leS 1 #|idx| ∧ PokF ale_gb 1 ale_Q1 ale_dP w (firstn 1 idx) (lamN (ale_Ds w idx) (fun l => F (enc l))).
Proof.
  intros hF [hl hA]. split; [exact hl|]. destruct idx as [|A idx]; [destruct hl|].
  split; [split; [exact hA|exact ttS]|]. cbn.
  have hA2 : A ∈ 𝕍 2 := ZFuniv_trans _ _ _ hA (ZFuniv_hierarchy 1).
  refine (lam_in_pi 2 _ _ _ (fun _ _ => setPi_typing 2 hA2 (fun _ _ => ZFuniv_hierarchy 1)) _).
  intros a _. exact (lam_in_pi 2 A (fun _ => 𝕍 1) _ (fun _ _ => ZFuniv_hierarchy 1) (fun b _ => hF _)).
Qed.

Lemma ale_hG2 w F idx : AC.TSp 1 F -> leS 1 #|idx| ->
  PokF ale_gb 1 ale_Q1 ale_dP w (firstn 1 idx) (lamN (ale_Ds w idx) (fun l => F (enc l))) -> ale_Gidx w idx.
Proof.
  intros _ hl [[hA _] _]. split; [exact hl|]. destruct idx as [|A idx]; [destruct hl|]. exact hA.
Qed.

Definition ale_g : genv := genv_of [(ale_kn, InductiveDecl ale_mdecl); (list_kn, InductiveDecl list_mdecl)].

(** T2: the [All_local_env] copy as a [ccomp] in its binary family argument. *)
Definition ale_cc w : ccomp 1 (g_ind ale_g ale_ind [] w) (mkfamN 1 (ale_Ds (subst_instance_valuation [] w)) enc) :=
  ccomp_fam_gen ale_gb ale_kn ale_mdecl 1 0 2 enc ale_Q1 [] (dec 2) ale_hpc ale_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl ale_hbodies ale_hgb eq_refl (fun _ => 1) ale_hlvl ale_hfs ale_hqs
    ale_hnpars (ale_hpar ale_gb) (ale_hmono ale_gb) (ale_hΨ ale_gb) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
    (fun c => length_dec 2 c) ale_hPokF ale_Ds (fun _ _ => eq_refl) ale_Gidx ale_hG1 ale_hG2
    ale_g ale_ind 0 [] w (fun args => eqS_refl _).

Lemma ale_small_any w Pv idx : g_ind ale_g ale_ind [] w (insF 1 Pv idx) ∈ 𝕍 1.
Proof.
  exact (fib_lfp_small_famF ale_gb ale_kn ale_mdecl 1 0 2 enc ale_Q1 [] (dec 2) ale_hpc ale_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl ale_hbodies ale_hgb eq_refl (fun _ => 1) ale_hlvl ale_hfs ale_hqs
    ale_hnpars (ale_hpar ale_gb) (ale_hmono ale_gb) (ale_hΨ ale_gb) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
    ale_hPokF _ Pv 0 idx).
Qed.


Lemma sub_nil_vagree w : vagree (subst_instance_valuation [] w) (subst_instance_valuation [] (subst_instance_valuation [] w)).
Proof. split; [intros; reflexivity|]. intros n. cbn. destruct n; reflexivity. Qed.


(** ** T3: the typing/[wf_local] knot

    [Tk : list Type@{0} -> Type@{0} -> Type@{1} :=
       c (Γ : list Type@{0}) (t : Type@{0})
         (a : ALE Type@{0} (fun Γ' j => Tk Γ' j) Γ) (r : Tk Γ t) : Tk Γ t].

    The block occurs under a two-binder lambda in the binary family
    argument of the [All_local_env] copy, plus a direct self field. *)
Definition tk_kn : kername := (MPfile ["SetModelR251"], "Tk").
Definition tk_ind : inductive := mkInd tk_kn 0.
Definition tk_lT : term := tInd list_ind [] [tSort Sort.type0].
Definition tk_lam : term :=
  tLambda (bn "Γ'") Sort.type1 (Sort.super Sort.type1) tk_lT
    (tProd (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1))
    (tLambda (bn "j") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
       (tInd tk_ind [] [tRel 1; tRel 0])).
Definition tk_fld : term := tInd ale_ind [] [tSort Sort.type0; tk_lam; tRel 1].
Definition tk_c : constructor_body :=
  {| cstr_name := "c";
     cstr_args := [vass (bn "r") Sort.type1 (tInd tk_ind [] [tRel 2; tRel 1]); vass (bn "a") Sort.type1 tk_fld;
                   vass (bn "t") (Sort.super Sort.type0) (tSort Sort.type0); vass (bn "Γ") Sort.type1 tk_lT];
     cstr_indices := [tRel 3; tRel 2]; cstr_type := tSort Sort.type1; cstr_arity := 4 |}.
Definition tk_body : one_inductive_body :=
  {| ind_name := "Tk"; ind_indices := [vass (bn "t") (Sort.super Sort.type0) (tSort Sort.type0); vass (bn "Γ") Sort.type1 tk_lT];
     ind_sort := Sort.type1;
     ind_type := tProd (bn "Γ") Sort.type1 (Sort.super Sort.type1) tk_lT
                   (tProd (bn "t") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1));
     ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [tk_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition tk_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [tk_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition tk_g0 : genv := block_base ale_g tk_kn tk_mdecl.
Lemma tk_hg0 : genv_ok tk_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.
Lemma tk_ne : (inductive_mind ale_ind == tk_kn) = false.
Proof. vm_compute. reflexivity. Qed.

Definition tk_idx w (γ : nat -> ZFSet) : list ZFSet := map (interp tk_g0 w γ) ([tSort Sort.type0] ++ [tRel 1]).
Definition tk_B2 (c : ZFSet) : ZFSet -> ZFSet := fun _ => oneS.
Definition tk_g2 (c : ZFSet) : ZFSet -> ZFSet -> ZFSet := fun x _ => ⟨ AC.fcode 0 [nth 0 (dec 2 c) ∅; nth 1 (dec 2 c) ∅] ; x ⟩.
Definition tk_B w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match i with
  | 3 => fun _ => oneS
  | 2 => cc_compB (ale_cc w) (tk_idx w γ) tk_B2 tk_g2
  | _ => fun _ => ∅
  end.
Definition tk_G w (j k i : nat) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match i with
  | 3 => fun x _ => ⟨ AC.fcode 0 [γ 2; γ 1] ; x ⟩
  | 2 => cc_compG (ale_cc w) (tk_idx w γ) tk_B2 tk_g2
  | _ => fun _ _ => ∅
  end.
Definition tk_Ab (w : valuation) : ZFSet := (cc_A (ale_cc w) ⨯ oneS) ∪ oneS.
Lemma tk_hAb w : tk_Ab w ∈ 𝕍 1.
Proof. exact (setUnion_typing 1 (setProd_typing 1 (cc_hA (ale_cc w)) (oneS_in_univ 1)) (oneS_in_univ 1)). Qed.
Lemma tk_sub_l w : cc_A (ale_cc w) ⨯ oneS ⊂ tk_Ab w.
Proof. intros z hz. apply inSetUnion. left. exact hz. Qed.
Lemma tk_sub_r w : oneS ⊂ tk_Ab w.
Proof. intros z hz. apply inSetUnion. right. exact hz. Qed.

(** The domain [list Type@{0}] read at the block's valuation and at the
    container's (doubly instantiated) valuation agree. *)
Lemma tk_E1 w γ : interp tk_g0 w γ tk_lT ≡
  g_ind ale_gb list_ind [] (subst_instance_valuation [] w) [interp tk_g0 w γ (tSort Sort.type0)].
Proof.
  exact (fib_vagree list_mdecl _ _ _ 0 _ (block_lfp_inv _ _ _) (sub_nil_vagree w)).
Qed.

Lemma tk_acc w γ : AC.AccR 1 (fun X => Qop tk_g0 tk_kn tk_mdecl w X γ tk_fld) (cc_A (ale_cc w) ⨯ oneS)
  (tk_B w 0 0 2 γ) (tk_G w 0 0 2 γ).
Proof.
  exact (qacc_fam2 tk_g0 tk_kn tk_mdecl 1 w ale_ind [] tk_ne [tSort Sort.type0] [tRel 1] eq_refl eq_refl γ
           (ale_Ds (subst_instance_valuation [] w)) _ _ eq_refl (ale_cc w)
           (bn "Γ'") Sort.type1 (Sort.super Sort.type1) tk_lT _
           (bn "j") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
           (tInd tk_ind [] [tRel 1; tRel 0]) oneS tk_B2 tk_g2
           eq_refl eq_refl eq_refl eq_refl (tk_E1 w γ) (fun a => eqS_refl _)
           (fun c => qacc_self tk_g0 tk_kn tk_mdecl 1 w _ 0 [tRel 1; tRel 0] eq_refl)
           (fun d1 d2 X hX => qself_small tk_g0 tk_kn tk_mdecl 1 w X _ 0 [tRel 1; tRel 0] hX eq_refl)).
Qed.

Lemma tk_hacc w j idecl k cdecl i d γ :
  nth_error tk_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  AC.AccR 1 (fun X => Qop tk_g0 tk_kn tk_mdecl w X γ d.(decl_type)) (tk_Ab w) (tk_B w j k i γ) (tk_G w j k i γ).
Proof.
  intros hj hk hi.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|[|[|i]]]]; cbn in hi; [| | | |destruct i; discriminate]; injection hi as <-.
  - exact (acc_widen _ _ _ _ _ _ (empty_subS _) (qacc_free tk_g0 tk_kn tk_mdecl 1 w γ tk_lT eq_refl)).
  - exact (acc_widen _ _ _ _ _ _ (empty_subS _) (qacc_free tk_g0 tk_kn tk_mdecl 1 w γ (tSort Sort.type0) eq_refl)).
  - exact (acc_widen _ _ _ _ _ _ (tk_sub_l w) (tk_acc w γ)).
  - exact (acc_widen _ _ _ _ _ _ (tk_sub_r w) (qacc_self tk_g0 tk_kn tk_mdecl 1 w γ 0 [tRel 2; tRel 1] eq_refl)).
Qed.

Lemma tk_hfs w j idecl k cdecl i d X pv bs :
  nth_error tk_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> (fun _ _ => TrueS) w pv -> #|bs| = i ->
  (forall b, In b bs -> b ∈ 𝕍 1) -> AC.TSp 1 X ->
  Qop tk_g0 tk_kn tk_mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi _ _ _ hX.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|[|[|i]]]]; cbn in hi; [| | | |destruct i; discriminate]; injection hi as <-.
  - refine (transpS (fun s => s ∈ 𝕍 1) (sym (Qop_free tk_g0 tk_kn tk_mdecl w X _ tk_lT eq_refl)) _).
    exact (list_fib_small _ (block_base_ok _ _ _ (genv_of_ok [])) _ _ [] (ZFuniv_hierarchy 0)).
  - refine (transpS (fun s => s ∈ 𝕍 1) (sym (Qop_free tk_g0 tk_kn tk_mdecl w X _ (tSort Sort.type0) eq_refl)) _).
    exact (ZFuniv_hierarchy 0).
  - unfold Qop, vass. cbn [decl_type]. unfold tk_fld. cbn [interp map]. unfold gV. cbn [g_ind].
    rewrite tk_ne. exact (ale_small_any w _ [_; _]).
  - exact (qself_small tk_g0 tk_kn tk_mdecl 1 w X _ 0 [tRel 2; tRel 1] hX eq_refl).
Qed.

Lemma tk_hbodies j idecl : nth_error tk_mdecl.(ind_bodies) j = Some idecl -> qbody_ok tk_kn tk_mdecl idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

(** T3 (go/no-go for O2): [ctor_mono] for the knot, from the
    [All_local_env] copy's [ccomp] and [qnested_ctor_mono]. *)
Theorem tk_hmono : ctor_mono tk_g0 tk_kn tk_mdecl.
Proof.
  exact (qnested_ctor_mono tk_g0 tk_kn tk_mdecl (fun _ _ => TrueS) (fun _ => 1) tk_Ab tk_hAb tk_B tk_G tk_hacc tk_hfs
           tk_hbodies tk_hg0 (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ h => h)
           (fun _ _ => mkAndS (fun h => h) (fun h => h)) eq_refl eq_refl (fun _ _ _ _ _ => ttS)).
Qed.

(** ** Run 252: tests of [qacc_famN] and its instances *)
Section QaccNTests.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation)
  (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2).

(** Arity 1: [qacc_fam] is the instance [pk := hd ∅], [unpk c := [c]]. *)
Lemma qacc_fam_of_N q (cc : ccomp n (g0.(g_ind) ic uc w) (mkfam #|l1| q)) na sA sB D Bt b A2 B2 g2 :
  Sort.is_propositional sB = false -> no_ind_occ kn D = true -> interp g0 w γ D ≡ nth q idx ∅ ->
  (forall d, AC.AccR n (fun X => Qop g0 kn mdecl w X (scons d γ) b) A2 (B2 d) (g2 d)) ->
  (forall d X, AC.TSp n X -> Qop g0 kn mdecl w X (scons d γ) b ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ tLambda na sA sB D Bt b :: l2))) (cc_A cc ⨯ A2)
    (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hs hD eD ha hm.
  refine (qacc_famN g0 kn mdecl n w ic uc hic l1 l2 hl1 hl2 γ (fun idx => [nth q idx ∅]) [nth q idx ∅] eq_refl
            (hd ∅) (fun c => [c]) _ cc [(na, sA, sB, D, Bt)] b A2 B2 g2 _ _ ha _).
  - intros [|a [|]] hl; cbn in hl; try discriminate. reflexivity.
  - constructor; [exact (conj hs hD)|constructor].
  - exact (mkAndS eD (fun _ => ttS)).
  - exact hm.
Qed.

(** Arity 3 (the [ctx_inst]/[All2i] shape): a block under three lambdas in
    the family argument of a container whose [ccomp] is at
    [mkfamN p Ds enc] with [Ds idx = [E1; E2; E3]]. *)
Lemma qacc_fam3 (Ds : list ZFSet -> list ZFSet) E1 E2 E3 (hDs : Ds idx = [E1; E2; E3])
    (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamN #|l1| Ds enc))
    na1 sA1 sB1 D1 Bt1 na2 sA2 sB2 D2 Bt2 na3 sA3 sB3 D3 Bt3 b A2 B2 g2 :
  Sort.is_propositional sB1 = false -> Sort.is_propositional sB2 = false -> Sort.is_propositional sB3 = false ->
  no_ind_occ kn D1 = true -> no_ind_occ kn D2 = true -> no_ind_occ kn D3 = true ->
  interp g0 w γ D1 ≡ E1 -> (forall a, interp g0 w (scons a γ) D2 ≡ E2) ->
  (forall a a', interp g0 w (scons a' (scons a γ)) D3 ≡ E3) ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (dec 3 c) γ) b) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> Qop g0 kn mdecl w X (pushs (dec 3 c) γ) b ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ
      (tInd ic uc (l1 ++ tLambda na1 sA1 sB1 D1 Bt1 (tLambda na2 sA2 sB2 D2 Bt2 (tLambda na3 sA3 sB3 D3 Bt3 b)) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hs1 hs2 hs3 hD1 hD2 hD3 e1 e2 e3 ha hm.
  refine (qacc_famN g0 kn mdecl n w ic uc hic l1 l2 hl1 hl2 γ Ds [E1; E2; E3] hDs enc (dec 3) _ cc
            [(na1, sA1, sB1, D1, Bt1); (na2, sA2, sB2, D2, Bt2); (na3, sA3, sB3, D3, Bt3)] b A2 B2 g2 _ _ ha hm).
  - intros l hl. cbn in hl. rewrite <- hl. exact (dec_enc l).
  - repeat constructor; assumption.
  - exact (mkAndS e1 (fun a => mkAndS (e2 a) (fun a' => mkAndS (e3 a a') (fun _ => ttS)))).
Qed.


(** B2 on a small copy of [lift_typing typing Σ]: a constant [lt] whose value
    is [lam Dc Hc], applied to the eta-expanded three-argument family of the
    block. *)
Lemma qacc_lt3 (Ds : list ZFSet -> list ZFSet) E1 E2 E3 (hDs : Ds idx = [E1; E2; E3]) Dc Hc
    (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamC #|l1| Hc Ds enc)) lt ult nat sAt sBt At Bt
    na1 sA1 sB1 D1 Bt1 na2 sA2 sB2 D2 Bt2 na3 sA3 sB3 D3 Bt3 b A2 B2 g2 :
  Sort.is_propositional sBt = false -> g0.(g_const) lt ult w ≡ lam Dc Hc ->
  Sort.is_propositional sB1 = false -> Sort.is_propositional sB2 = false -> Sort.is_propositional sB3 = false ->
  no_ind_occ kn D1 = true -> no_ind_occ kn D2 = true -> no_ind_occ kn D3 = true ->
  interp g0 w γ D1 ≡ E1 -> (forall a, interp g0 w (scons a γ) D2 ≡ E2) ->
  (forall a a', interp g0 w (scons a' (scons a γ)) D3 ≡ E3) ->
  (forall X, AC.TSp n X -> lamN [E1; E2; E3] (fun l => Qop g0 kn mdecl w X (pushs (dec 3 (enc l)) γ) b) ∈ Dc) ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (dec 3 c) γ) b) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> Qop g0 kn mdecl w X (pushs (dec 3 c) γ) b ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ
      (tInd ic uc (l1 ++ tApp nat sAt sBt At Bt (tConst lt ult)
         (tLambda na1 sA1 sB1 D1 Bt1 (tLambda na2 sA2 sB2 D2 Bt2 (tLambda na3 sA3 sB3 D3 Bt3 b))) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hst eC hs1 hs2 hs3 hD1 hD2 hD3 e1 e2 e3 hDc ha hm.
  refine (qacc_famC g0 kn mdecl n w ic uc hic l1 l2 hl1 hl2 γ Ds [E1; E2; E3] hDs enc (dec 3) _ Dc Hc cc
            lt ult nat sAt sBt At Bt
            [(na1, sA1, sB1, D1, Bt1); (na2, sA2, sB2, D2, Bt2); (na3, sA3, sB3, D3, Bt3)] b A2 B2 g2
            hst eC hDc _ _ ha hm).
  - intros l hl. cbn in hl. rewrite <- hl. exact (dec_enc l).
  - repeat constructor; assumption.
  - exact (mkAndS e1 (fun a => mkAndS (e2 a) (fun a' => mkAndS (e3 a a') (fun _ => ttS)))).
Qed.

(** B3: a case on a variable bound to a constructor value, one branch. *)
Lemma qacc_case_var ci (p : predicate term) br e A2 B2 g2 :
  Sort.is_propositional p.(psort) = false -> forallb (no_ind_occ kn) p.(pparams) = true ->
  γ 0 ≡ ⟨ tag 0 ; e ⟩ ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X
      (ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) 0 p.(puinst) w
         (map (interp g0 w γ) p.(pparams)) (γ 0)) γ) br.(bbody)) A2 B2 g2 ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tCase ci p (tRel 0) [br])) A2 B2 g2.
Proof.
  intros hs hps e0 ha. exact (qacc_case g0 kn mdecl n w γ ci p (tRel 0) [br] 0 br e A2 B2 g2 hs eq_refl hps eq_refl e0 ha).
Qed.
End QaccNTests.

End ModelFamTests.
