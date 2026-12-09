(* Distributed under the terms of the MIT license. *)
(** * Interpretation under a renaming of inductive names (generic mutual layer)

    Run 220: moved here from [Nested/ModelGenericBlockRealization.v]
    (the reference-wise renaming predicate [ind_occ_ok] and the part of the
    submodule [GR] that does not mention nested blocks).  The submodule is
    named [GRen]; [ModelGenericBlockRealization.GR] includes it, so the
    names [GR.genv_rename], [GR.interp_rename_on], ... are unchanged. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelGenericBlocks.


(** ** Reference-wise renaming (decision (a))

    [ind_occ_ok p t] holds when every inductive reference of [t] (in
    [tInd], [tConstruct], [tCase] and [tProj], at the positions inspected
    by [no_ind_occ]) satisfies [p]. *)
Fixpoint ind_occ_ok (p : inductive -> bool) (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => true
  | tUp _ _ A => ind_occ_ok p A
  | tUpA _ _ f => ind_occ_ok p f
  | tEvar ev args => forallb (ind_occ_ok p) args
  | tProd _ _ _ A B => ind_occ_ok p A && ind_occ_ok p B
  | tLambda _ _ _ A _ t => ind_occ_ok p A && ind_occ_ok p t
  | tLetIn _ _ b B t _ => ind_occ_ok p b && ind_occ_ok p B && ind_occ_ok p t
  | tApp _ _ _ _ _ u v => ind_occ_ok p u && ind_occ_ok p v
  | tNat ind _ => p ind
  | tStr n _ e => p n.(sn_string) && p n.(sn_list) && p n.(sn_char)
      && p (mkInd n.(sn_nat) 0) && ind_occ_ok p e
  | tInd ind _ args => p ind && forallb (ind_occ_ok p) args
  | tConstruct ind _ _ args => p ind && forallb (ind_occ_ok p) args
  | tCase ci pr c brs =>
      p ci.(ci_ind)
      && forallb (ind_occ_ok p) pr.(pparams) && forallb (ind_occ_ok p) pr.(pindices)
      && ind_occ_ok p pr.(preturn)
      && ind_occ_ok p c && forallb (fun b => ind_occ_ok p b.(bbody)) brs
  | tProj pj _ _ _ c => p pj.(proj_ind) && ind_occ_ok p c
  | tFix mfix _ => forallb (test_def (ind_occ_ok p) (ind_occ_ok p)) mfix
  | tCoFix mfix _ => forallb (test_def (ind_occ_ok p) (ind_occ_ok p)) mfix
  | tPrim prm => test_prim (ind_occ_ok p) prm
  end.

Lemma ind_occ_ok_impl (p q : inductive -> bool) t : (forall i, p i -> q i) -> ind_occ_ok p t -> ind_occ_ok q t.
Proof.
  intros hpq. induction t using term_forall_list_ind; cbn; intros h; rtoProp; try solve_all.
  all: try (repeat split; solve_all; fail).
  all: try (unfold test_def in *; cbn in *; rtoProp; intuition eauto; fail).
  all: try (match goal with pr : PCUICPrimitive.prim_val _ |- _ => destruct pr as [? []]; cbn in *; rtoProp; solve_all end).
Qed.

Lemma ind_occ_ok_and (p q : inductive -> bool) t :
  ind_occ_ok p t -> ind_occ_ok q t -> ind_occ_ok (fun i => p i && q i) t.
Proof.
  induction t using term_forall_list_ind; cbn; intros h1 h2; rtoProp; try solve_all.
  all: try (repeat split; solve_all; fail).
  all: try (unfold test_def in *; cbn in *; rtoProp; intuition eauto; fail).
  all: try (match goal with pr : PCUICPrimitive.prim_val _ |- _ => destruct pr as [? []]; cbn in *; rtoProp; solve_all end).
Qed.

Lemma no_ind_occ_ok x t : no_ind_occ x t -> ind_occ_ok (fun i => negb (x == i.(inductive_mind))) t.
Proof.
  induction t using term_forall_list_ind; cbn; intros h; rtoProp; try solve_all.
  all: try (repeat split; solve_all; fail).
  all: try (unfold test_def in *; cbn in *; rtoProp; intuition eauto; fail).
  all: try (match goal with pr : PCUICPrimitive.prim_val _ |- _ => destruct pr as [? []]; cbn in *; rtoProp; solve_all end).
Qed.

Module ModelGenvRename (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGenericBlocks.ModelGenericBlocks Z C.
Import L.
Set Default Goal Selector "!".

Module GRen.

(** ** Interpretation under a renaming of inductive names (B3b)

    [g] reads every inductive name [ind] as [g'] reads its image under [f];
    then a term is interpreted by [g] as its renaming by [g']. *)
Definition genv_rename (f : kername -> kername) (g g' : genv) : SProp :=
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) (nested_map_inductive f ind) u v args) ∧
  (forall ind k u v args, g.(g_ctor) ind k u v args ≡ g'.(g_ctor) (nested_map_inductive f ind) k u v args) ∧
  (forall ind k u v pv cv, g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) (nested_map_inductive f ind) k u v pv cv).

Lemma interp_rename_box f g g' v t : genv_rename f g g' ->
  ModelSets.Box (forall γ, interp g v γ t ≡ interp g' v γ (nested_map_names f t)).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn in *; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - now apply hc.
  - refine (trans (hi i u v _) (fequal (g_ind g' _ u v) _)).
    rw map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. now apply h.
  - refine (trans (hk i n u v _) (fequal (g_ctor g' _ n u v) _)).
    rw map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_sel (interp g' v γ (nested_map_names f t))
              (mapi (fun k br => interp g' v (ctx_env #|br.(bcontext)|
                (g'.(g_branch) (nested_map_inductive f ind.(ci_ind)) k p.(puinst) v
                   (map (interp g' v γ) (map (nested_map_names f) p.(pparams)))
                   (interp g' v γ (nested_map_names f t))) γ) br.(bbody))
                (map (fun b => {| bcontext := map (map_decl (nested_map_names f)) b.(bcontext);
                                  bbody := nested_map_names f b.(bbody) |}) l))).
    assert (epv : map (interp g v γ) (pparams p) ≡ map (interp g' v γ) (map (nested_map_names f) p.(pparams))).
    { rw map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. now apply h. }
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ epv (IHt γ)) _).
    unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS. solve_all.
    match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end.
    constructor. intros j. cbn.
    refine (trans (h _) _). apply interp_ext. intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
    exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _)).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - rw length_map. apply fix_val_ext.
    + rw map_map. apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. exact (h γ).
    + rw map_map. apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor.
      intros vals. exact (h _).
 - (* tUp: lifts are semantically the identity *)
    destruct IHt as [IHt]. exact (IHt γ).
 - (* tUpA: an arity lift is its body *)
    destruct IHt2 as [IHt2]. exact (IHt2 γ).
  - apply interp_native_ext; intros; apply hk.
  - (* string literal *) destruct IHt as [IHt]. first [exact (IHt γ) | exact (IHt γ ltac:(assumption)) | exact (IHt γ ht) | (rtoProp; exact (IHt γ ltac:(assumption))) | (cbn in *; rtoProp; exact (IHt γ ltac:(assumption))) | eapply IHt; eassumption].
Qed.

Lemma interp_rename f g g' v γ t : genv_rename f g g' ->
  interp g v γ t ≡ interp g' v γ (nested_map_names f t).
Proof. intros hg. destruct (interp_rename_box f g g' v t hg) as [h]. exact (h γ). Qed.

(** [g] reads every reference satisfying [p] as [g'] reads its renaming. *)
Definition genv_rename_on (p : inductive -> bool) (f : kername -> kername) (g g' : genv) : SProp :=
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, p ind ->
     g.(g_ind) ind u v args ≡ g'.(g_ind) (nested_map_inductive f ind) u v args) ∧
  (forall ind k u v args, p ind ->
     g.(g_ctor) ind k u v args ≡ g'.(g_ctor) (nested_map_inductive f ind) k u v args) ∧
  (forall ind k u v pv cv, p ind ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) (nested_map_inductive f ind) k u v pv cv).

Lemma interp_rename_on_box p f g g' v t : genv_rename_on p f g g' ->
  ModelSets.Box (forall γ, ind_occ_ok p t -> interp g v γ t ≡ interp g' v γ (nested_map_names f t)).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ hno;
    destruct hg as [hc [hi [hk hb]]]; cbn in *; rtoProp; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ ltac:(assumption)) (IHt4 γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (hi i u v _ ltac:(assumption)) (fequal (g_ind g' _ u v) _)).
    rw map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. intros; now apply h.
  - refine (trans (hk i n u v _ ltac:(assumption)) (fequal (g_ctor g' _ n u v) _)).
    rw map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. intros; now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p0 l (map (interp g v γ) (pparams p0)) (interp g v γ t) ≡
            case_sel (interp g' v γ (nested_map_names f t))
              (mapi (fun k br => interp g' v (ctx_env #|br.(bcontext)|
                (g'.(g_branch) (nested_map_inductive f ind.(ci_ind)) k p0.(puinst) v
                   (map (interp g' v γ) (map (nested_map_names f) p0.(pparams)))
                   (interp g' v γ (nested_map_names f t))) γ) br.(bbody))
                (map (fun b => {| bcontext := map (map_decl (nested_map_names f)) b.(bcontext);
                                  bbody := nested_map_names f b.(bbody) |}) l))).
    assert (epv : map (interp g v γ) (pparams p0) ≡ map (interp g' v γ) (map (nested_map_names f) p0.(pparams))).
    { rw map_map. apply map_eqS. solve_all. match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end. constructor. intros; now apply h. }
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ epv (IHt γ ltac:(assumption))) _).
    unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS. solve_all.
    match goal with hb' : ModelSets.Box _ |- _ => destruct hb' as [h] end.
    constructor. intros j. cbn.
    refine (trans (h _ ltac:(assumption)) _). apply interp_ext. intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
    exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ hno. rw length_map. apply fix_val_ext.
    + rw map_map. apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      unfold test_def in hd; rtoProp. exact (h γ ltac:(assumption)).
    + rw map_map. apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. unfold test_def in hd; rtoProp. exact (h _ ltac:(assumption)).
 - (* tUp: lifts are semantically the identity *)
    destruct IHt as [IHt]. exact (IHt γ ltac:(assumption)).
 - (* tUpA: an arity lift is its body *)
    destruct IHt2 as [IHt2]. exact (IHt2 γ ltac:(assumption)).
  - apply interp_native_ext; intros; now apply hk.
  - (* string literal *) destruct IHt as [IHt]. first [exact (IHt γ) | exact (IHt γ ltac:(assumption)) | exact (IHt γ ht) | (rtoProp; exact (IHt γ ltac:(assumption))) | (cbn in *; rtoProp; exact (IHt γ ltac:(assumption))) | eapply IHt; eassumption].
Qed.

Lemma interp_rename_on p f g g' v γ t : genv_rename_on p f g g' -> ind_occ_ok p t ->
  interp g v γ t ≡ interp g' v γ (nested_map_names f t).
Proof. intros hg hno. destruct (interp_rename_on_box p f g g' v t hg) as [h]. exact (h γ hno). Qed.

(** The same, when [g] and [g'] are only related off one name [x] that the
    term does not mention (a corollary). *)
Definition genv_rename_off (x : kername) (f : kername -> kername) (g g' : genv) : SProp :=
  genv_rename_on (fun ind => negb (x == ind.(inductive_mind))) f g g'.

Lemma interp_rename_off_box x f g g' v t : genv_rename_off x f g g' ->
  ModelSets.Box (forall γ, no_ind_occ x t -> interp g v γ t ≡ interp g' v γ (nested_map_names f t)).
Proof.
  intros hg. destruct (interp_rename_on_box _ f g g' v t hg) as [h].
  constructor. intros γ hno. exact (h γ (no_ind_occ_ok x t hno)).
Qed.

Lemma interp_rename_off x f g g' v γ t : genv_rename_off x f g g' -> no_ind_occ x t ->
  interp g v γ t ≡ interp g' v γ (nested_map_names f t).
Proof. intros hg hno. destruct (interp_rename_off_box x f g g' v t hg) as [h]. exact (h γ hno). Qed.

End GRen.
End ModelGenvRename.
