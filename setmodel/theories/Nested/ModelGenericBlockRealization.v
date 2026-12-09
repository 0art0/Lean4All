(* Distributed under the terms of the MIT license. *)
(** * M6 (B3a): block realization over an arbitrary realized interpretation

    [ModelNestedBlockRealization.v] (Sections [Block] and [Transport]) and
    [ModelNestedSupportedCorr.v] (Section [Correspondence]) prove that a
    block shape is the least fixed point of its constructor algebra, and that
    a compiled copy denotes the container read at the occurrence arguments,
    for the canonical interpretation [genv_of] of an [env_model].  This file
    restates them, copied and generalised as in B1, for any interpretation
    [g] with [realized_env_model Σ g]: [block_env]/[block_field]/
    [block_fields]/[block_operator]/[block_original] take [g] instead of
    [Σ], and the model facts are the [rm_*] fields.  The parameter-fit
    lemmas of [ModelNestedMvpParsFit.v] ([mvp_target_arg_small],
    [mvp_container_pars_fit], [mvp_copy_pars_fit]) are generalised the same
    way; [mvp_copy_pars_fit] also no longer requires the compilation
    environment to be the declarations of [Σ].

    Everything lives in the submodule [GR]; the originals are unchanged. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICInductiveRenaming.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint NestedFiniteTarget SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedContainerRealization ModelNestedBlockRealization.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpTarget NestedMvpCtorTyping ModelRealizedEnvironment ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.ModelRealizedEnvironment.ModelNestedMvpParsFit MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.ModelNestedStep.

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

Definition kn_bounded (kn : kername) (nb : nat) (ind : inductive) : bool :=
  negb (ind.(inductive_mind) == kn) || (ind.(inductive_ind) <? nb).

Definition src_ind_ok (kn tg : kername) (nb : nat) (ind : inductive) : bool :=
  negb (tg == ind.(inductive_mind)) && kn_bounded kn nb ind.

(** The source-term condition: no reference to [tg], references to [kn] in
    range. *)
Definition src_occb (kn tg : kername) (nb : nat) (t : term) : bool :=
  no_ind_occ tg t && ind_occ_ok (kn_bounded kn nb) t.

Lemma src_occb_ok kn tg nb t : src_occb kn tg nb t -> ind_occ_ok (src_ind_ok kn tg nb) t.
Proof. move=> /andP [h1 h2]. exact (ind_occ_ok_and _ _ t (no_ind_occ_ok tg t h1) h2). Qed.

(** Run 144: the spine fold over an abstract per-argument check [ak]; the
    gate fold [mvp_beta_argsb] is the instance at [mvp_beta_argb]. *)
Fixpoint beta_argsg (ak : (sort × term) × term -> sort -> term -> bool)
  (l : term) (args : list ((sort × term) × term)) {struct args} : bool :=
  match args with
  | [] => true
  | a :: args =>
    match l with
    | tLambda _ _ sB' A' _ body => ak a sB' A' && beta_argsg ak body args
    | _ => false
    end
  end.

Module ModelGenericBlockRealization (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedIndexedRealization.ModelNestedIndexedRealization Z C.
Import L.
Set Default Goal Selector "!".

Module GR.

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

(** The source block [kn] (with [nb] bodies), read by [nested_step], is the
    target block [tg] read by [block_step] after renaming [kn] to [tg], on
    every reference that is not to [tg] (which source terms do not
    mention) and, when to [kn], is in range. *)
Definition rename_to (kn tg : kername) (k : kername) : kername := if k == kn then tg else k.

Lemma nested_step_rename_on (g : genv) kn tg mt nb :
  genv_rename_on (src_ind_ok kn tg nb) (rename_to kn tg) (nested_step g kn tg mt nb) (block_step g tg mt).
Proof.
  split; [intros; reflexivity|].
  split; [|split]; intros [m i]; intros *;
    rw /src_ind_ok /kn_bounded /nested_step /block_step /ind_of /ctor_of /branch_of /nested_map_inductive /rename_to /=;
    repeat first [ match goal with |- context [?a == ?b] => destruct (eqb_spec a b) end
                 | match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b) end ];
    cbn; intros; first [reflexivity | discriminate | congruence].
Qed.

Lemma mvp_rename_to kn tg : mvp_rename kn tg = rename_to kn tg.
Proof. reflexivity. Qed.

(** Fixed source fields are read by [nested_step] as their compiled
    renaming is read by [block_step]. *)
Lemma nested_step_interp_renamed (g : genv) kn tg mt nb v γ t : src_occb kn tg nb t ->
  interp (nested_step g kn tg mt nb) v γ t ≡ interp (block_step g tg mt) v γ (nested_map_names (mvp_rename kn tg) t).
Proof.
  intros hno. rw mvp_rename_to.
  exact (interp_rename_on _ _ _ _ v γ t (nested_step_rename_on g kn tg mt nb) (src_occb_ok _ _ _ _ hno)).
Qed.

(** Completed informative families of a realized model are small. *)
Lemma realized_completed_family_small {cf : checker_flags} Σ (g : genv) (modeled : realized_env_model Σ g)
 φ ind md body u v args :
 declared_inductive Σ ind md body -> ind_informative body ->
 Sort.is_propositional body.(ind_sort) = false ->
 consistent_instance_ext (Σ,φ) md.(ind_universes) u ->
 satisfies v (global_ext_constraints (Σ,φ)) ->
 satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ,md.(ind_universes))) ->
 pars_fit g md (subst_instance_valuation u v) args ->
 g.(g_ind) ind u v args ∈ 𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros declared informative relevant instance valid valid_sub fit.
 destruct (rm_ind _ _ modeled φ ind md body u v args declared informative instance valid fit) as [same].
 apply (transpS (fun A => A ∈ _) (sym same)).
 destruct fit as [enough parameters].
 destruct (Nat.leb_spec md.(ind_npars) #|args|) as [long|short]; [|destruct enough].
 have count : #|firstn md.(ind_npars) args| = context_assumptions md.(ind_params).
 { rw length_firstn -(ic_npars _ _ _ (rm_closed _ _ modeled ind md body declared)). lia. }
 unfold ind_sem. apply setComp_sorting. unfold ind_carrier. rw relevant.
 apply union_list_in_univ. apply all_in_mapi_rec. intros k cd found. cbn.
 destruct (rm_small _ _ modeled ind md body k cd _ _ declared found valid_sub relevant count parameters) as [small].
 pose proof (tset_in_univ _ _ _ _ _ small) as carrier_small.
 apply repl_in_univ; [exact carrier_small|]. intros e member.
 apply setMkPair_sorting; [apply tag_in_univ|]. exact (ZFuniv_trans _ _ _ member carrier_small).
Qed.

(** ** Semantics of a block shape over [g] *)

Definition block_env (g : genv) md u v (As : list ZFSet) (q : nat) : nat -> ZFSet :=
 fun i => if i <? q then ∅ else penv g (subst_instance_valuation u v) md As (i - q).
Definition block_field (g : genv) kn md sel u v As
 (P : nested_pred (nat * ZFSet)) (q : nat) (t : term) (a : ZFSet) : SProp :=
 match classify_field kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) q t with
 | fk_rec b => P (b,a)
 | fk_pi _ s1 s2 X b =>
   a ∈ interp g (subst_instance_valuation u v) (block_env g md u v As q) X ⇒
       𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2)) ∧
   (∀ d ∈ interp g (subst_instance_valuation u v) (block_env g md u v As q) X,
     P (b, setAppArr (interp g (subst_instance_valuation u v) (block_env g md u v As q) X)
          (𝕍 (lvl (subst_instance_valuation u v) (Sort.sort_of_product s1 s2))) a d))
 | fk_fixed => a ∈ interp g (subst_instance_valuation u v) (block_env g md u v As q) t
 end.
Fixpoint block_fields (g : genv) kn md sel u v As P q
 (T : context) (values : list ZFSet) : SProp :=
 match T, values with
 | [], [] => TrueS
 | d :: T, a :: values => block_field g kn md sel u v As P q d.(decl_type) a ∧ block_fields g kn md sel u v As P (S q) T values
 | _, _ => FalseS
 end.
Definition block_operator (g : genv) kn md sel u v As
 (P : nested_pred (nat * ZFSet)) (bx : nat * ZFSet) : SProp :=
 if sel bx.1 then
   match nth_error md.(ind_bodies) bx.1 with
   | None => FalseS
   | Some body => exS nat (fun k => match nth_error body.(ind_ctors) k with
     | None => FalseS
     | Some cd => exS (list ZFSet) (fun values =>
        block_fields g kn md sel u v As P 0 (List.rev cd.(cstr_args)) values ∧ bx.2 ≡ ⟨tag k;enc values⟩)
     end)
   end
 else FalseS.
Definition block_original (g : genv) kn b u v As :=
 g.(g_ind) (mkInd kn b) u v As.

Lemma block_fields_mono (g : genv) kn md sel u v As P Q : nested_le P Q ->
 forall q T values, block_fields g kn md sel u v As P q T values -> block_fields g kn md sel u v As Q q T values.
Proof.
 intros grow q T. induction T as [|d T IH] in q |- *; intros [|a values]; cbn; try (intro h; exact h).
 intros [h rest]. split; [|exact (IH _ _ rest)].
 unfold block_field in *. destruct (classify_field _ _ _ _ _ _).
 - exact (grow _ h).
 - destruct h as [harr hall]. split; [exact harr|]. intros e he. exact (grow _ (hall e he)).
 - exact h.
Qed.
Lemma block_operator_mono (g : genv) kn md sel u v As : nested_mono (block_operator g kn md sel u v As).
Proof.
 intros P Q grow [b x] step. unfold block_operator in *; cbn in *.
 destruct (sel b); [|exact step]. destruct (nth_error md.(ind_bodies) b) as [body|]; [|exact step].
 destruct step as [k step]. exists k. destruct (nth_error body.(ind_ctors) k) as [cd|]; [|exact step].
 destruct step as [values [fit code]]. exists values. split; [|exact code].
 exact (block_fields_mono g kn md sel u v As P Q grow _ _ _ fit).
Qed.
Lemma block_fields_length (g : genv) kn md sel u v As P q T values :
 block_fields g kn md sel u v As P q T values -> #|values| ≡ #|T|.
Proof.
 induction T as [|d T IH] in q,values |- *; destruct values as [|a values]; cbn; intro h.
 - exact (eqS_refl _).
 - destruct h.
 - destruct h.
 - destruct h as [_ rest]. exact (fequal S (IH _ _ rest)).
Qed.
Lemma block_fields_upgrade (g : genv) kn md sel u v As P Q T : forall q values,
 block_fields g kn md sel u v As P q T values ->
 (forall q' d a, nth_error T q' = Some d -> nth_error values q' = Some a ->
   block_field g kn md sel u v As P (q + q') d.(decl_type) a -> block_field g kn md sel u v As Q (q + q') d.(decl_type) a) ->
 block_fields g kn md sel u v As Q q T values.
Proof.
 induction T as [|d T IH]; intros q [|a values]; cbn; try (intros h _; exact h).
 intros [h rest] upgrade. split.
 - have u0 := upgrade 0 d a eq_refl eq_refl. rw Nat.add_0_r in u0. exact (u0 h).
 - apply (IH (S q) values rest). intros q' d' a' found value.
   have h' := upgrade (S q') d' a' found value. rw -plus_n_Sm in h'. exact h'.
Qed.


Section Block.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md sel (shape : block_shape kn md sel)
 (declared : declared_minductive Σ kn md)
 φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
 v (valid : satisfies v (global_ext_constraints (Σ,φ))).
Let n := md.(ind_npars).
Let w := subst_instance_valuation u v.
Let ui : Instance.t := abstract_instance md.(ind_universes).
Let members As (bx : nat * ZFSet) := bx.2 ∈ block_original g kn bx.1 u v As.

Lemma block_instance_stable ind l : g.(g_ind) ind ui w l ≡ g.(g_ind) ind u v l.
Proof. exact (abstract_ind_stable g ind _ u v l (rm_ok _ _ modeled) (consistent_instance_length instance)). Qed.

Lemma block_penv As : #|As| = n -> forall p, p < n -> penv g w md As (n - S p) ≡ nth p As ∅.
Proof.
 intros length p bound. unfold penv,ptel.
 have count := bs_count _ _ _ shape. fold n in count.
 refine (trans (tenv_assumption_context g w md.(ind_params) junk As
   (bs_parameters _ _ _ shape) ltac:(lia) (n - S p) ltac:(lia)) _).
 rw rev_nth; [lia|]. now replace (#|As| - S (n - S p)) with p by lia.
Qed.
Lemma block_args_interp E As q : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 map (interp g w E) (container_args n q) ≡ As.
Proof.
 intros length shift. unfold container_args. rw map_map. cbn.
 rw -length. apply map_seq_nth. rw length. intros p bound.
 exact (trans (shift (n - S p)) (block_penv As length p bound)).
Qed.
Lemma block_env_interp E As q t : (forall i, E (q + i) ≡ penv g w md As i) ->
 noccur_between 0 q t = true -> interp g w E t ≡ interp g w (block_env g md u v As q) t.
Proof.
 intros shift fresh. apply (interp_noccur g w t (fun i => i <? q)).
 - intros k hk. apply Nat.ltb_lt in hk. exact (noccur_between_sub t 0 q k 1 fresh ltac:(lia) ltac:(lia)).
 - intros i hi. apply Nat.ltb_ge in hi. unfold block_env. rw (proj2 (Nat.ltb_ge i q) hi).
   have s := shift (i - q). replace (q + (i - q)) with i in s by lia. exact s.
Qed.
Lemma block_rec_interp E As q b : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 g.(g_ind) (mkInd kn b) ui w (map (interp g w E) (container_args n q)) ≡ block_original g kn b u v As.
Proof.
 intros length shift.
 refine (trans (fequal (fun l => g.(g_ind) (mkInd kn b) ui w l) (block_args_interp E As q length shift)) _).
 apply block_instance_stable.
Qed.
Lemma block_field_interp E As q t a : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 noccur_between 0 q t = true ->
 a ∈ interp g w E t ↔ block_field g kn md sel u v As (members As) q t a.
Proof.
 intros length shift fresh. unfold block_field. fold n. fold ui.
 destruct (classify_field kn sel ui n q t) as [b|na s1 s2 X b|] eqn:kind.
 - destruct (classify_rec_spec _ _ _ _ _ _ _ kind) as [-> _]. cbn [interp].
   have e := block_rec_interp E As q b length shift.
   split; intro h; [exact (transpS (fun X => a ∈ X) e h)|exact (transpS (fun X => a ∈ X) (sym e) h)].
 - destruct (classify_pi_spec _ _ _ _ _ _ _ _ _ _ _ kind) as [-> [prop _]].
   cbn in fresh. apply andb_prop in fresh. destruct fresh as [freshX _]. cbn [interp]. rw prop.
   set (D := interp g w (block_env g md u v As q) X).
   set (m := lvl w (Sort.sort_of_product s1 s2)).
   assert (e : setPi m (interp g w E X) (fun a' => interp g w (scons a' E) (tInd (mkInd kn b) ui (container_args n (S q))))
     ≡ setPi m D (fun _ => block_original g kn b u v As)).
   { refine (trans (fequal (fun Y => setPi m Y (fun a' => interp g w (scons a' E) (tInd (mkInd kn b) ui (container_args n (S q)))))
       (block_env_interp E As q X shift freshX)) _).
     apply setPi_cong. intros a' _. cbn [interp]. apply (block_rec_interp (scons a' E) As (S q) b length). intro i. exact (shift i). }
   split; intro h.
   + have h' := transpS (fun Z => a ∈ Z) e h. unfold setPi in h'. apply ZFincomp in h'. destruct h' as [harr hall].
     split; [exact harr|]. intros d hd. exact (hall d hd).
   + apply (transpS (fun Z => a ∈ Z) (sym e)). destruct h as [harr hall]. unfold setPi. apply ZFincomp.
     split; [exact harr|]. exact hall.
 - have e := block_env_interp E As q t shift fresh.
   split; intro h; [exact (transpS (fun X => a ∈ X) e h)|exact (transpS (fun X => a ∈ X) (sym e) h)].
Qed.
Lemma block_tsat As T : #|As| = n -> forall q γ values, (forall i, γ (q + i) ≡ penv g w md As i) ->
 nondep_fields q T = true ->
 (#|values| ≡ #|T| ∧ tsat g w T γ values) ↔ block_fields g kn md sel u v As (members As) q T values.
Proof.
 intro length. induction T as [|d T IH]; intros q γ values shift nd.
 - destruct values as [|a values].
   + split; intros _; [exact ttS|split; [exact (eqS_refl _)|exact ttS]].
   + split; [intros [size _]; destruct (eqS_S_0 _ size)|intro h; destruct h].
 - destruct d as [na [body|] ty s]; cbn in nd |- *; [discriminate|].
   apply andb_true_iff in nd as [fresh rest].
   destruct values as [|a values].
   + split; [intros [size _]; destruct (eqS_S_0 _ (sym size))|intro h; destruct h].
   + have field := block_field_interp γ As q ty a length shift fresh.
     have tail := IH (S q) (scons a γ) values (fun i => shift i) rest.
     split.
     * intros [size [inside fit]]. split; [exact (fstS field inside)|].
       exact (fstS tail (mkAndS (fequal Nat.pred size) fit)).
     * intros [hf ht]. destruct (sndS tail ht) as [size fit]. split; [exact (fequal S size)|].
       split; [exact (sndS field hf)|exact fit].
Qed.
Lemma block_lookup b body k cd : sel b = true -> nth_error md.(ind_bodies) b = Some body ->
 nth_error body.(ind_ctors) k = Some cd ->
 (Sort.is_propositional body.(ind_sort) = false) /\ cd.(cstr_indices) = [] /\
 nondep_fields 0 (List.rev cd.(cstr_args)) = true.
Proof.
 intros selected bfound cfound. destruct (bs_bodies _ _ _ shape b body bfound) as [informative ctors].
 exact (conj informative (ctors k cd cfound selected)).
Qed.
Lemma block_fits As b body k cd values indices : #|As| = n -> sel b = true ->
 nth_error md.(ind_bodies) b = Some body -> nth_error body.(ind_ctors) k = Some cd ->
 ctor_fits g w md body As indices k values ↔
 (block_fields g kn md sel u v As (members As) 0 (List.rev cd.(cstr_args)) values ∧ (nil : list ZFSet) ≡ indices).
Proof.
 intros length selected bfound cfound.
 destruct (block_lookup b body k cd selected bfound cfound) as [_ [results nd]].
 unfold ctor_fits. rw cfound. unfold ctel,cindices. rw results. cbn [map].
 rw -context_assumptions_rev (nondep_assumptions _ _ nd).
 have tsat_eq := block_tsat As (List.rev cd.(cstr_args)) length 0 (penv g w md As) values (fun i => eqS_refl _) nd.
 split.
 - intros [size [fit result]]. split; [|exact result]. exact (fstS tsat_eq (mkAndS size fit)).
 - intros [fit result]. destruct (sndS tsat_eq fit) as [size tfit].
   split; [exact size|]. split; [exact tfit|exact result].
Qed.
Lemma block_closed As : #|As| = n -> pars_fit g md w As ->
 forall bx, block_operator g kn md sel u v As (members As) bx -> members As bx.
Proof.
 intros length parameters [b x] step. unfold block_operator in step; cbn in step |- *.
 destruct (sel b) eqn:selected; [|destruct step].
 destruct (nth_error md.(ind_bodies) b) as [body|] eqn:bfound; [|destruct step].
 destruct step as [k step]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:cfound; [|destruct step].
 destruct step as [values [fit code]].
 destruct (block_lookup b body k cd selected bfound cfound) as [informative _].
 assert (inform : ind_informative body).
 { left. intro empty. rw empty nth_error_nil in cfound. discriminate. }
 assert (body_found : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact bfound]).
 destruct (rm_ind _ _ modeled φ (mkInd kn b) md body u v As body_found inform instance valid parameters) as [same].
 unfold block_original. apply (transpS (fun X => x ∈ X) (sym same)).
 assert (value : x ≡ ctor_sem md body k u v (As ++ values)).
 { unfold ctor_sem,ctor_val. fold n. rw skipn_all_app_eq; [lia|]. rw informative. exact code. }
 apply (transpS (fun x => x ∈ ind_sem g md body u v As) (sym value)).
 have intro := ind_sem_intro g md body k u v As [] values ltac:(lia)
   (sndS (block_fits As b body k cd values [] length selected bfound cfound) (mkAndS fit (eqS_refl _))).
 rw app_nil_r in intro. exact intro.
Qed.

Let least_pred (j : nat) (args : list ZFSet) (x : ZFSet) : SProp :=
 sel j = true -> nested_lfp (block_operator g kn md sel u v args) (j,x).

Lemma block_recursion As j idecl k cd values : #|As| = n ->
 nth_error md.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cd -> sel j = true ->
 block_fields g kn md sel u v As (members As) 0 (List.rev cd.(cstr_args)) values ->
 rec_ih g kn u v w least_pred cd (tenv g w (ctel cd) (penv g w md As) values) ->
 block_fields g kn md sel u v As (nested_lfp (block_operator g kn md sel u v As)) 0 (List.rev cd.(cstr_args)) values.
Proof.
 intros length bfound cfound selected fields ih.
 destruct (block_lookup j idecl k cd selected bfound cfound) as [_ [_ nd]].
 have size := block_fields_length _ _ _ _ _ _ _ _ _ _ _ fields.
 apply (block_fields_upgrade _ _ _ _ _ _ _ _ _ _ 0 values fields).
 intros q' d a found value field. cbn [Nat.add] in field |- *.
 destruct (nondep_nth 0 _ nd q' d found) as [dbody dfresh]. cbn [Nat.add] in dfresh.
 set (T := List.rev cd.(cstr_args)) in *.
 assert (bound : q' < #|T|) by (apply nth_error_Some; rw found; discriminate).
 set (pos := #|T| - S q').
 assert (lookup : nth_error cd.(cstr_args) pos = Some d).
 { have e := nth_error_rev T q' bound. unfold T in e at 2. rw List.rev_involutive in e.
   rw -e. exact found. }
 pose (E := tenv g w (ctel cd) (penv g w md As) values).
 assert (value_eq : E pos ≡ a).
 { exact (tenv_assumptions_nth g w T (nondep_bodies _ _ nd) (penv g w md As) values q' a value bound). }
 assert (shiftE : forall i, (fun i => E (S pos + i)) (q' + i) ≡ penv g w md As i).
 { intro i. cbn beta.
   unfold E. replace (S pos + (q' + i)) with (#|ctel cd| + i) by (unfold pos; change (ctel cd) with T; lia).
   exact (tenv_shift g w _ _ values i). }
 unfold block_field in field |- *. fold n in field |- *. fold ui in field |- *.
 destruct (classify_field kn sel ui n q' d.(decl_type)) as [b|na s1 s2 X b|] eqn:kind; [| |exact field].
 - destruct (classify_rec_spec _ _ _ _ _ _ _ kind) as [dtype selb].
   have args_eq := block_args_interp (fun i => E (S pos + i)) As q' length shiftE.
   apply (transpS (fun x => nested_lfp (block_operator g kn md sel u v As) (b,x)) value_eq).
   apply (transpS (fun l => nested_lfp (block_operator g kn md sel u v l) (b,E pos)) args_eq).
   destruct d as [na bd ty s]. cbn in dbody, dtype. subst bd ty.
   refine (ih pos (vass na s (tInd (mkInd kn b) ui (container_args n q')))
     [] (mkInd kn b) ui (container_args n q') sProp lookup eq_refl eq_refl eq_refl ∅ empty_in_oneS _ selb).
   change (E pos ∈ g.(g_ind) (mkInd kn b) u v (map (interp g w (fun i => E (S pos + i))) (container_args n q'))).
   apply (transpS (fun l => E pos ∈ g.(g_ind) (mkInd kn b) u v l) (sym args_eq)).
   exact (transpS (fun a => a ∈ block_original g kn b u v As) (sym value_eq) field).
 - destruct (classify_pi_spec _ _ _ _ _ _ _ _ _ _ _ kind) as [dtype [prop selb]].
   rw dtype in dfresh. cbn in dfresh. apply andb_prop in dfresh. destruct dfresh as [freshX _].
   destruct field as [harr hall]. split; [exact harr|]. intros dd hd.
   set (γ := fun i => E (S pos + i)).
   have dom := block_env_interp γ As q' X shiftE freshX.
   set (D := interp g w (block_env g md u v As q') X) in *.
   set (m := lvl w (Sort.sort_of_product s1 s2)) in *.
   assert (he : ⟨ dd ; ∅ ⟩ ∈ dsetp g w 1 d.(decl_type) γ).
   { rw dtype. apply (pair_in_dsetp g w 0 na s1 s2 X _ γ dd ∅).
     - exact (transpS (fun Z => dd ∈ Z) (sym dom) hd).
     - exact empty_in_oneS. }
   assert (decomp : PCUICFixShape.FixShape.decompose_prods d.(decl_type) sProp =
     ([vass na s1 X], tInd (mkInd kn b) ui (container_args n (S q')), s2)) by (rw dtype; reflexivity).
   have ihv := ih pos d [vass na s1 X] (mkInd kn b) ui (container_args n (S q')) s2 lookup dbody decomp eq_refl
     ⟨ dd ; ∅ ⟩ he.
   rw dtype in ihv. cbn [uncn tenvn List.length] in ihv.
   have args_eq := block_args_interp (scons (pfst ⟨ dd ; ∅ ⟩) γ) As (S q') length (fun i => shiftE i).
   assert (app_eq : app (E pos) (pfst ⟨ dd ; ∅ ⟩) ≡ setAppArr D (𝕍 m) a dd).
   { exact (trans (fequal2 app value_eq (pfst_pair dd ∅)) (app_graph D (𝕍 m) a dd harr hd)). }
   apply (transpS (fun y => nested_lfp (block_operator g kn md sel u v As) (b,y)) app_eq).
   apply (transpS (fun l => nested_lfp (block_operator g kn md sel u v l) (b, app (E pos) (pfst ⟨ dd ; ∅ ⟩))) args_eq).
   refine (ihv _ selb).
   apply (transpS (fun l => app (E pos) (pfst ⟨ dd ; ∅ ⟩) ∈ g.(g_ind) (mkInd kn b) u v l) (sym args_eq)).
   apply (transpS (fun y => y ∈ block_original g kn b u v As) (sym app_eq)). exact (hall dd hd).
Qed.

Theorem block_least As b x : sel b = true -> x ∈ block_original g kn b u v As ->
 nested_lfp (block_operator g kn md sel u v As) (b,x).
Proof.
 assert (step : rec_step g kn md u v least_pred).
 { intros j idecl k cd pv iv values bfound cfound count parameters fit ih selected.
   destruct (fstS (block_fits pv j idecl k cd values iv count selected bfound cfound) fit) as [fields_fit result].
   destruct (block_lookup j idecl k cd selected bfound cfound) as [informative _].
   apply (transpS (fun iv => nested_lfp (block_operator g kn md sel u v (pv ++ iv)) (j, ctor_val idecl k values)) result).
   rw app_nil_r. apply (nested_lfp_closed _ (block_operator_mono g kn md sel u v pv)).
   unfold block_operator; cbn. rw selected bfound. exists k. rw cfound. exists values. split.
   - exact (block_recursion pv j idecl k cd values count bfound cfound selected fields_fit ih).
   - unfold ctor_val. rw informative. reflexivity. }
 intros selected member.
 destruct (rm_rec _ _ modeled φ kn md u v least_pred declared valid (consistent_instance_length instance) step b As x member) as [result].
 exact (result selected).
Qed.

(** A selected body at fitting parameters is the least fixed point of its
    constructor algebra, at any universe instance. *)
Theorem block_fixed_point As b x : #|As| = n -> pars_fit g md w As -> sel b = true ->
 x ∈ block_original g kn b u v As ↔ nested_lfp (block_operator g kn md sel u v As) (b,x).
Proof.
 intros length parameters selected. split; [exact (block_least As b x selected)|].
 intro least. exact (least (members As) (block_closed As length parameters)).
Qed.

(** Smallness at the declared sort (any informative sort, not only [Type0]). *)
Theorem block_family_small {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes)) As b body : nth_error md.(ind_bodies) b = Some body ->
 ind_informative body -> Sort.is_propositional body.(ind_sort) = false -> pars_fit g md w As ->
 block_original g kn b u v As ∈ 𝕍 (lvl w body.(ind_sort)).
Proof.
 intros bfound inform informative parameters.
 assert (body_found : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact bfound]).
 apply (realized_completed_family_small Σ g modeled φ (mkInd kn b) md body u v As
   body_found inform informative instance valid); [|exact parameters].
 exact (instance_valuation_satisfies Σ Σ0 φ md.(ind_universes) u v wellformed heq0
   (rm_udecl _ _ modeled kn md declared) instance valid).
Qed.
(** Every selected body is small, informative or not: a body without
    constructors is empty. *)
Theorem block_family_small_selected {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes)) As b body :
 nth_error md.(ind_bodies) b = Some body -> pars_fit g md w As ->
 block_original g kn b u v As ∈ 𝕍 (lvl w body.(ind_sort)).
Proof.
 intros bfound parameters.
 destruct (bs_bodies _ _ _ shape b body bfound) as [informative _].
 destruct body.(ind_ctors) as [|c cs] eqn:ctors.
 - assert (body_found : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact bfound]).
   assert (empty : block_original g kn b u v As ≡ ∅).
   { apply ZFext; intros x member.
     - destruct (rm_noctors _ _ modeled (mkInd kn b) md body u v As x body_found ctors member) as [f]. destruct f.
     - destruct (ZFinempty _ member). }
   apply (transpS (fun X => X ∈ _) (sym empty)). apply empty_in_univ.
 - apply (block_family_small wellformed heq0 As b body bfound); [|exact informative|exact parameters].
   left. rw ctors. discriminate.
Qed.
End Block.


(** ** Transport between two block shapes *)

Section Transport.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md selc (shc : block_shape kn md selc) (declared_c : declared_minductive Σ kn md)
 kt mt selt (sht : block_shape kt mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) md.(ind_universes) uc)
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (copies : list nat) (As Bs : list ZFSet).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.

Definition copy_rel b j : SProp :=
 match nth_error copies b with Some j' => if Nat.eqb j j' then TrueS else FalseS | None => FalseS end.
Lemma copy_rel_elim b j (Q : SProp) : copy_rel b j -> (nth_error copies b = Some j -> Q) -> Q.
Proof.
 unfold copy_rel. destruct (nth_error copies b) as [j'|]; [|intros []].
 destruct (Nat.eqb_spec j j'); [subst; intros _ h; exact (h eq_refl)|intros []].
Qed.
(** Field correspondence at depth [q]: recursive fields go to recursive
    fields along [copies]; functions from a closed domain into a recursive
    occurrence go to functions from the same domain (same level) into the
    copy; every other field has the same fixed semantics. *)
Definition field_corr q (tc tt : term) : SProp :=
 match classify_field kn selc (abstract_instance md.(ind_universes)) md.(ind_npars) q tc,
       classify_field kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q tt with
 | fk_rec b, fk_rec j => copy_rel b j
 | fk_pi _ s1 s2 X b, fk_pi _ s1' s2' X' j =>
   copy_rel b j ∧ (lvl wc (Sort.sort_of_product s1 s2) ≡ lvl wt (Sort.sort_of_product s1' s2')) ∧
   interp g wc (block_env g md uc v As q) X ≡ interp g wt (block_env g mt ut v Bs q) X'
 | fk_fixed, fk_fixed => interp g wc (block_env g md uc v As q) tc ≡ interp g wt (block_env g mt ut v Bs q) tt
 | _, _ => FalseS
 end.
Fixpoint fields_corr q (Tc Tt : context) : SProp :=
 match Tc, Tt with
 | [], [] => TrueS
 | c :: Tc, t :: Tt => field_corr q c.(decl_type) t.(decl_type) ∧ fields_corr (S q) Tc Tt
 | _, _ => FalseS
 end.
Fixpoint ctors_corr (Cc Ct : list constructor_body) : SProp :=
 match Cc, Ct with
 | [], [] => TrueS
 | c :: Cc, t :: Ct => fields_corr 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) ∧ ctors_corr Cc Ct
 | _, _ => FalseS
 end.
(** The correspondence certificate between a container block and its copy. *)
Definition blocks_corr : SProp := forall b j, nth_error copies b = Some j ->
 if selc b && selt j then
   match nth_error md.(ind_bodies) b, nth_error mt.(ind_bodies) j with
   | Some bc, Some bt => ctors_corr bc.(ind_ctors) bt.(ind_ctors)
   | _, _ => FalseS
   end
 else FalseS.

Lemma ctors_corr_left Cc Ct k cc : ctors_corr Cc Ct -> nth_error Cc k = Some cc ->
 match nth_error Ct k with
 | Some ct => fields_corr 0 (List.rev cc.(cstr_args)) (List.rev ct.(cstr_args))
 | None => FalseS end.
Proof.
 induction Cc as [|c Cc IH] in Ct,k |- *; intros h found; [destruct k; discriminate|].
 destruct Ct as [|t Ct]; [destruct h|]. destruct h as [hf hr]. destruct k as [|k]; cbn in found |- *.
 - inversion found; subst cc. exact hf.
 - exact (IH Ct k hr found).
Qed.
Lemma ctors_corr_right Cc Ct k ct : ctors_corr Cc Ct -> nth_error Ct k = Some ct ->
 match nth_error Cc k with
 | Some cc => fields_corr 0 (List.rev cc.(cstr_args)) (List.rev ct.(cstr_args))
 | None => FalseS end.
Proof.
 induction Ct as [|t Ct IH] in Cc,k |- *; intros h found; [destruct k; discriminate|].
 destruct Cc as [|c Cc]; [destruct h|]. destruct h as [hf hr]. destruct k as [|k]; cbn in found |- *.
 - inversion found; subst ct. exact hf.
 - exact (IH Cc k hr found).
Qed.
Lemma fields_transport_fwd (Pc Pt : nested_pred (nat * ZFSet)) :
 (forall b a, Pc (b,a) -> forall j, nth_error copies b = Some j -> Pt (j,a)) ->
 forall Tc Tt q values, fields_corr q Tc Tt ->
 block_fields g kn md selc uc v As Pc q Tc values -> block_fields g kt mt selt ut v Bs Pt q Tt values.
Proof.
 intros step Tc. induction Tc as [|d Tc IH]; intros [|e Tt] q values corr fields.
 - exact fields.
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; [destruct fields|].
   destruct corr as [fc rest]. destruct fields as [ff fr]. split; [|exact (IH Tt (S q) values rest fr)].
   unfold field_corr, block_field in *.
   destruct (classify_field kn selc _ _ q _) as [b|na s1 s2 X b|];
     destruct (classify_field kt selt _ _ q _) as [j|na' s1' s2' X' j|]; try solve [destruct fc].
   + exact (copy_rel_elim b j _ fc (fun e => step b a ff j e)).
   + destruct fc as [cr [em eD]].
     exact (pi_field_transport (fun y => Pc (b,y)) (fun y => Pt (j,y)) a _ _ _ _ eD em
       (fun y hy => copy_rel_elim b j _ cr (fun e => step b y hy j e)) ff).
   + exact (transpS (fun X => a ∈ X) fc ff).
Qed.
Lemma fields_transport_bwd (Pc Pt : nested_pred (nat * ZFSet)) :
 (forall j a, Pt (j,a) -> forall b, nth_error copies b = Some j -> Pc (b,a)) ->
 forall Tc Tt q values, fields_corr q Tc Tt ->
 block_fields g kt mt selt ut v Bs Pt q Tt values -> block_fields g kn md selc uc v As Pc q Tc values.
Proof.
 intros step Tc. induction Tc as [|d Tc IH]; intros [|e Tt] q values corr fields.
 - exact fields.
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; [destruct fields|].
   destruct corr as [fc rest]. destruct fields as [ff fr]. split; [|exact (IH Tt (S q) values rest fr)].
   unfold field_corr, block_field in *.
   destruct (classify_field kn selc _ _ q _) as [b|na s1 s2 X b|];
     destruct (classify_field kt selt _ _ q _) as [j|na' s1' s2' X' j|]; try solve [destruct fc].
   + exact (copy_rel_elim b j _ fc (fun e => step j a ff b e)).
   + destruct fc as [cr [em eD]].
     exact (pi_field_transport (fun y => Pt (j,y)) (fun y => Pc (b,y)) a _ _ _ _ (sym eD) (sym em)
       (fun y hy => copy_rel_elim b j _ cr (fun e => step j y hy b e)) ff).
   + exact (transpS (fun X => a ∈ X) (sym fc) ff).
Qed.

Theorem block_transport_fwd : blocks_corr -> forall b x,
 nested_lfp (block_operator g kn md selc uc v As) (b,x) ->
 forall j, nth_error copies b = Some j -> nested_lfp (block_operator g kt mt selt ut v Bs) (j,x).
Proof.
 intros corr b x least.
 refine (least (fun bx => forall j, nth_error copies bx.1 = Some j ->
   nested_lfp (block_operator g kt mt selt ut v Bs) (j,bx.2)) _).
 intros [b' x'] step j e. unfold block_operator in step; cbn in step |- *.
 have c := corr b' j e. revert c.
 destruct (selc b') eqn:sb; [|destruct step]. destruct (selt j) eqn:st; cbn; intro c; [|destruct c].
 destruct (nth_error md.(ind_bodies) b') as [bc|] eqn:fb; [|destruct step].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct c].
 destruct step as [k step]. destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; [|destruct step].
 destruct step as [values [fields code]].
 have c' := ctors_corr_left _ _ k cc c fk. revert c'.
 destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
 apply (nested_lfp_closed _ (block_operator_mono g kt mt selt ut v Bs)).
 unfold block_operator; cbn. rw st ft. exists k. rw tk. exists values. split; [|exact code].
 refine (fields_transport_fwd _ _ _ _ _ 0 values c' fields). intros b0 a h j0 e0. exact (h j0 e0).
Qed.
Theorem block_transport_bwd : blocks_corr -> forall j x,
 nested_lfp (block_operator g kt mt selt ut v Bs) (j,x) ->
 forall b, nth_error copies b = Some j -> nested_lfp (block_operator g kn md selc uc v As) (b,x).
Proof.
 intros corr j x least.
 refine (least (fun jx => forall b, nth_error copies b = Some jx.1 ->
   nested_lfp (block_operator g kn md selc uc v As) (b,jx.2)) _).
 intros [j' x'] step b e. unfold block_operator in step; cbn in step |- *.
 have c := corr b j' e. revert c.
 destruct (selt j') eqn:st; [|destruct step]. destruct (selc b) eqn:sb; cbn; intro c; [|destruct c].
 destruct (nth_error mt.(ind_bodies) j') as [bt|] eqn:ft; [|destruct step].
 destruct (nth_error md.(ind_bodies) b) as [bc|] eqn:fb; [|destruct c].
 destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
 destruct step as [values [fields code]].
 have c' := ctors_corr_right _ _ k ct c tk. revert c'.
 destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; intro c'; [|destruct c'].
 apply (nested_lfp_closed _ (block_operator_mono g kn md selc uc v As)).
 unfold block_operator; cbn. rw sb fb. exists k. rw fk. exists values. split; [|exact code].
 refine (fields_transport_bwd _ _ _ _ _ 0 values c' fields). intros j0 a h b0 e0. exact (h b0 e0).
Qed.

(** Two corresponding block shapes have equal semantics along [copies], at
    any universe instances. *)
Theorem block_realization b j : blocks_corr ->
 #|As| = md.(ind_npars) -> pars_fit g md wc As ->
 #|Bs| = mt.(ind_npars) -> pars_fit g mt wt Bs ->
 nth_error copies b = Some j ->
 block_original g kt j ut v Bs ≡ block_original g kn b uc v As.
Proof.
 intros corr lc pc lt pt e. have c := corr b j e. revert c.
 destruct (selc b) eqn:sb; [|intros []]. destruct (selt j) eqn:st; intro c; [|destruct c].
 have fc := block_fixed_point Σ g modeled kn md selc shc declared_c φ uc instc v valid As b.
 have ft := block_fixed_point Σ g modeled kt mt selt sht declared_t φ ut instt v valid Bs j.
 apply ZFext; intros x member.
 - apply (sndS (fc x lc pc sb)).
   exact (block_transport_bwd corr j x (fstS (ft x lt pt st) member) b e).
 - apply (sndS (ft x lt pt st)).
   exact (block_transport_fwd corr b x (fstS (fc x lc pc sb) member) j e).
Qed.
End Transport.



Section Correspondence.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md selc (shc : block_shape kn md selc) (declared_c : declared_minductive Σ kn md)
 kt mt selt (sht : block_shape kt mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) md.(ind_universes) uc)
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (closed_uc : closedu_instance 0 uc)
 (copies : list nat) (args : list term) (As Bs : list ZFSet).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.

Lemma gr_closedu_instance_vagree : vagree (subst_instance_valuation uc wt) wc.
Proof.
 exact (vagree_closedu_instance uc ut v closed_uc).
Qed.

Lemma gr_closedu_instance_lvl s : lvl wt s@[uc] = lvl wc s.
Proof.
 unfold lvl. rw (subst_instance_sort_val uc s wt (subst_instance_valuation uc wt)) //.
 now rw (to_csort_agree _ _ s gr_closedu_instance_vagree).
Qed.

(** The container parameters are the occurrence arguments, read in the
    target's parameter environment. *)
Definition nested_copy_parameters : SProp :=
 forall i, i < md.(ind_npars) ->
   penv g wc md As i ≡ interp g wt (penv g wt mt Bs) (nth i (List.rev args) (tRel 0)).

Context (hlen : #|args| = md.(ind_npars)) (hpars : nested_copy_parameters).

(** Fixed fields: interpretation commutes with the parameter substitution. *)
Lemma nested_fixed_field_corr q tc : wfm (fun _ => true) (q + md.(ind_npars)) tc ->
 interp g wc (block_env g md uc v As q) tc ≡
 interp g wt (block_env g mt ut v Bs q) (subst (List.rev args) q tc@[uc]).
Proof.
 intros closed. apply sym. refine (trans (interp_subst g wt _ _ _ _) _).
 refine (trans (interp_subst_instance g wt uc tc _ (rm_ok _ _ modeled)) _).
 refine (trans (interp_agree g _ wc tc _ (rm_ok _ _ modeled) gr_closedu_instance_vagree) _).
 apply (interp_closed g wc (q + md.(ind_npars)) tc _ _ (fun _ => true) closed).
 intros n0 hn. unfold subst_env, block_env.
 destruct (Nat.ltb_spec n0 q) as [lt|ge]; [reflexivity|].
 destruct (Nat.ltb_spec (n0 - q) #|List.rev args|) as [lt2|ge2];
   [|rw List.length_rev hlen in ge2; lia].
 apply sym. refine (trans (hpars (n0 - q) ltac:(lia)) _).
 apply interp_ext. intros m. cbn.
 destruct (Nat.ltb_spec (q + m) q) as [bad|_]; [lia|]. now replace (q + m - q) with m by lia.
Qed.

Lemma nested_field_corr_of_cert q tc tt :
 nested_field_certb kn md selc kt mt selt copies args uc q tc tt = true ->
 field_corr g kn md selc kt mt selt v uc ut copies As Bs q tc tt.
Proof.
 unfold nested_field_certb, field_corr.
 destruct (classify_field kn selc _ _ q tc) as [b|na s1 s2 X b|];
   destruct (classify_field kt selt _ _ q tt) as [j|na' s1' s2' X' j|]; try discriminate.
 - destruct (eqb_spec (nth_error copies b) (Some j)) as [e|]; [|discriminate]. intros _.
   unfold copy_rel. rw e. now rw Nat.eqb_refl.
 - destruct (eqb_spec (nth_error copies b) (Some j)) as [e|]; [|discriminate].
   destruct (eqb_spec (subst_instance uc s1) s1') as [e1|]; [|discriminate].
   destruct (eqb_spec (subst_instance uc s2) s2') as [e2|]; [|discriminate].
   destruct (eqb_spec X' (subst (List.rev args) q (subst_instance uc X))) as [eX|]; [|rw andb_false_r; discriminate].
   cbn. rw andb_true_r. intro closed.
   subst s1' s2' X'. split; [|split].
   + unfold copy_rel. rw e. now rw Nat.eqb_refl.
   + rw -PCUICUnivSubst.product_subst_instance gr_closedu_instance_lvl. reflexivity.
   + exact (nested_fixed_field_corr q X closed).
 - destruct (eqb_spec tt (subst (List.rev args) q (subst_instance uc tc))) as [e|]; [|rw andb_false_r; discriminate].
   rw andb_true_r. intro closed. subst tt. exact (nested_fixed_field_corr q tc closed).
Qed.

Lemma nested_fields_corr_of_cert Tc Tt q :
 nested_fields_certb kn md selc kt mt selt copies args uc q Tc Tt = true ->
 fields_corr g kn md selc kt mt selt v uc ut copies As Bs q Tc Tt.
Proof.
 induction Tc as [|c Tc IH] in Tt, q |- *; destruct Tt as [|t Tt]; cbn; try discriminate; [intros; exact ttS|].
 destruct (nested_field_certb kn md selc kt mt selt copies args uc q _ _) eqn:hf; [|discriminate]. cbn. intro hr.
 split; [exact (nested_field_corr_of_cert _ _ _ hf)|exact (IH Tt (S q) hr)].
Qed.

Lemma nested_ctors_corr_of_cert Cc Ct :
 nested_ctors_certb kn md selc kt mt selt copies args uc Cc Ct = true ->
 ctors_corr g kn md selc kt mt selt v uc ut copies As Bs Cc Ct.
Proof.
 induction Cc as [|c Cc IH] in Ct |- *; destruct Ct as [|t Ct]; cbn; try discriminate; [intros; exact ttS|].
 destruct (nested_fields_certb kn md selc kt mt selt copies args uc 0 _ _) eqn:hf; [|discriminate]. cbn. intro hr.
 split; [exact (nested_fields_corr_of_cert _ _ _ hf)|exact (IH Ct hr)].
Qed.

(** The M5 certificate from the decidable specialization certificate. *)
Theorem nested_compiled_blocks_corr :
 nested_copy_certb kn md selc kt mt selt copies args uc = true ->
 blocks_corr g kn md selc kt mt selt v uc ut copies As Bs.
Proof.
 intros cert b j found.
 have hb := nested_copies_certb_nth kn md selc kt mt selt copies args uc 0 copies cert b j found.
 cbn in hb. unfold nested_body_certb in hb.
 destruct (selc b); [|discriminate]. destruct (selt j); [|discriminate]. cbn in hb |- *.
 destruct (nth_error md.(ind_bodies) b), (nth_error mt.(ind_bodies) j); try discriminate.
 exact (nested_ctors_corr_of_cert _ _ hb).
Qed.

(** Each copy of the compiled target denotes the original container read at
    the occurrence arguments. *)
Theorem nested_compiled_block_realization b j :
 nested_copy_certb kn md selc kt mt selt copies args uc = true ->
 #|As| = md.(ind_npars) -> pars_fit g md wc As ->
 #|Bs| = mt.(ind_npars) -> pars_fit g mt wt Bs ->
 nth_error copies b = Some j ->
 block_original g kt j ut v Bs ≡ block_original g kn b uc v As.
Proof.
 intros cert. exact (block_realization Σ g modeled kn md selc shc declared_c kt mt selt sht declared_t
   φ v valid uc instc ut instt copies As Bs b j (nested_compiled_blocks_corr cert)).
Qed.
End Correspondence.

(** Assumption parameters: the parameter values read off the occurrence
    arguments satisfy [nested_copy_parameters]. *)
Lemma nested_copy_parameters_of_args (g : genv) md mt uc u v
 (args : list term) (Bs : list ZFSet) :
 PCUICLiftSubst.assumption_context md.(ind_params) -> #|md.(ind_params)| = md.(ind_npars) -> #|args| = md.(ind_npars) ->
 nested_copy_parameters g md mt v uc u args
   (map (interp g (subst_instance_valuation u v)
     (penv g (subst_instance_valuation u v) mt Bs)) args) Bs.
Proof.
 intros ass count hlen i hi. unfold penv, ptel.
 have hl : #|map (interp g (subst_instance_valuation u v)
     (penv g (subst_instance_valuation u v) mt Bs)) args| = #|md.(ind_params)|
   by (rw length_map; lia).
 refine (trans (tenv_assumption_context _ _ _ _ _ ass hl i ltac:(lia)) _).
 rw -map_rev. rw (@nth_indep _ _ i ∅ (interp g (subst_instance_valuation u v)
     (penv g (subst_instance_valuation u v) mt Bs) (tRel 0)));
   [rw length_map List.length_rev; lia|].
 rw map_nth. reflexivity.
Qed.

(** ** Indexed copies (G5): correspondence from [nested_icopy_certb] *)

(** ** G6 (A): semantic β for recognised β-fields

    [mvp_beta] reduces a field [Π ȳ. (fun _ : A => I) x] to [Π ȳ. I{0 := x}].
    The two interpret to the same set as soon as [x] denotes an element of
    [A] (otherwise [app (lam A f) x] is not [f x]).  [mvp_beta_okb] makes
    that decidable: [A] is closed ([aok], instantiated with [wfm _ 0]) and
    [x] is either bound by one of the field's own products with domain
    syntactically [A], or accepted by [xok] (closed and typed against [A]). *)
Lemma mvp_wf_wfm k t : mvp_wf k t = true -> wfm (fun _ => true) k t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

Section Beta.
Context (g : genv) (v : valuation) (target : kername)
  (aok : term -> bool) (xok : term -> term -> bool)
  (haok : forall A, aok A = true -> wfm (fun _ => true) 0 A).
(** Run 44 (B'): the soundness of the oracle is a hypothesis of each lemma,
    at the environment of the redex for the application case
    ([interp_mvp_beta_leaf]) and at every environment for a field under
    products ([interp_mvp_beta]). *)

Lemma interp_closed0_mem A γ γ' a : wfm (fun _ => true) 0 A ->
  a ∈ interp g v γ A -> a ∈ interp g v γ' A.
Proof.
  intros hw m. refine (transpS (fun X => a ∈ X) _ m).
  exact (interp_closed g v 0 A γ γ' _ hw (fun n hn => match Nat.nlt_0_r n hn with end)).
Qed.

Lemma beta_arg_mem doms γ x A :
  (forall x A, xok x A = true -> interp g v γ x ∈ interp g v γ A) ->
  (forall i B, nth_error doms i = Some B -> aok B = true -> γ i ∈ interp g v γ B) ->
  aok A = true ->
  match x with
  | tRel i => (nth_error doms i == Some A) || xok x A
  | _ => xok x A
  end = true -> interp g v γ x ∈ interp g v γ A.
Proof.
  intros hxok hdom ha hx. destruct x; try exact (hxok _ _ hx).
  destruct (orb_prop _ _ hx) as [hn|hx']; [apply eqb_eq in hn; exact (hdom _ _ hn ha)|exact (hxok _ _ hx')].
Qed.

Definition beta_app (γ : nat -> ZFSet) (F : ZFSet) (a : (sort × term) × term) : ZFSet :=
  app F (interp g v γ a.2).

Definition beta_push (γ : nat -> ZFSet) (E : nat -> ZFSet) (a : (sort × term) × term) : nat -> ZFSet :=
  scons (interp g v γ a.2) E.

(** An application spine is the iterated application of its head, as soon as no
    application of the spine is at a propositional codomain. *)
Lemma interp_app_spine t : forall γ,
  forallb (fun a : (sort × term) × term => negb (Sort.is_propositional a.1.1)) (mvp_args t) = true ->
  interp g v γ t ≡ fold_left (beta_app γ) (mvp_args t) (interp g v γ (mvp_head t)).
Proof.
  induction t; intros γ hnp; try reflexivity.
  rw mvp_args_tApp in hnp. rw forallb_app in hnp. apply andb_prop in hnp as [hnp hp].
  cbn [forallb fst snd] in hp. rw andb_true_r in hp.
  rw mvp_args_tApp mvp_head_tApp fold_left_app. cbn [fold_left]. unfold beta_app at 1. cbn [snd].
  cbn [interp]. destruct (Sort.is_propositional _); [discriminate|].
  exact (fequal (fun X => app X (interp g v γ t4)) (IHt3 γ hnp)).
Qed.

Definition beta_argb_ak (doms : list term) (a : (sort × term) × term) (sB' : sort) (A' : term) : bool :=
  mvp_beta_argb aok xok doms a.1.1 sB' a.1.2 A' a.2.

Lemma beta_argsg_argsb doms args : forall l,
  mvp_beta_argsb aok xok doms l args = beta_argsg (beta_argb_ak doms) l args.
Proof. induction args as [|[[sB A] x] args IH]; intros l; [reflexivity|]. cbn. destruct l; try reflexivity. by rw IH. Qed.

Lemma beta_argb_ak_n doms a sB' A' : beta_argb_ak doms a sB' A' = true -> Sort.is_propositional a.1.1 = false.
Proof. destruct a as [[sB A] x]. unfold beta_argb_ak, mvp_beta_argb. cbn [fst snd]. by destruct (Sort.is_propositional sB). Qed.

Lemma beta_argb_ak_p doms a sB' A' : beta_argb_ak doms a sB' A' = true -> Sort.is_propositional sB' = false.
Proof.
  destruct a as [[sB A] x]. unfold beta_argb_ak, mvp_beta_argb. cbn [fst snd].
  destruct (Sort.is_propositional sB); [discriminate|]. by destruct (Sort.is_propositional sB').
Qed.

Lemma beta_argb_ak_m doms γ (hxok : forall x A, xok x A = true -> interp g v γ x ∈ interp g v γ A)
  (hdom : forall i B, nth_error doms i = Some B -> aok B = true -> γ i ∈ interp g v γ B) a sB' A' :
  beta_argb_ak doms a sB' A' = true -> forall E, interp g v γ a.2 ∈ interp g v E A'.
Proof.
  destruct a as [[sB A] x]. intros h1 E'. unfold beta_argb_ak, mvp_beta_argb in h1. cbn [fst snd] in h1 |- *.
  destruct (Sort.is_propositional sB); [discriminate|].
  destruct (Sort.is_propositional sB'); [discriminate|].
  cbn [negb andb] in h1. destruct (andb_prop _ _ h1) as [h1' hx]. destruct (andb_prop _ _ h1') as [eA ha].
  apply eqb_eq in eA. subst.
  exact (interp_closed0_mem _ γ E' _ (haok _ ha) (beta_arg_mem doms γ x _ hxok hdom ha hx)).
Qed.

Lemma beta_argsg_nonprop (ak : (sort × term) × term -> sort -> term -> bool)
  (hak : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional a.1.1 = false) args : forall l,
  beta_argsg ak l args = true ->
  forallb (fun a : (sort × term) × term => negb (Sort.is_propositional a.1.1)) args = true.
Proof.
  induction args as [|a args IH]; intros l h; [reflexivity|].
  cbn [beta_argsg] in h. destruct l; try discriminate.
  apply andb_prop in h as [h1 h2]. cbn [forallb]. rw (IH _ h2) andb_true_r (hak _ _ _ h1). reflexivity.
Qed.

Lemma beta_argsb_nonprop doms args : forall l,
  mvp_beta_argsb aok xok doms l args = true ->
  forallb (fun a : (sort × term) × term => negb (Sort.is_propositional a.1.1)) args = true.
Proof. intros l h. rw beta_argsg_argsb in h. exact (beta_argsg_nonprop _ (beta_argb_ak_n doms) args l h). Qed.

Lemma beta_fold_appg γ (ak : (sort × term) × term -> sort -> term -> bool)
  (hp : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional sB' = false)
  (hm : forall a sB' A', ak a sB' A' = true -> forall E, interp g v γ a.2 ∈ interp g v E A')
  args : forall l E b,
  mvp_lam_body #|args| l = Some b ->
  beta_argsg ak l args = true ->
  fold_left (beta_app γ) args (interp g v E l) ≡ interp g v (fold_left (beta_push γ) args E) b.
Proof.
  induction args as [|a args IH]; intros l E b hl h.
  - cbn in hl. injection hl as <-. reflexivity.
  - cbn [beta_argsg] in h. destruct l; try discriminate.
    apply andb_prop in h as [h1 h2]. cbn [length mvp_lam_body] in hl.
    have hp' := hp _ _ _ h1. have mx' := hm _ _ _ h1 E.
    cbn [fold_left]. unfold beta_app at 2. unfold beta_push at 2. cbn [interp]. rw hp'.
    refine (trans (fequal (fun F => fold_left (beta_app γ) args F)
      (app_lam _ (fun a => interp g v (scons a E) l3) _ mx')) _).
    exact (IH l3 _ b hl h2).
Qed.

Lemma beta_fold_app doms γ args (hxok : forall x A, xok x A = true -> interp g v γ x ∈ interp g v γ A) : forall l E b,
  (forall i B, nth_error doms i = Some B -> aok B = true -> γ i ∈ interp g v γ B) ->
  mvp_lam_body #|args| l = Some b ->
  mvp_beta_argsb aok xok doms l args = true ->
  fold_left (beta_app γ) args (interp g v E l) ≡ interp g v (fold_left (beta_push γ) args E) b.
Proof.
  intros l E b hdom hl h. rw beta_argsg_argsb in h.
  exact (beta_fold_appg γ _ (beta_argb_ak_p doms) (beta_argb_ak_m doms γ hxok hdom) args l E b hl h).
Qed.

Lemma beta_push_env γ args : forall E i,
  fold_left (beta_push γ) args E i ≡
  if i <? #|args| then interp g v γ (nth i (List.rev (map snd args)) (tRel 0)) else E (i - #|args|).
Proof.
  induction args as [|a args IH]; intros E i.
  - cbn. rw Nat.sub_0_r. reflexivity.
  - cbn [fold_left]. refine (trans (IH (beta_push γ E a) i) _). cbn [length map List.rev].
    destruct (Nat.ltb_spec i #|args|) as [hlt|hge].
    + rw (proj2 (Nat.ltb_lt i (S #|args|)) ltac:(lia)).
      rw (app_nth1 (List.rev (map snd args)) [a.2] (tRel 0) (n := i) ltac:(by len)). reflexivity.
    + destruct (Nat.ltb_spec i (S #|args|)) as [hlt'|hge'].
      * have -> : i = #|args| by lia.
        rw (app_nth2 (List.rev (map snd args)) [a.2] (tRel 0) (n := #|args|) ltac:(by len)).
        rw List.length_rev length_map Nat.sub_diag. reflexivity.
      * unfold beta_push. replace (i - #|args|) with (S (i - S #|args|)) by lia. reflexivity.
Qed.

(** E2 stage 3 (K1): outer lifts are transparent to the interpretation. *)
Lemma interp_strip_up E b : interp g v E (NestedMvpIContainer.mvp_strip_up b) = interp g v E b.
Proof. induction b; try reflexivity. exact IHb. Qed.

Lemma interp_mvp_beta_leafg t t' γ (ak : (sort × term) × term -> sort -> term -> bool)
  (hn : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional a.1.1 = false)
  (hp : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional sB' = false)
  (hm : forall a sB' A', ak a sB' A' = true -> forall E, interp g v γ a.2 ∈ interp g v E A') :
  match t with tApp _ _ _ _ _ _ _ => true | _ => false end = true ->
  mvp_beta target t = Some t' ->
  beta_argsg ak (mvp_head t) (mvp_args t) = true ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  destruct t; try discriminate. intros _ hb hok. cbn [mvp_beta] in hb.
    apply mvp_beta_leaf_inv in hb as (b0 & ind & u & pars & hl & hsb & _ & ->).
    refine (trans (interp_app_spine _ γ (beta_argsg_nonprop _ hn _ _ hok)) _).
    refine (trans (beta_fold_appg γ _ hp hm _ _ γ _ hl hok) _).
    rw -(interp_strip_up _ b0) hsb.
    apply sym. refine (trans (interp_subst g v _ 0 _ γ) _).
    apply interp_ext. intros i. apply sym. refine (trans (beta_push_env γ _ γ i) _).
    unfold subst_env, mvp_args_subst. cbn [Nat.ltb Nat.leb]. rw Nat.sub_0_r.
    rw List.length_rev length_map. reflexivity.
Qed.

Lemma interp_mvp_beta_leaf t t' doms γ :
  match t with tApp _ _ _ _ _ _ _ => true | _ => false end = true ->
  (forall x A, xok x A = true -> interp g v γ x ∈ interp g v γ A) ->
  mvp_beta target t = Some t' ->
  mvp_beta_okb aok xok doms t = true ->
  (forall i B, nth_error doms i = Some B -> aok B = true -> γ i ∈ interp g v γ B) ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  destruct t; try discriminate. intros _ hxok hb hok hdom. cbn [mvp_beta] in hb.
    have hb' := hb. apply mvp_beta_leaf_inv in hb' as (b0 & ind & u & pars & hl & hsb & _ & _).
    cbn [mvp_beta_okb] in hok. rw (mvp_beta_leaf_okb_inv _ _ _ _ _ _ _ _ hl hsb) in hok.
    refine (interp_mvp_beta_leafg (tApp na sA sB t1 t2 t3 t4) t' γ (beta_argb_ak doms) (beta_argb_ak_n doms) (beta_argb_ak_p doms)
      (beta_argb_ak_m doms γ hxok hdom) eq_refl hb _).
    rw -beta_argsg_argsb. exact hok.
Qed.

Lemma interp_mvp_beta (hxok : forall γ x A, xok x A = true -> interp g v γ x ∈ interp g v γ A) t : forall t' doms γ, mvp_beta target t = Some t' ->
  mvp_beta_okb aok xok doms t = true ->
  (forall i B, nth_error doms i = Some B -> aok B = true -> γ i ∈ interp g v γ B) ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  induction t; intros t' doms γ hb hok hdom; cbn [mvp_beta] in hb; try discriminate.
  - destruct (mvp_beta target t2) as [b|] eqn:e; cbn in hb; [|discriminate].
    injection hb as <-. cbn in hok |- *.
    assert (key : forall a, a ∈ interp g v γ t1 -> interp g v (scons a γ) t2 ≡ interp g v (scons a γ) b).
    { intros a ha. apply (IHt2 b (t1 :: doms) _ eq_refl hok). intros [|i] B hB hB'; cbn in hB.
      - injection hB as <-. exact (interp_closed0_mem _ _ _ _ (haok _ hB') ha).
      - exact (interp_closed0_mem _ _ _ _ (haok _ hB') (hdom i B hB hB')). }
    destruct (Sort.is_propositional _); [apply propPi_ext|apply setPi_ext]; try reflexivity; exact key.
  - clear IHt1 IHt2 IHt3 IHt4.
    exact (interp_mvp_beta_leaf (tApp na sA sB t1 t2 t3 t4) t' doms γ eq_refl (hxok γ) hb hok hdom).
Qed.
End Beta.

Section ICorrespondence.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md selc (shc : iblock_shape md selc) (declared_c : declared_minductive Σ kn md)
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) md.(ind_universes) uc)
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (closed_uc : closedu_instance 0 uc)
 (copies : list nat) (args : list term) (As Bs : list ZFSet).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.
Context (hlen : #|args| = md.(ind_npars)) (hpars : nested_copy_parameters g md mt v uc ut args As Bs).

Lemma icorr_lvl s : lvl wt s@[uc] = lvl wc s.
Proof.
 unfold lvl. rw (subst_instance_sort_val uc s wt (subst_instance_valuation uc wt)) //.
 now rw (to_csort_agree _ _ s (vagree_closedu_instance uc ut v closed_uc)).
Qed.

(** The two telescope environments at depth [q]: equal on the fields, the
    respective parameter environments above. *)
Definition ienv_rel q (Ec Et : nat -> ZFSet) : SProp :=
 (forall i, i < q -> Ec i ≡ Et i) ∧ ((forall i, Ec (q + i) ≡ penv g wc md As i) ∧
 (forall i, Et (q + i) ≡ penv g wt mt Bs i)).

Lemma ienv_rel_init : ienv_rel 0 (penv g wc md As) (penv g wt mt Bs).
Proof. split; [intros i hi; destruct (Nat.nlt_0_r _ hi)|split; intros i; reflexivity]. Qed.

Lemma ienv_rel_scons q Ec Et a : ienv_rel q Ec Et -> ienv_rel (S q) (scons a Ec) (scons a Et).
Proof.
 intros [h0 [h1 h2]]. split; [|split].
 - intros [|i] hi; cbn; [reflexivity|]. apply h0. lia.
 - intros i. exact (h1 i).
 - intros i. exact (h2 i).
Qed.

Lemma ifixed_corr q Ec Et tc : ienv_rel q Ec Et -> wfm (fun _ => true) (q + md.(ind_npars)) tc ->
 interp g wc Ec tc ≡ interp g wt Et (nested_spec_term args uc q tc).
Proof.
 intros [h0 [h1 h2]] closed. apply sym. unfold nested_spec_term.
 refine (trans (interp_subst g wt _ _ _ _) _).
 refine (trans (interp_subst_instance g wt uc tc _ (rm_ok _ _ modeled)) _).
 refine (trans (interp_agree g _ wc tc _ (rm_ok _ _ modeled) (vagree_closedu_instance uc ut v closed_uc)) _).
 apply (interp_closed g wc (q + md.(ind_npars)) tc _ _ (fun _ => true) closed).
 intros n0 hn. unfold subst_env.
 destruct (Nat.ltb_spec n0 q) as [lt|ge]; [exact (sym (h0 n0 lt))|].
 destruct (Nat.ltb_spec (n0 - q) #|List.rev args|) as [lt2|ge2];
   [|rw List.length_rev hlen in ge2; lia].
 apply sym. have e := h1 (n0 - q). replace (q + (n0 - q)) with n0 in e by lia.
 refine (trans e _). refine (trans (hpars (n0 - q) ltac:(lia)) _).
 apply interp_ext. intros m. exact (sym (h2 m)).
Qed.

Lemma iidx_corr q Ec Et ic it : ienv_rel q Ec Et -> nested_idx_certb md args uc q ic it = true ->
 map (interp g wc Ec) ic ≡ map (interp g wt Et) it.
Proof.
 intros rel. unfold nested_idx_certb. intros h. destruct (andb_prop _ _ h) as [hw he]. apply eqb_eq in he. subst it. clear h. rw map_map.
 induction ic as [|t ic IH]; cbn; [reflexivity|]. cbn in hw.
 exact (fequal2 cons (ifixed_corr q Ec Et t rel (proj1 (andb_prop _ _ hw))) (IH (proj2 (andb_prop _ _ hw)))).
Qed.

Lemma nested_ifield_corr_of_cert q Ec Et tc tt : ienv_rel q Ec Et ->
 nested_ifield_certb kn md selc kt mt selt copies args uc q tc tt = true ->
 ifield_corr g kn md selc kt mt selt v uc ut copies q Ec Et tc tt.
Proof.
 intros rel. unfold nested_ifield_certb, ifield_corr.
 destruct (classify_ifield kn selc _ _ q tc) as [b ic|na s1 s2 X b ic|];
   destruct (classify_ifield kt selt _ _ q tt) as [j it|na' s1' s2' X' j it|]; try discriminate.
 - intros h. destruct (andb_prop _ _ h) as [e hi]. apply eqb_eq in e. split; [unfold icopy_rel; rw e; now rw Nat.eqb_refl|].
   exact (iidx_corr q _ _ ic it rel hi).
 - intros h. destruct (andb_prop _ _ h) as [h' hi]. destruct (andb_prop _ _ h') as [h'' eX]. destruct (andb_prop _ _ h'') as [h3 hX].
   destruct (andb_prop _ _ h3) as [h4 e2]. destruct (andb_prop _ _ h4) as [e e1].
   apply eqb_eq in e, e1, e2, eX.
   subst s1' s2' X'. split; [|split; [|split]].
   + unfold icopy_rel. rw e. now rw Nat.eqb_refl.
   + rw -PCUICUnivSubst.product_subst_instance icorr_lvl. reflexivity.
   + exact (ifixed_corr q Ec Et X rel hX).
   + intros d. exact (iidx_corr (S q) _ _ ic it (ienv_rel_scons q Ec Et d rel) hi).
 - intros h. destruct (andb_prop _ _ h) as [hw he]. destruct (orb_prop _ _ he) as [he'|hb].
   + apply eqb_eq in he'. subst tt. exact (ifixed_corr q Ec Et tc rel hw).
   + destruct (andb_prop _ _ hb) as [hok hbeta]. apply eqb_eq in hbeta.
     refine (trans (ifixed_corr q Ec Et tc rel hw) _).
     refine (interp_mvp_beta g wt kt (mvp_wf 0) (fun _ _ => false) (fun _ h => mvp_wf_wfm 0 _ h)
       (fun _ _ _ h => match diff_false_true h with end) _ tt [] Et (eq_sym hbeta) hok _).
     intros [|i] B hB; discriminate.
Qed.

Lemma nested_ifields_corr_of_cert Tc Tt ic it : forall q Ec Et, ienv_rel q Ec Et ->
 nested_ifields_certb kn md selc kt mt selt copies args uc q Tc Tt ic it = true ->
 ifields_corr g kn md selc kt mt selt v uc ut copies q Tc Tt ic it Ec Et.
Proof.
 induction Tc as [|c Tc IH] in Tt |- *; destruct Tt as [|t Tt]; intros q Ec Et rel; cbn; try discriminate.
 - exact (iidx_corr q Ec Et ic it rel).
 - intros h. destruct (andb_prop _ _ h) as [hf hr]. split; [exact (nested_ifield_corr_of_cert q Ec Et _ _ rel hf)|].
   intros a. exact (IH Tt (S q) _ _ (ienv_rel_scons q Ec Et a rel) hr).
Qed.

Lemma nested_ictors_corr_of_cert Cc Ct :
 nested_ictors_certb kn md selc kt mt selt copies args uc Cc Ct = true ->
 ictors_corr g kn md selc kt mt selt v uc ut copies As Bs Cc Ct.
Proof.
 induction Cc as [|c Cc IH] in Ct |- *; destruct Ct as [|t Ct]; cbn; try discriminate; [intros; exact ttS|].
 intros h. destruct (andb_prop _ _ h) as [hf hr]. split; [|exact (IH Ct hr)].
 exact (nested_ifields_corr_of_cert _ _ _ _ 0 _ _ ienv_rel_init hf).
Qed.

(** The G5 certificate from the decidable indexed certificate. *)
Theorem nested_compiled_iblocks_corr :
 nested_icopy_certb kn md selc kt mt selt copies args uc = true ->
 iblocks_corr g kn md selc kt mt selt v uc ut copies As Bs.
Proof.
 intros cert b j found.
 have hb := nested_icopies_certb_nth kn md selc kt mt selt copies args uc 0 copies cert b j found.
 cbn in hb. unfold nested_ibody_certb in hb.
 destruct (selc b); [|discriminate]. destruct (selt j); [|discriminate]. cbn in hb |- *.
 destruct (nth_error md.(ind_bodies) b), (nth_error mt.(ind_bodies) j); try discriminate.
 exact (nested_ictors_corr_of_cert _ _ hb).
Qed.

(** Each indexed copy denotes the original container family, at every
    index values. *)
Theorem nested_compiled_iblock_realization b j Is :
 nested_icopy_certb kn md selc kt mt selt copies args uc = true ->
 #|As| = md.(ind_npars) -> pars_fit g md wc As ->
 #|Bs| = mt.(ind_npars) -> pars_fit g mt wt Bs ->
 nth_error copies b = Some j ->
 iblock_original g kt j ut v Bs Is ≡ iblock_original g kn b uc v As Is.
Proof.
 intros cert. exact (iblock_realization Σ g modeled kn md selc shc declared_c kt mt selt sht declared_t
   φ v valid uc instc ut instt copies As Bs b j Is (nested_compiled_iblocks_corr cert)).
Qed.
End ICorrespondence.

(** ** Parameter fit of the copy selection over [g] *)

Section ParsFit.
Context {cf : checker_flags} (Σ : global_env) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes)) (g : genv) (modeled : realized_env_model Σ g)
  kt mt psel (ishape : iblock_shape mt psel) (declared : declared_minductive Σ kt mt)
  φ u (instance : consistent_instance_ext (Σ,φ) mt.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ,φ))).
Let w := subst_instance_valuation u v.
Let shape := iblock_shape_block_shape_none kt mt psel ishape.

Lemma mvp_target_arg_small Bs j body : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  nth_error mt.(ind_bodies) j = Some body ->
  interp g w (penv g w mt Bs) (tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0))
    ∈ interp_sort w body.(ind_sort).
Proof.
  intros hl fit found.
  destruct (bs_bodies _ _ _ shape j body found) as [nonprop _].
  rw (interp_sort_relevant_lvl w _ nonprop).
  have small := block_family_small_selected Σ g modeled kt mt (fun _ => false) shape declared φ u instance v valid
    wellformed heq0 Bs j body found fit.
  refine (transpS (fun X => X ∈ _) _ small). cbn. unfold block_original.
  refine (trans (sym (abstract_ind_stable g _ mt.(ind_universes) u v Bs (rm_ok _ _ modeled) (consistent_instance_length instance))) _).
  refine (transpS (fun l => g_ind g _ _ w Bs ≡ g_ind g _ _ w l) (sym _) (eqS_refl _)).
  apply (block_args_interp g kt mt (fun _ => false) shape u v (penv g w mt Bs) Bs 0 hl). intros i. reflexivity.
Qed.

(** G7b-1: the target family [j] at arbitrary index arguments is a fiber of
    the same family, hence small at the body's sort as well. *)
Lemma mvp_itarget_arg_small Bs j body idx : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  nth_error mt.(ind_bodies) j = Some body ->
  interp g w (penv g w mt Bs) (tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0 ++ idx))
    ∈ interp_sort w body.(ind_sort).
Proof.
  intros hl fit found.
  destruct (bs_bodies _ _ _ shape j body found) as [nonprop _].
  rw (interp_sort_relevant_lvl w _ nonprop).
  set Is := map (interp g w (penv g w mt Bs)) idx.
  assert (fit' : pars_fit g mt w (Bs ++ Is)).
  { apply (pars_fit_intro g mt w Bs Is hl). destruct fit as [_ fit].
    rw firstn_all2 in fit; [lia|]. exact fit. }
  have small := block_family_small_selected Σ g modeled kt mt (fun _ => false) shape declared φ u instance v valid
    wellformed heq0 (Bs ++ Is) j body found fit'.
  refine (transpS (fun X => X ∈ _) _ small). cbn. unfold block_original.
  refine (trans (sym (abstract_ind_stable g _ mt.(ind_universes) u v (Bs ++ Is) (rm_ok _ _ modeled) (consistent_instance_length instance))) _).
  rw map_app.
  refine (transpS (fun l => g_ind g _ _ w (Bs ++ Is) ≡ g_ind g _ _ w (l ++ Is)) (sym _) (eqS_refl _)).
  apply (block_args_interp g kt mt (fun _ => false) shape u v (penv g w mt Bs) Bs 0 hl). intros i. reflexivity.
Qed.

Definition mvp_itarget_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  exists j body idx,
    a = tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0 ++ idx) /\
    nth_error mt.(ind_bodies) j = Some body /\
    subst_instance ui p.(decl_type) = tSort body.(ind_sort) /\ p.(decl_body) = None.

(** G6 (B1): a closed key argument, checked by [mvp_check] in [Σ], is typed
    there ([mvp_check_sound]); by soundness it denotes an element of the
    parameter type, independently of the environment and, being
    universe-closed, of the outer instance. *)
Definition mvp_lam_target_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  exists na na' sA j body A,
    a = tLambda na sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort))
          (tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 1)) /\
    nth_error mt.(ind_bodies) j = Some body /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort)) /\
    p.(decl_body) = None /\ closedu 0 A /\ mvp_univ_free A /\
    mvp_check (lookup_global Σ.(declarations)) mvp_mono_inst [] A (tSort sA).

Definition mvp_target_arg_g (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  mvp_target_arg kt mt ui a p \/ (p.(decl_body) = None /\ mvp_closed_arg_okb None Σ.(declarations) ui a p = true) \/
  mvp_lam_target_arg ui a p \/ mvp_itarget_arg ui a p.

Lemma mvp_closed_arg_mem ue (hue : mvp_ue_ok ue (global_ext_levels (Σ, φ))) ui a p γ γ' :
  mvp_closed_arg_okb ue Σ.(declarations) ui a p = true ->
  interp g w γ a ∈ interp g (subst_instance_valuation ui v) γ' p.(decl_type).
Proof.
  intros hok. destruct (andb_prop _ _ hok) as [hok1 hck]. destruct (andb_prop _ _ hok1) as [hok2 _].
  destruct (andb_prop _ _ hok2) as [hok3 _]. destruct (andb_prop _ _ hok3) as [hcu hfree].
  have ht : (Σ, φ) ;;; [] |- a : subst_instance ui p.(decl_type).
  { exact (mvp_check_sound _ _ (Σ, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] a _ hck localenv_nil (mvp_ufreeb_wf _ ue a hue hfree)). }
  destruct ((realized_sound_in Σ g φ Σ0 modeled wellformed heq0).1 [] a _ ht) as [hw hb].
  destruct hb as [hm _].
  have m := hm v γ' valid ttS.
  have m' := transpS (fun X => _ ∈ X) (interp_subst_instance g v ui _ γ' (rm_ok _ _ modeled)) m.
  refine (transpS (fun X => X ∈ _) _ m').
  refine (trans (interp_closed g v 0 a γ' γ _ hw (fun n hn => match Nat.nlt_0_r n hn with end)) _).
  have e := interp_subst_instance g v u a γ (rm_ok _ _ modeled).
  rw (PCUICUnivSubst.closedu_subst_instance u a hcu) in e. exact e.
Qed.

(** E2 stage 1b: the same membership from a typing derivation of the closed
    argument, whatever check produced it (used for closed key arguments with
    lifts, whose check is not [mvp_check]). *)
Lemma mvp_typed_arg_mem ui a (p : context_decl) γ γ' : closedu 0 a ->
  (Σ, φ) ;;; [] |- a : subst_instance ui p.(decl_type) ->
  interp g w γ a ∈ interp g (subst_instance_valuation ui v) γ' p.(decl_type).
Proof.
  intros hcu ht.
  destruct ((realized_sound_in Σ g φ Σ0 modeled wellformed heq0).1 [] a _ ht) as [hw hb].
  destruct hb as [hm _].
  have m := hm v γ' valid ttS.
  have m' := transpS (fun X => _ ∈ X) (interp_subst_instance g v ui _ γ' (rm_ok _ _ modeled)) m.
  refine (transpS (fun X => X ∈ _) _ m').
  refine (trans (interp_closed g v 0 a γ' γ _ hw (fun n hn => match Nat.nlt_0_r n hn with end)) _).
  have e := interp_subst_instance g v u a γ (rm_ok _ _ modeled).
  rw (PCUICUnivSubst.closedu_subst_instance u a hcu) in e. exact e.
Qed.

(** G6 (A): a lambda key argument [fun x : A => I_j pars] denotes the
    constant function [x ↦ I_j] over [A], an element of [Π x : A. Type_b]. *)
Lemma mvp_lam_arg_mem ui (cu : closedu_instance 0 ui) Bs a p γ : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  mvp_lam_target_arg ui a p ->
  interp g w (penv g w mt Bs) a ∈ interp g (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
  intros hl fit (na & na' & sA & j & body & A & -> & found & hty & _ & hcu & hfree & hck).
  refine (transpS (fun X => _ ∈ X) (interp_closedu_instance g ui u v γ _ (rm_ok _ _ modeled) cu) _).
  rw hty.
  have hsp : Sort.is_propositional (Sort.super body.(ind_sort)) = false by destruct (ind_sort body).
  cbn [interp]. rw hsp.
  have ht : (Σ, φ) ;;; [] |- A : tSort sA.
  { exact (mvp_check_sound _ _ (Σ, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] A _ hck localenv_nil (mvp_univ_free_wf _ A hfree)). }
  destruct ((realized_sound_in Σ g φ Σ0 modeled wellformed heq0).1 [] A _ ht) as [hw _].
  have eA := interp_closed g w 0 A (penv g w mt Bs) γ _ hw (fun n hn => match Nat.nlt_0_r n hn with end).
  refine (transpS (fun X => lam X _ ∈ setPi _ (interp g w γ A) _) (sym eA) _).
  apply lam_in_pi.
  - intros _ _. apply lvl_product_cod; [exact hsp|]. unfold interp_sort. rw to_csort_super.
    destruct (Sort.to_csort _ (ind_sort body)); [apply prop_in_univ|apply prop_in_univ|apply ZFuniv_hierarchy].
  - intros x _.
    have ec : container_args mt.(ind_npars) 1 = map (lift0 1) (container_args mt.(ind_npars) 0).
    { rw /container_args map_map. apply map_ext. intros i. reflexivity. }
    rw ec.
    refine (transpS (fun X => X ∈ _) (sym (interp_lift0 g w 1 (tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0)) (scons x (penv g w mt Bs)))) _).
    exact (mvp_target_arg_small Bs j body hl fit found).
Qed.

Lemma mvp_target_args_tsat ui (cu : closedu_instance 0 ui) Bs args ps γ : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  Forall2 (mvp_target_arg_g ui) args ps -> tsat g (subst_instance_valuation ui v) ps γ (map (interp g w (penv g w mt Bs)) args).
Proof.
  intros hl fit h. induction h as [|a p args ps [(j & body & -> & found & hty & hb)|[[hb hc]|[hlam|(j & body & idx & -> & found & hty & hb)]]] _ IH] in γ |- *; [exact ttS| | | |].
  - cbn. rw hb. split; [|exact (IH _)].
    refine (transpS (fun X => _ ∈ X) (interp_closedu_instance g ui u v γ _ (rm_ok _ _ modeled) cu) _).
    rw hty. exact (mvp_target_arg_small Bs j body hl fit found).
  - cbn. rw hb. split; [|exact (IH _)]. exact (mvp_closed_arg_mem None I ui a p _ γ hc).
  - have hb : p.(decl_body) = None by destruct hlam as (? & ? & ? & ? & ? & ? & _ & _ & _ & hb & _).
    cbn. rw hb. split; [|exact (IH _)]. exact (mvp_lam_arg_mem ui cu Bs a p γ hl fit hlam).
  - cbn. rw hb. split; [|exact (IH _)].
    refine (transpS (fun X => _ ∈ X) (interp_closedu_instance g ui u v γ _ (rm_ok _ _ modeled) cu) _).
    rw hty. exact (mvp_itarget_arg_small Bs j body idx hl fit found).
Qed.

Theorem mvp_container_pars_fit ui (cu : closedu_instance 0 ui) cmd args Bs :
  #|cmd.(ind_params)| = cmd.(ind_npars) ->
  Forall2 (mvp_target_arg_g ui) args (List.rev cmd.(ind_params)) ->
  #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  pars_fit g cmd (subst_instance_valuation ui v) (map (interp g w (penv g w mt Bs)) args).
Proof.
  intros hn hargs hl fit. have hlen := Forall2_length hargs. rw List.length_rev in hlen.
  split.
  - rw length_map hlen hn Nat.leb_refl. exact ttS.
  - rw firstn_all2; [rw length_map; lia|]. exact (mvp_target_args_tsat ui cu Bs args _ junk hl fit hargs).
Qed.
End ParsFit.

(** The copy selection of an MVP-compiled target [mvp_compile D kn target md]
    (any compilation environment [D]) fits as soon as the target parameters
    fit. *)
Theorem mvp_copy_pars_fit {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf} {cf : checker_flags} (Σ : global_env) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes)) (g : genv)
  (modeled : realized_env_model Σ g) D
  kn target md (ne : kn <> target)
  psel (shape : iblock_shape (mvp_compile D kn target md) psel)
  (declared : declared_minductive Σ target (mvp_compile D kn target md))
  φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ,φ)))
  (hD : forall c d, lookup_global D c = Some d -> lookup_global Σ.(declarations) c = Some d)
  (k : mvp_key) cmd Bs : closedu_instance 0 k.1.2 ->
  #|cmd.(ind_params)| = cmd.(ind_npars) -> forallb is_assumption cmd.(ind_params) ->
  mvp_args_okb None D target md k cmd = true ->
  #|Bs| = #|md.(ind_params)| ->
  pars_fit g (mvp_compile D kn target md) (subst_instance_valuation u v) Bs ->
  pars_fit g cmd (subst_instance_valuation k.1.2 v)
    (map (interp g (subst_instance_valuation u v)
      (penv g (subst_instance_valuation u v) (mvp_compile D kn target md) Bs)) k.2).
Proof.
  intros cu hn hpa hargs hl fit.
  apply (mvp_container_pars_fit Σ wellformed heq0 g modeled target _ psel shape declared φ u instance v valid k.1.2 cu); [exact hn| |cbn; rw /mvp_params List.length_rev length_map; exact hl|exact fit].
  apply mvp_args_okb_spec in hargs.
  have hpa' : forall d, In d (List.rev cmd.(ind_params)) -> d.(decl_body) = None.
  { intros d hd. apply In_rev in hd. have := proj1 (forallb_forall _ _) hpa d hd. rw /is_assumption. by destruct (decl_body d). }
  induction hargs as [|a p args ps h _ IH]; constructor.
  - destruct h as [h|[h|[h|h]]]; [left|right; left|right; right; left|right; right; right].
    + exact (mvp_direct_arg_ok_compiled D kn target md k.1.2 a p ne h (hpa' p (or_introl eq_refl))).
    + split; [exact (hpa' p (or_introl eq_refl))|]. move: h. rw /mvp_closed_arg_okb.
      move=> /andP [h1 h2]. rw h1 /=. exact (mvp_check_mono _ _ _ hD _ _ _ h2).
    + destruct (mvp_lam_arg_okb_inv _ _ _ _ _ _ _ h) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & hbi).
      subst b. have hc := mvp_compile_original_body (ft:=ft) (hxf:=hxf) D kn target md j bd hb.
      refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (conj _ (conj hc _)))))))).
      { cbn. rw /mvp_params List.length_rev length_map. reflexivity. }
      split; [exact ep|split; [exact (hpa' p (or_introl eq_refl))|]].
      split; [exact hcu|split; [exact hfree|exact (mvp_check_mono _ _ _ hD _ _ _ hck)]].
    + exact (mvp_idirect_arg_compiled D kn target md k.1.2 a p ne h (hpa' p (or_introl eq_refl))).
  - apply IH. intros d hd. exact (hpa' d (or_intror hd)).
Qed.

End GR.
End ModelGenericBlockRealization.
