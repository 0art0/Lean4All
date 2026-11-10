(** * The source block read through τ (milestone G6b, S1)

    For a block whose container occurrences capture earlier fields, the
    source inductive is interpreted by the τ-image of its compiled target
    ([nested_tau_step]).  This file proves that this interpretation is the
    constructor semantics of the source declaration:

    - [tau_img_small]: the τ-image family is small (replacement along the
      functional relation τ);
    - the key arguments of a compiled copy fit the container parameters;
    - a container occurrence with captures denotes the τ-image of its copy;
    - every source constructor corresponds to its compiled constructor.

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts PCUICWeakeningEnv.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer NestedMvpILead ModelNestedMvpCorr.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpBodyCheck.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.

Set Default Goal Selector "!".

Module ModelNestedTauSource (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCorr.ModelNestedTauCorr Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.

Module TauSource.

(** ** The τ-image family is small *)
Section Small.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md sel (shape : iblock_shape md sel)
 (declared : declared_minductive Σ kn md)
 φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
 v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (caps : nat -> nat) (nopi : tau_nopib kn md sel = true) (wellformed : wf Σ).

Theorem tau_img_small As Is b body : #|As| = md.(ind_npars) -> sel b = true ->
 nth_error md.(ind_bodies) b = Some body ->
 pars_fit g md (subst_instance_valuation u v) As ->
 tau_img g kn md sel caps u v As b Is ∈ 𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros length selected eb fit.
 set (n := lvl (subst_instance_valuation u v) body.(ind_sort)).
 set (X := iblock_original g kn b u v As Is).
 set (f := fun x => { y ϵ 𝕍 n ∣ tau_rel g kn md sel caps u v As (b, (Is, (x, y))) }).
 assert (di : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact eb]).
 assert (e : tau_img g kn md sel caps u v As b Is ≡ ⋃ (repl X f)).
 { apply ZFext; intros y hy.
   - destruct (fstS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed
                      As Is b y length selected) hy) as [x [hx r]].
     apply (sndS (ZFinunion _ _)). exists (f x). split; [apply (sndS (in_repl _ _ _)); exists x; split; [exact hx|reflexivity]|].
     apply ZFincomp. split; [|exact r].
     unfold tau_img in hy. rewrite eb in hy. apply ZFincomp in hy. exact (fstS hy).
   - destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     have ys' := transpS (fun s => y ∈ s) es ys. apply ZFincomp in ys'.
     apply (sndS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed
                    As Is b y length selected)).
     exists x. split; [exact hx|exact (sndS ys')]. }
 apply (transpS (fun S => S ∈ 𝕍 n) (sym e)).
 destruct body.(ind_ctors) as [|c0 cs0] eqn:ctors.
 - assert (empty : ⋃ (repl X f) ≡ ∅).
   { apply ZFext; intros y hy; [|destruct (ZFinempty _ hy)].
     destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     destruct (rm_noctors _ _ modeled (mkInd kn b) md body u v (As ++ Is) x di ctors hx) as [ff]. destruct ff. }
   apply (transpS (fun S => S ∈ 𝕍 n) (sym empty)). apply empty_in_univ.
 - assert (inf : ind_informative body) by (left; rewrite ctors; discriminate).
   assert (fit' : pars_fit g md (subst_instance_valuation u v) (As ++ Is)).
   { unfold pars_fit in *. rewrite length_app -length. 
     replace (#|As| <=? #|As| + #|Is|) with true by (symmetry; apply Nat.leb_le; lia).
     split; [exact ttS|]. rewrite firstn_app_len. destruct fit as [_ fit]. rewrite firstn_all2 in fit; [lia|]. exact fit. }
   have small := GR.realized_completed_family_small Σ g modeled φ (mkInd kn b) md body u v (As ++ Is) di inf
     (proj1 (ibs_bodies _ _ shape b body eb)) instance valid
     (instance_valuation_satisfies Σ Σ φ md.(ind_universes) u v wellformed eq_refl
        (rm_udecl _ _ modeled kn md declared) instance valid) fit'.
   apply union_in_univ.
   + apply repl_in_univ; [exact small|]. intros x hx.
     have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
     have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
     destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
     have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
     assert (es : f x ≡ setSingl y0).
     { apply ZFext; intros y hy.
       - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
         apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
       - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
           (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                    exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es)). apply ZFuniv_pair; exact y0n.
   + intros s hs. destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es)).
     have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
     have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
     destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
     have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
     assert (es' : f x ≡ setSingl y0).
     { apply ZFext; intros y hy.
       - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
         apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
       - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
           (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                    exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es')). apply ZFuniv_pair; exact y0n.
Qed.

(** The same at any level bounding the original family (a recursive field of
    another body of the block lives at that body's level). *)
Lemma tau_img_small_at n As Is b : #|As| = md.(ind_npars) -> sel b = true ->
 pars_fit g md (subst_instance_valuation u v) As ->
 iblock_original g kn b u v As Is ∈ 𝕍 n ->
 tau_img g kn md sel caps u v As b Is ∈ 𝕍 n.
Proof.
 intros length selected fit small.
 set (X := iblock_original g kn b u v As Is) in *.
 set (f := fun x => { y ϵ 𝕍 n ∣ tau_rel g kn md sel caps u v As (b, (Is, (x, y))) }).
 assert (e : tau_img g kn md sel caps u v As b Is ≡ ⋃ (repl X f)).
 { apply ZFext; intros y hy.
   - destruct (fstS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed
                      As Is b y length selected) hy) as [x [hx r]].
     apply (sndS (ZFinunion _ _)). exists (f x). split; [apply (sndS (in_repl _ _ _)); exists x; split; [exact hx|reflexivity]|].
     apply ZFincomp. split; [|exact r].
     exact (tau_rank g kn md sel caps u v As n nopi _ r (ZFuniv_trans _ _ _ hx small)).
   - destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     have ys' := transpS (fun s => y ∈ s) es ys. apply ZFincomp in ys'.
     apply (sndS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed
                    As Is b y length selected)).
     exists x. split; [exact hx|exact (sndS ys')]. }
 apply (transpS (fun S => S ∈ 𝕍 n) (sym e)).
 assert (fx : forall x, x ∈ X -> f x ∈ 𝕍 n).
 { intros x hx.
   have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
   have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
   destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
   have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
   assert (es : f x ≡ setSingl y0).
   { apply ZFext; intros y hy.
     - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
       apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
     - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
         (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                  exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
   apply (transpS (fun S => S ∈ 𝕍 n) (sym es)). apply ZFuniv_pair; exact y0n. }
 apply union_in_univ.
 + apply repl_in_univ; [exact small|exact fx].
 + intros s hs. destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
   apply (transpS (fun S => S ∈ 𝕍 n) (sym es)). exact (fx x hx).
Qed.
End Small.

(** ** The key arguments of a copy fit the container parameters *)
Section KeyFit.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (g0 : genv) (hg0 : genv_ok g0)
 (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT)
 (modeled : realized_env_model Σ (block_step g0 tg mt)) (declared : declared_minductive Σ tg mt)
 φ ut (instance : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (m : nat) (capTs : list term) (Bs cs : list ZFSet)
 (capTs_length : #|capTs| = m) (cs_length : #|cs| = m) (Bs_length : #|Bs| = mt.(ind_npars))
 (Bs_fit : pars_fit (block_step g0 tg mt) mt (subst_instance_valuation ut v) Bs)
 (capTs_free : forallb (tau_free tg 0) capTs = true)
 (cs_fit : forall p B, nth_error capTs p = Some B ->
   nth p cs ∅ ∈ interp (block_step g0 tg mt) (subst_instance_valuation ut v) junk B)
 (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels (Σ, φ))).
(* E2 stage 1b: the external inputs of the capture gate and the soundness of
   its lift oracle, for closed key arguments with lifts. *)
Context {orc : NestedMvpInfer.mvp_orc} {hup : NestedMvpInfer.mvp_up_sound (global_constraints Σ)}.
Let gt := block_step g0 tg mt.
Let g' := tau_target_genv g0 tg mt caps.
Let wt := subst_instance_valuation ut v.
Let Ecap := tau_cap_env g0 tg mt v ut m Bs cs.
Let count := ibs_count _ _ sht.
Let pars := ibs_parameters _ _ sht.
Let ut_length := consistent_instance_length instance.

Definition tau_direct_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j body, a = tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m) /\
  nth_error mt.(ind_bodies) j = Some body /\ subst_instance ui p.(decl_type) = tSort body.(ind_sort).
Definition tau_closed_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 (mvp_closed_arg_okb ue Σ.(declarations) ui a p = true \/ mvp_up_arg_okb ue Σ.(declarations) ui a p = true) /\
 tau_free tg 0 a = true.
Definition tau_lam_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists na na' sA j body A idx,
  a = tLambda na sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort))
        (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) (S m) ++ idx)) /\
  nth_error mt.(ind_bodies) j = Some body /\
  subst_instance ui p.(decl_type) = tProd na' sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort)) /\
  tau_free tg 0 A = true.
Definition tau_cap_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j B, a = tRel j /\ j < m /\ nth_error capTs (m - S j) = Some B /\ subst_instance ui p.(decl_type) = B.
(** G7b-1: a direct argument at index arguments (a fiber of the family). *)
Definition tau_idirect_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j body idx, a = tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m ++ idx) /\
  nth_error mt.(ind_bodies) j = Some body /\ subst_instance ui p.(decl_type) = tSort body.(ind_sort).
(** G7c-3: a lambda telescope [fun (x1 : A1) .. (xn : An) => I_j params idx]
    at the parameter type [A1 -> .. -> An -> Type_b].  The remaining
    telescope of the parameter type is either the final sort or a closed,
    universe-free, checked product at a universe-closed sort. *)
Definition tau_tele_ok (T : term) (s : sort) : Prop :=
 (exists b, T = tSort b /\ s = Sort.super b) \/
 (closedu 0 T = true /\ closedu_sort 0 s = true /\ mvp_ufreeb ue T = true /\
  mvp_check (lookup_global Σ.(declarations)) mvp_mono_inst [] T (tSort s) = true).

Inductive tau_lamn : nat -> term -> term -> Prop :=
| tau_lamn_leaf q j body idx : nth_error mt.(ind_bodies) j = Some body ->
   tau_lamn q (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) q ++ idx))
     (tSort body.(ind_sort))
| tau_lamn_lam q na na' sA sS A B t T' : tau_free tg 0 A = true -> Sort.is_propositional sS = false ->
   tau_tele_ok T' sS -> tau_lamn (S q) t T' ->
   tau_lamn q (tLambda na sA sS A B t) (tProd na' sA sS A T')
(* E2 stage 3 (K1): a lift of the body, accepted by the oracle, between universe-closed sorts *)
| tau_lamn_up q s1 s2 A : NestedMvpInfer.mvp_upb s1 s2 = true -> closedu_sort 0 s1 = true -> closedu_sort 0 s2 = true ->
   tau_lamn q A (tSort s1) -> tau_lamn q (tUp s1 s2 A) (tSort s2).

Definition tau_lamn_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 tau_lamn m a (subst_instance ui p.(decl_type)).

(** Gate gap (d2): a parameter variable of the block, at a parameter whose
    type is the (block-free, closed) type of the container parameter. *)
Definition tau_par_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists i d, a = tRel (m + i) /\ nth_error mt.(ind_params) i = Some d /\ d.(decl_body) = None /\
  d.(decl_type) = subst_instance ui p.(decl_type) /\ tau_free tg 0 d.(decl_type) = true.

Definition tau_arg_g (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 p.(decl_body) = None /\ (tau_direct_arg ui a p \/ tau_closed_arg ui a p \/ tau_lam_arg ui a p \/ tau_cap_arg ui a p \/
   tau_idirect_arg ui a p \/ tau_lamn_arg ui a p \/ tau_par_arg ui a p).

Lemma tau_cap_env_pars i : Ecap (m + i) ≡ penv gt wt mt Bs i.
Proof.
 unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (m + i) m); [lia|].
 replace (m + i - m) with i by lia. reflexivity.
Qed.

Lemma tau_direct_small E q j body : (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 nth_error mt.(ind_bodies) j = Some body ->
 interp g' wt E (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) q))
  ∈ interp_sort wt body.(ind_sort).
Proof.
 intros hE found.
 rw (interp_sort_relevant_lvl wt _ (proj1 (ibs_bodies _ _ sht j body found))).
 have e := tau_rec_interp g0 hg0 tg mt caps nopi count pars ut v ut_length Bs Bs_length q E j [] hE.
 rewrite app_nil_r in e.
 refine (transpS (fun X => X ∈ _) (sym e) _).
 exact (tau_img_small Σ gt modeled tg mt xpredT sht declared φ ut instance v valid caps nopi wellformed
          Bs [] j body Bs_length eq_refl found Bs_fit).
Qed.

(** G7b-1: the same at arbitrary index arguments: the copy reads the fiber
    of the image family at the interpreted indices, which is small. *)
Lemma tau_idirect_small E q j body idx : (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 nth_error mt.(ind_bodies) j = Some body ->
 interp g' wt E (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) q ++ idx))
  ∈ interp_sort wt body.(ind_sort).
Proof.
 intros hE found.
 rw (interp_sort_relevant_lvl wt _ (proj1 (ibs_bodies _ _ sht j body found))).
 have e := tau_rec_interp g0 hg0 tg mt caps nopi count pars ut v ut_length Bs Bs_length q E j idx hE.
 refine (transpS (fun X => X ∈ _) (sym e) _).
 exact (tau_img_small Σ gt modeled tg mt xpredT sht declared φ ut instance v valid caps nopi wellformed
          Bs (map (interp g' wt E) idx) j body Bs_length eq_refl found Bs_fit).
Qed.

(** G7c-3: the remaining telescope of a parameter type is small at its sort. *)
Lemma tau_tele_sorted T s γ : tau_tele_ok T s -> interp gt wt γ T ∈ interp_sort wt s.
Proof.
 intros [(b & -> & ->)|(hcu & hcs & hfree & hck)].
 - cbn [interp]. unfold interp_sort. rw to_csort_super.
   destruct (Sort.to_csort _ b); [apply prop_in_univ|apply prop_in_univ|apply ZFuniv_hierarchy].
 - have ht : (Σ, φ) ;;; [] |- T : tSort s.
   { exact (mvp_check_sound _ _ (Σ, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] T _ hck localenv_nil (mvp_ufreeb_wf _ ue T hue hfree)). }
   destruct ((realized_sound_in Σ gt φ Σ modeled wellformed eq_refl).1 [] T _ ht) as [hw hb].
   destruct hb as [hm _].
   have mm := hm v γ valid ttS.
   have e1 := interp_subst_instance gt v ut T γ (rm_ok _ _ modeled).
   rewrite (PCUICUnivSubst.closedu_subst_instance ut T hcu) in e1.
   have e2 := interp_subst_instance gt v ut (tSort s) γ (rm_ok _ _ modeled).
   rewrite (PCUICUnivSubst.closedu_subst_instance ut (tSort s) hcs) in e2.
   exact (transp2S (fun X Y => X ∈ Y) e1 e2 mm).
Qed.

Lemma tau_lamn_mem q a T : tau_lamn q a T -> forall E γ, (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 interp g' wt E a ∈ interp gt wt γ T.
Proof.
 induction 1 as [q j body idx found|q na na' sA sS A B t T' hfree hsp htele _ IH|q s1 s2 A hu hc1 hc2 _ IH]; intros E γ hE.
 3:{ (* the lift is transparent; the universe grows *)
     cbn [interp]. have mm := IH E γ hE.
     have e1 := interp_subst_instance gt v ut (tSort s1) γ (rm_ok _ _ modeled).
     rewrite (PCUICUnivSubst.closedu_subst_instance ut (tSort s1) hc1) in e1.
     have e2 := interp_subst_instance gt v ut (tSort s2) γ (rm_ok _ _ modeled).
     rewrite (PCUICUnivSubst.closedu_subst_instance ut (tSort s2) hc2) in e2.
     refine (transpS (fun X => _ ∈ X) e2 _).
     have mm' := transpS (fun X => _ ∈ X) (sym e1) mm.
     exact (interp_sort_leq _ v s1 s2 _ valid (NestedMvpInfer.mvp_up_sound_ext (Σ, φ) hup _ _ hu) mm'). }
 - exact (tau_idirect_small E q j body idx hE found).
 - cbn [interp]. rw hsp.
   assert (eA : interp g' wt E A ≡ interp gt wt γ A).
   { refine (trans (tau_free_interp g0 tg mt caps ut v 0 A E hfree) _).
     exact (interp_closed gt wt 0 A E γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)). }
   refine (transpS (fun X => lam X _ ∈ setPi _ (interp gt wt γ A) _) (sym eA) _).
   apply lam_in_pi.
   + intros x _. apply lvl_product_cod; [exact hsp|]. exact (tau_tele_sorted T' sS _ htele).
   + intros x _. apply IH. intros i. exact (hE i).
Qed.

Lemma tau_arg_mem ui (cu : closedu_instance 0 ui) a p γ : tau_arg_g ui a p ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros [_ [h|[h|[h|[h|[h|[h|h]]]]]]].
 7:{ (* gate gap (d2): a parameter variable of the block *)
     destruct h as (i & d & -> & hd & hb & hty & hfree).
     refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
     rw -hty. cbn [interp].
     refine (transpS (fun y => y ∈ _) (sym (tau_cap_env_pars i)) _).
     unfold penv.
     assert (hts : tsat gt wt (ptel mt) junk Bs).
     { pose proof Bs_fit as fit0. destruct fit0 as [_ fit].
       rewrite firstn_all2 in fit; [lia|]. exact fit. }
     have hlt := nth_error_Some_length hd.
     assert (hq : nth_error (ptel mt) (#|mt.(ind_params)| - S i) = Some d).
     { unfold ptel. rw -nth_error_rev; [exact hlt|exact hd]. }
     have hmem := tsat_nth _ _ _ _ _ _ _ hts hq hb.
     have el : #|ptel mt| - S (#|mt.(ind_params)| - S i) = i by (unfold ptel; rw List.length_rev; lia).
     rw el in hmem.
     refine (transpS (fun X => _ ∈ X) (interp_closed gt wt 0 _ _ γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)) hmem). }
 6:{ refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
     exact (tau_lamn_mem m a _ h Ecap γ tau_cap_env_pars). }
 - destruct h as (j & body & -> & found & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty. exact (tau_direct_small Ecap m j body tau_cap_env_pars found).
 - destruct h as [hc hfree].
   refine (transpS (fun X => X ∈ _) (sym (tau_free_interp g0 tg mt caps ut v 0 a Ecap hfree)) _).
   destruct hc as [hc|hc].
   + exact (GR.mvp_closed_arg_mem Σ wellformed gt modeled φ ut v valid ue hue ui a p Ecap γ hc).
   + (* E2 stage 1b: a closed key argument with lifts *)
     destruct (mvp_up_arg_okb_inv _ _ _ _ _ hc) as (L & eL & hcu & hlv & hca & hcT & hck).
     have hL : LevelSet.Subset L (global_ext_levels (Σ, φ)).
     { have h := hue. rewrite eL in h. exact h. }
     have ht : (Σ, φ) ;;; [] |- a : subst_instance ui p.(decl_type).
     { exact (NestedMvpInfer.mvp_check_up_sound (Σ, φ) (hup := hup) L [] a _ hL hck hlv localenv_nil). }
     exact (GR.mvp_typed_arg_mem Σ wellformed gt modeled φ ut v valid ui a p Ecap γ hcu ht).
 - destruct h as (na & na' & sA & j & body & A & idx & -> & found & hty & hfree).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty.
   have hsp : Sort.is_propositional (Sort.super body.(ind_sort)) = false by destruct (ind_sort body).
   cbn [interp]. rw hsp.
   assert (eA : interp g' wt Ecap A ≡ interp gt wt γ A).
   { refine (trans (tau_free_interp g0 tg mt caps ut v 0 A Ecap hfree) _).
     exact (interp_closed gt wt 0 A Ecap γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)). }
   refine (transpS (fun X => lam X _ ∈ setPi _ (interp gt wt γ A) _) (sym eA) _).
   apply lam_in_pi.
   + intros _ _. apply lvl_product_cod; [exact hsp|]. unfold interp_sort. rw to_csort_super.
     destruct (Sort.to_csort _ (ind_sort body)); [apply prop_in_univ|apply prop_in_univ|apply ZFuniv_hierarchy].
   + intros x _.
     refine (tau_idirect_small (scons x Ecap) (S m) j body idx _ found).
     intros i. exact (tau_cap_env_pars i).
 - destruct h as (j & B & -> & hj & hB & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty.
   have hfree : tau_free tg 0 B = true := proj1 (forallb_forall _ _) capTs_free B (nth_error_In _ _ hB).
   refine (transpS (fun X => _ ∈ X) (interp_closed gt wt 0 B junk γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)) _).
   cbn [interp]. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec j m) as [_|]; [|lia].
   rewrite rev_nth; [lia|]. rewrite cs_length. exact (cs_fit _ _ hB).
 - destruct h as (j & body & idx & -> & found & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty. exact (tau_idirect_small Ecap m j body idx tau_cap_env_pars found).
Qed.

Lemma tau_args_tsat ui (cu : closedu_instance 0 ui) args ps γ :
 Forall2 (tau_arg_g ui) args ps -> tsat gt (subst_instance_valuation ui v) ps γ (map (interp g' wt Ecap) args).
Proof.
 intros h. induction h as [|a p args ps ha _ IH] in γ |- *; [exact ttS|].
 cbn. rw (proj1 ha). split; [|exact (IH _)]. exact (tau_arg_mem ui cu a p γ ha).
Qed.

Theorem tau_key_pars_fit ui (cu : closedu_instance 0 ui) cmd args :
 #|cmd.(ind_params)| = cmd.(ind_npars) ->
 Forall2 (tau_arg_g ui) args (List.rev cmd.(ind_params)) ->
 pars_fit gt cmd (subst_instance_valuation ui v) (map (interp g' wt Ecap) args).
Proof.
 intros hn hargs. have hlen := Forall2_length hargs. rw List.length_rev in hlen.
 split.
 - rw length_map hlen hn Nat.leb_refl. exact ttS.
 - rw firstn_all2; [rw length_map; lia|]. exact (tau_args_tsat ui cu args _ junk hargs).
Qed.
End KeyFit.

(** ** The source block of a compiled target with captures *)
Lemma mvp_cap_index_nth occ i : In i occ -> nth (mvp_cap_index occ i) occ 0 = i.
Proof.
 induction occ as [|j occ IH]; cbn; [intros []|]. intros h.
 destruct (Nat.eqb_spec i j) as [->|neq]; [reflexivity|]. apply IH. destruct h; [congruence|assumption].
Qed.

Lemma mvp_cap_index_lt occ i : In i occ -> mvp_cap_index occ i < #|occ|.
Proof.
 induction occ as [|j occ IH]; cbn; [intros []|]. intros h.
 destruct (Nat.eqb_spec i j) as [->|neq]; [lia|]. apply -> Nat.succ_lt_mono. apply IH. destruct h; [congruence|assumption].
Qed.

(** Abstracting the captured variables of a key argument. *)
Lemma interp_abstract g w E E' occ q a :
 (forall i, i < q -> ~ In i occ -> noccur_between i 1 a) ->
 (forall i, In i occ -> i < q -> E' (mvp_cap_index occ i) ≡ E i) ->
 (forall i, E' (#|occ| + i) ≡ E (q + i)) ->
 interp g w E a ≡ interp g w E' (mvp_abstract occ q a).
Proof.
 intros hno hcap hsh. unfold mvp_abstract. apply sym.
 refine (trans (interp_subst g w _ 0 _ _) _).
 refine (trans (interp_lift g w _ _ _ _) _).
 apply (interp_noccur g w a (fun i => (i <? q) && negb (existsb (Nat.eqb i) occ))).
 - intros k hk. move: hk => /andP [/Nat.ltb_lt hk hn]. apply hno; [exact hk|]. intro hin.
   have ex : existsb (Nat.eqb k) occ = true.
   { apply existsb_exists. exists k. split; [exact hin|apply Nat.eqb_refl]. }
   rewrite ex in hn. discriminate.
 - intros i hi. cbv beta. unfold subst_env. rewrite length_map length_seq.
   destruct (Nat.ltb_spec i q) as [lt|ge].
   + cbn in hi. apply negb_false_iff in hi.
     destruct (Nat.ltb_spec i 0); [lia|]. rewrite Nat.sub_0_r.
     destruct (Nat.ltb_spec i q); [|lia].
     set f := fun i => if existsb (Nat.eqb i) occ then tRel (mvp_cap_index occ i) else tRel 0.
     rewrite (nth_indep _ (tRel 0) (f 0)); [rewrite length_map length_seq; lia|].
     rewrite (map_nth f (seq 0 q) 0 i).
     rewrite seq_nth; [lia|]. cbn [Nat.add]. unfold f. rewrite hi. cbn [interp].
     apply hcap; [|exact lt]. apply existsb_exists in hi as [x [hx ex]]. apply Nat.eqb_eq in ex. now subst x.
   + destruct (Nat.ltb_spec (#|occ| + i) 0); [lia|]. rewrite Nat.sub_0_r.
     destruct (Nat.ltb_spec (#|occ| + i) q); [lia|].
     replace (#|occ| + i - q) with (#|occ| + (i - q)) by lia.
     refine (trans (hsh _) _). now replace (q + (i - q)) with i by lia.
Qed.

Lemma mvp_abstract_rename f occ q a :
 nested_map_names f (mvp_abstract occ q a) = mvp_abstract occ q (nested_map_names f a).
Proof.
 unfold mvp_abstract. rewrite nested_map_names_subst nested_map_names_lift map_map. f_equal.
 apply map_ext. intro i. now destruct existsb.
Qed.

Lemma decompose_prods_wfm_head (P : kername -> bool) k t s Δ ind u args s' :
  wfm P k t -> PCUICInductiveRenaming.decompose_prods t s = (Δ, tInd ind u args, s') -> P ind.(inductive_mind).
Proof.
  induction t in k, s, Δ, s' |- *; cbn; try (intros _ h; discriminate h);
    try (intros ht h; exact (IHt _ _ _ _ ht h)).
  - intros ht. destruct (PCUICInductiveRenaming.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros h.
    injection h as <- -> _. apply andb_prop in ht as [_ hB]. exact (IHt2 _ _ _ _ hB e).
  - intros ht h. injection h as <- <- <- <- _. apply andb_prop in ht as [h _]. exact h.
Qed.

Section TContainer.
Context {orc : NestedMvpInfer.mvp_orc}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 : genv) (hg0 : genv_ok g0)
  (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Let mt := mvp_compile rest kn tg md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let gt := block_step g0 tg mt.
Let g' := tau_target_genv g0 tg mt caps.
Let gs := nested_tau_step g0 kn tg mt caps #|md.(ind_bodies)|.
Context (wft : wf Σt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (copy : mvp_copy_capb rest kn tg md = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
  (keys_levels : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     LevelSet.Subset (mvp_levels md cmd) (global_levels univs))
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  (blk : tau_block_okb tg mt = true).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.

Lemma tau_lookup_rest c d : lookup_global rest c = Some d -> lookup_global (declarations Σt) c = Some d.
Proof.
 intros h. cbn. case: eqb_spec => [e|_]; [|exact h]. subst c.
 move: ftg => /fresh_global_iff_lookup_global_None. congruence.
Qed.

(** A term checked in the rest of the environment does not mention the target. *)
Lemma tau_free_of_check ue (hue : mvp_ue_ok ue (global_levels univs)) x T :
  mvp_check (lookup_global rest) mvp_mono_inst [] x T -> mvp_ufreeb ue x -> tau_free tg 0 x = true.
Proof.
 intros hck hfree.
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 have ht : (Σr, φ) ;;; [] |- x : T.
 { exact (mvp_check_sound _ _ (Σr, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] x _ hck localenv_nil (mvp_ufreeb_wf _ ue x hue' hfree)). }
 have hw := ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] x _ ht).1.
 unfold tau_free. refine (wfm_impl _ _ 0 x _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

(** E2 stage 1b: the same from a typing derivation. *)
Lemma tau_free_of_typing x T : (Σr, φ) ;;; [] |- x : T -> tau_free tg 0 x = true.
Proof.
 intros ht.
 have hw := ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] x _ ht).1.
 unfold tau_free. refine (wfm_impl _ _ 0 x _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_target_npars : mt.(ind_npars) = np.
Proof. by rw /mt /= /mvp_params List.length_rev length_map. Qed.

(** The capture telescope of a key is free of the target. *)
Lemma tau_caps_free ue (hue : mvp_ue_ok ue (global_levels univs)) capsk : mvp_cap_telescope_okb ue rest capsk = true ->
  forallb (tau_free tg 0) (map nb_type capsk) = true.
Proof.
 intros h. apply forallb_forall. intros B hB. apply in_map_iff in hB as [nb [<- hnb]].
 apply in_rev in hnb. destruct (In_nth_error _ _ hnb) as [j hj].
 destruct (mvp_cap_telescope_okb_nth ue rest capsk j nb h hj) as (_ & hfree & _ & hck & _).
 exact (tau_free_of_check ue hue _ _ hck hfree).
Qed.

(** G7c-3: the n-ary lambda key check gives the semantic telescope form. *)
Lemma tau_tele_ok_of ue T s : mvp_tele_okb ue rest T s = true -> tau_tele_ok Σt ue T s.
Proof.
 intros h. destruct T; try discriminate.
 - left. cbn [mvp_tele_okb] in h. apply eqb_eq in h. by eexists.
 - right. move: h. rw /mvp_tele_okb. move=> /andP [/andP [/andP [/andP [hcu hfree] _] hck] hcs].
   split; [exact hcu|split; [exact hcs|split; [exact hfree|]]].
   exact (mvp_check_mono _ _ _ tau_lookup_rest _ _ _ hck).
Qed.

Lemma tau_lamn_of_spec ue (hue : mvp_ue_ok ue (global_levels univs)) capsk Δ a T :
  mvp_clamn_spec ue rest tg md capsk Δ a T -> tau_lamn Σt tg mt ue (#|Δ| + #|capsk|) a T.
Proof.
 induction 1 as [Δ j bd idx hne hb hidx hinst|Δ na na' sA sS A B t T' hrel hcu hfree hcl hck hr hsp heq hB hT' _ IH
                |Δ s1 s2 A hu h1 h2 _ IH].
 3:{ move: h1 h2 => /andP [h1 _] /andP [h2 _]. exact (tau_lamn_up Σt tg mt ue _ s1 s2 A hu h1 h2 IH). }
 - have hc := mvp_compile_original_body rest kn tg md j bd hb.
   have h := tau_lamn_leaf (orc := orc) Σt tg mt ue (#|Δ| + #|capsk|) j _ idx hc.
   rw tau_target_npars in h. exact h.
 - apply tau_lamn_lam; [exact (tau_free_of_check ue hue _ _ hck hfree)|exact hsp|exact (tau_tele_ok_of _ _ _ hT')|exact IH].
Qed.

(** The key arguments accepted by the capture check have one of the four
    semantic forms. *)
Lemma tau_args_of_capb ue (hue : mvp_ue_ok ue (global_levels univs)) capsk k cmd : forallb is_assumption cmd.(ind_params) ->
  mvp_args_capb ue rest tg md capsk k cmd = true ->
  Forall2 (tau_arg_g Σt tg mt #|capsk| (map nb_type capsk) ue k.1.2) k.2 (List.rev cmd.(ind_params)).
Proof.
 intros hpa hargs. unfold mvp_args_capb in hargs. apply andb_prop in hargs as [hargs htel].
 apply All_Forall.forallb2_Forall2 in hargs.
 have hpa' : forall d, In d (List.rev cmd.(ind_params)) -> d.(decl_body) = None.
 { intros d hd. apply In_rev in hd. have := proj1 (forallb_forall _ _) hpa d hd. rw /is_assumption. by destruct (decl_body d). }
 induction hargs as [|a p args ps h _ IH]; constructor.
 - split; [exact (hpa' p (or_introl eq_refl))|].
   unfold mvp_arg_capb in h.
   destruct (mvp_par_arg_okb ue rest md capsk k.1.2 a p) eqn:e00.
   { (* gate gap (d2): a parameter variable of the block *)
     right; right; right; right; right; right.
     destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ e00) as (i & d & T' & -> & hn & et & hcT & hfree & hck).
     exists i, (nested_binder_decl (mvp_param_binder d)).
     split; [reflexivity|split; [|split; [reflexivity|split; [exact et|]]]].
     - rw /mt. cbn [mvp_compile nested_declaration_block ind_params].
       rw /nested_binders_context /mvp_params map_rev List.rev_involutive map_map nth_error_map hn. reflexivity.
     - cbn [decl_type nested_binder_decl mvp_param_binder vass nb_type]. rw et.
       exact (tau_free_of_check ue hue _ _ hck hfree). }
   rewrite orb_false_r in h.
   destruct (mvp_up_arg_okb ue rest k.1.2 a p) eqn:e0.
   { (* E2 stage 1b: a closed key argument with lifts *)
     right; left.
     destruct (mvp_up_arg_okb_inv _ _ _ _ _ e0) as (L & eL & hcu & hlv & hca & hcT & hck).
     split.
     - right. rw /mvp_up_arg_okb eL hcu hlv hca hcT /=. exact (NestedMvpInfer.mvp_check_up_mono _ _ _ tau_lookup_rest _ _ _ hck).
     - have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
       { have hh := hue. rewrite eL in hh. intros l hl. apply LevelSet.union_spec. right. exact (hh l hl). }
       exact (tau_free_of_typing _ _ (NestedMvpInfer.mvp_check_up_sound (Σr, φ) (hup := hup) L [] a _ hL hck hlv localenv_nil)). }
   rewrite orb_false_r in h.
   destruct (mvp_direct_arg_mb tg md #|capsk| k.1.2 a p) eqn:e1.
   { left. destruct (mvp_direct_arg_mb_inv _ _ _ _ _ _ e1) as (j & b & -> & hb & ht & _).
     eexists j, _. split; [|split; [exact (mvp_compile_original_body rest kn tg md j b hb)|exact ht]].
     rw tau_target_npars. reflexivity. }
   destruct (mvp_closed_arg_okb ue rest k.1.2 a p) eqn:e2.
   { right; left. split.
     - left. move: e2. rw /mvp_closed_arg_okb. move=> /andP [h1 h2]. rw h1 /=. exact (mvp_check_mono _ _ _ tau_lookup_rest _ _ _ h2).
     - move: e2. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [_ hfree] _] _] hck].
       exact (tau_free_of_check ue hue _ _ hck hfree). }
   destruct (mvp_lam_arg_mb ue rest tg md #|capsk| k.1.2 a p) eqn:e3.
   { right; right; left.
     destruct (mvp_lam_arg_mb_inv _ _ _ _ _ _ _ _ e3) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & hbi).
     subst b. have hc := mvp_compile_original_body rest kn tg md j bd hb.
     refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (ex_intro _ [] (conj _ (conj hc (conj ep _)))))))))).
     - rw tau_target_npars app_nil_r. reflexivity.
     - exact (tau_free_of_check ue hue _ _ hck hfree). }
   cbn [orb] in h.
   destruct (mvp_clam_arg_mb ue rest tg md capsk k.1.2 a p) eqn:e4.
   { (* G7c-1: a lambda key argument whose body is the block at index
        arguments over the captures and the binder *)
     right; right; left.
     destruct (mvp_clam_arg_mb_inv _ _ _ _ _ _ _ _ e4) as (na & na' & sA & b & j & bd & A & idx & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & _).
     subst b. have hc := mvp_compile_original_body rest kn tg md j bd hb.
     refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (ex_intro _ idx (conj _ (conj hc (conj ep _)))))))))).
     - rw tau_target_npars. reflexivity.
     - exact (tau_free_of_check ue hue _ _ hck hfree). }
   destruct (mvp_clamn_arg_mb ue rest tg md capsk k.1.2 a p) eqn:e5.
   { (* G7c-3: a lambda telescope whose body is the block *)
     right; right; right; right; right; left.
     exact (tau_lamn_of_spec ue hue capsk [] a _ (mvp_clamn_mbP _ _ _ _ _ _ _ _ e5)). }
   rewrite !orb_false_r in h. destruct (orb_prop _ _ h) as [h'|hcd]; [destruct (orb_prop _ _ h') as [hc|hid]; clear h'|].
   3:{ (* G7b-2: a direct argument at index arguments over the captures *)
     right; right; right; right; left.
     destruct (mvp_cdirect_arg_mb_inv _ _ _ _ _ _ _ _ hcd) as (j & b & idx & -> & hb & ht & _).
     eexists j, _, idx. split; [|split; [exact (mvp_compile_original_body rest kn tg md j b hb)|exact ht]].
     rw tau_target_npars. reflexivity. }
   { right; right; right; left.
     destruct (mvp_cap_arg_okb_inv _ _ _ _ hc) as (j & nb & -> & hj & hty & _).
     destruct (nth_error_rev_some _ _ _ hj) as [hlt hj'].
     exists j, (nb_type nb). split; [reflexivity|split; [exact hlt|split; [|exact (eq_sym hty)]]].
     rw nth_error_map hj'. reflexivity. }
   (* G7b-1: a direct argument at closed index arguments *)
   right; right; right; right; left.
   destruct (mvp_idirect_arg_mb_inv _ _ _ _ _ _ _ _ hid) as (j & b & idx & -> & hb & ht & _).
   eexists j, _, idx. split; [|split; [exact (mvp_compile_original_body rest kn tg md j b hb)|exact ht]].
   rw tau_target_npars. reflexivity.
 - apply IH. intros d hd. exact (hpa' d (or_intror hd)).
Qed.

(** G6b: a container occurrence with captures denotes the value-indexed copy
    it is compiled to, at the values of its captured fields. *)
Theorem tau_container_field_transfer g q t ind k Bs Es :
  mvp_occurrence rest kn tg g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q t| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q t))) ∅ ∈ interp gt w junk B) ->
  (forall cmd, mvp_container rest k = Some cmd ->
     tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
       #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) = true) ->
  (forall cmd b j, mvp_container rest k = Some cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|) ->
  interp gs w Es t ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hocc hin htg hl fit hγ caplen csfit cert capscopies.
  rewrite /mvp_original_field hocc.
  move: hocc. rewrite /mvp_occurrence. destruct (mvp_iocc rest kn t) eqn:hn; [|discriminate]. destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & hb & hic & hnp' & hlen' & _ & _ & hneq').
  (* G7b-2: every field free in a key argument is captured ((c') collection). *)
  have hcomp := fun i => proj2 (mvp_occ_captures_spec rest q ind0 ui args i).
  have hcin := fun i => proj1 (mvp_occ_captures_spec rest q ind0 ui args i).
  remember (mvp_occ_captures rest q (tInd ind0 ui args)) as occ eqn:eocc. clear eocc.
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  rewrite /mvp_occ_indices.
  rewrite ?hnp' in hin caplen csfit cert capscopies hcomp hcin |- *.
  set (P := firstn (ind_npars cdecl) args) in *.
  set (I := skipn (ind_npars cdecl) args).
  have hsplit : args = P ++ I by rewrite /P /I firstn_skipn.
  have hPl : #|P| = ind_npars cdecl by rewrite /P length_firstn; lia.
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have count := ics_count _ hics. have hpar0 := ics_parameters _ hics.
  have hass : forallb is_assumption (ind_params cdecl) by apply/forallb_assumption_spec.
  have ishc : iblock_shape cdecl xpredT := mvp_icontainer_iblock_shape cdecl xpredT hic.
  clear hnp' hn.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  set (k2 := map (fun a => nested_map_names (mvp_rename kn tg) (mvp_abstract occ q a)) P) in *.
  have hcmd : mvp_container rest (C, ui, k2) = Some cdecl by rewrite /mvp_container /= hlk.
  specialize (cert _ hcmd).
  set (capsk := mvp_key_caps rest kn tg md (C, ui, k2)) in *.
  destruct (proj1 (mvp_copy_capb_spec rest kn tg md copy) _ _ hin hcmd) as (cu & hargs & _).
  cbn [fst snd] in hargs, cert, cu.
  set (ue := mvp_key_ue rest kn (C, ui, k2) cdecl tg md) in *.
  have hlv := keys_levels _ _ hin hcmd.
  have hueg : mvp_ue_ok ue (global_levels univs) := mvp_key_ue_ok rest kn _ cdecl tg md _ hlv.
  have hue : mvp_ue_ok ue (global_ext_levels (Σt, φ)).
  { apply mvp_key_ue_ok. intros lv hlv0. apply LevelSet.union_spec. right. exact (hlv lv hlv0). }
  have htel : mvp_cap_telescope_okb ue rest capsk = true by destruct (andb_prop _ _ hargs).
  have capfree := tau_caps_free ue hueg capsk htel.
  have hF2 := tau_args_of_capb ue hueg capsk (C, ui, k2) cdecl hass hargs. cbn [fst snd] in hF2.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have dt : declared_minductive Σt tg mt by (rewrite /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rewrite -mono; reflexivity).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rewrite eu; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have dc : declared_minductive Σt C cdecl.
  { rewrite /declared_minductive /lookup_env /=. right. exact (lookup_global_Some_if_In _ _ _ hlk). }
  have instc : consistent_instance_ext (Σt, φ) (ind_universes cdecl) ui.
  { have h0 := keys_consistent _ _ hin hcmd. cbn [fst snd] in h0. rewrite mono in h0.
    have h1 : consistent_instance_ext (Σt, Monomorphic_ctx) (ind_universes cdecl) ui.
    { refine (weakening_env_consistent_instance _ _ _ _ _ _ h0).
      apply strictly_extends_decls_extends_subrel. split; cbn; try reflexivity.
      exists [(tg, InductiveDecl mt)]. reflexivity. }
    exact (consistent_instance_ext_mono_ext Σt φ _ ui h1). }
  set (m := #|capsk|) in *.
  set (cs := map Es (List.rev occ)) in *.
  have csl : #|cs| = m by rewrite /cs length_map List.length_rev.
  have ctl : #|map nb_type capsk| = m by rewrite length_map.
  have Bsl : #|Bs| = ind_npars mt by rewrite hnpt.
  pose (Ecap := tau_cap_env g0 tg mt v [] m Bs cs).
  pose (Ks := map (interp g' w Ecap) k2).
  have hlen : #|k2| = ind_npars cdecl by rewrite /k2 length_map.
  have hKs : #|Ks| = ind_npars cdecl by rewrite /Ks length_map.
  assert (fitK : pars_fit gt cdecl (subst_instance_valuation ui v) Ks).
  { exact (tau_key_pars_fit Σt wft g0 hg0 tg mt caps nopi sht modeled dt φ [] instt v valid m _ Bs cs
      ctl csl Bsl fit capfree csfit ue hue ui cu cdecl k2 count hF2). }
  set (J := #|ind_bodies md| + (mvp_base rest kn tg md (C, ui, k2) + b)).
  have hnth : nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b = Some J.
  { rewrite /mvp_copy_indices nth_error_map nth_error_seq.
    have := nth_error_Some_length hb. destruct (Nat.ltb_spec b #|ind_bodies cdecl|); [|lia]. cbn. intros _. f_equal. rewrite /J. lia. }
  assert (hpen : forall i, i < ind_npars cdecl ->
     penv gt (subst_instance_valuation ui v) cdecl Ks i ≡ interp g' w Ecap (nth i (List.rev k2) (tRel 0))).
  { intros i hi. unfold penv, ptel.
    have hKl : #|Ks| = #|ind_params cdecl| by rewrite hKs count.
    have hi' : i < #|ind_params cdecl| by rewrite count.
    refine (trans (tenv_assumption_context gt _ cdecl.(ind_params) junk Ks (bodies_assumption_context _ hpar0) hKl i hi') _).
    rewrite /Ks -map_rev.
    rewrite (nth_indep _ ∅ (interp g' w Ecap (tRel 0))); [rewrite length_map List.length_rev; lia|].
    rewrite (map_nth (interp g' w Ecap)). reflexivity. }
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rewrite eu.
  pose proof (tb := tau_icopies_corr g0 hg0 tg mt caps nopi sht C cdecl xpredT v ui [] cu utl _ m k2 _ Ks Bs cs
    hlen ctl csl Bsl capfree csfit hpen blk cert).
  have cc : forall b' j', nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b' = Some j' -> caps j' = m.
  { intros b' j' h. exact (capscopies cdecl b' j' hcmd h). }
  pose (Is := map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) I)).
  pose proof (e4 := tau_copy_realization Σt gt modeled wft C cdecl xpredT ishc dc tg mt xpredT sht dt φ v valid ui instc
    [] instt caps nopi _ m Ks Bs cs cc csl hKs fitK Bsl fit b J Is tb hnth).
  have hok := rm_ok _ _ modeled.
  assert (e3u : forall ind l, g_ind gt ind ui w l ≡ g_ind gt ind ui v l).
  { intros ind l. destruct hok as [_ [hi _]]. apply (hi ind ui ui w v l). split; [reflexivity|]. intros i.
    rewrite -subst_instance_universe_val'. f_equal.
    destruct (nth_in_or_default i ui Universe.zero) as [hui| ->]; [|apply closedu_subst_instance_universe; reflexivity].
    apply closedu_subst_instance_universe. move/forallb_forall: cu. now apply. }
  have hCt : (C == tg) = false.
  { destruct (eqb_spec C tg) as [e|]; [|reflexivity]. subst C.
    move: ftg => /fresh_global_iff_lookup_global_None. congruence. }
  have hrn : mvp_rename kn tg C = C.
  { rewrite /mvp_rename. move: hneq. by case: eqb_spec. }
  have hinst : mvp_instance md = [] by rewrite /mvp_instance mono.
  cbn [nested_field_target fst snd]. rewrite hinst mvp_originals_length.
  refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_rename_on g0 kn tg mt caps #|md.(ind_bodies)|)
    (src_occb_ok _ _ _ _ htg)) _).
  cbn [nested_map_names].
  change (GR.rename_to kn tg) with (mvp_rename kn tg).
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rewrite /nested_map_inductive /= hrn.
  rewrite hmi.
  assert (eS : interp g' w Es (tInd (mkInd C b) ui (map (nested_map_names (mvp_rename kn tg)) args))
    ≡ iblock_original gt C b ui v Ks Is).
  { cbn [interp]. unfold g' at 1, tau_target_genv. cbn [g_ind inductive_mind inductive_ind]. rewrite hCt.
    unfold iblock_original.
    refine (trans (e3u _ _) _).
    rewrite {1}hsplit !map_app. fold Is.
    apply (fequal (fun l => g_ind gt (mkInd C b) ui v (l ++ Is))).
    rewrite /Ks /k2 !map_map. apply ST.map_eqS. intros a ha. cbv beta.
    rewrite mvp_abstract_rename.
    apply interp_abstract.
    - intros i hi hni. rewrite noccur_between_nested_map_names.
      destruct (noccur_between i 1 a) eqn:hna; [reflexivity|].
      exfalso. apply hni. apply hcomp. split; [exact hi|]. exists a. split; [exact ha|exact hna].
    - intros i hin' hi. unfold Ecap, tau_cap_env. have hlt := mvp_cap_index_lt occ i hin'.
      destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
      rewrite /cs -map_rev List.rev_involutive.
      rewrite (nth_indep _ ∅ (Es 0)); [rewrite length_map; lia|].
      rewrite (map_nth Es). rewrite mvp_cap_index_nth; [exact hin'|]. reflexivity.
    - intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [lia|].
      assert (e : #|occ| + i - m = i) by lia. rewrite e. exact (sym (hγ i)). }
  refine (trans eS _). refine (trans (sym e4) _).
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  pose proof (h := tau_rec_interp g0 hg0 tg mt caps nopi cnt pars [] v utl Bs Bsl q Es J
    (map tRel (List.rev occ) ++ map (nested_map_names (mvp_rename kn tg)) I) hγ).
  rewrite map_app map_map in h. apply sym.
  rewrite eu hnpt in h. exact h.
Qed.


(** ** Constructor fields (G6b): the source constructor telescope read in
    the τ step corresponds field by field to the compiled telescope. *)

Context (certs : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
      #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) = true)
  (caps_copies : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|)
  (deps : mvp_deps_capb rest kn tg md) (fok : mvp_fields_okb rest kn tg md) (bnd : mvp_bounded_okb kn md)
  (capsok : mvp_caps_okb rest kn tg md) (idx : mvp_indices_okb kn tg md).

(** A field into the source block itself is not an occurrence of a container
    (the generic-target form of [rec_arg_facts]). *)
Lemma tau_rec_arg_facts b c dd Δd ind' u' args' s' : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  In dd c.(cstr_args) ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn ->
  ind'.(inductive_ind) < #|md.(ind_bodies)| /\ forallb (no_ind_occ kn) args' /\
  (forall g q, mvp_occurrence rest kn tg g q dd.(decl_type) = None) /\
  src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
Proof.
  intros hbi hci hd hdec hm.
  assert (h : mvp_field_okb rest kn tg md dd.(decl_type)).
  { move: fok => /forallb_forall /(_ b hbi) /forallb_forall /(_ c hci) /forallb_forall /(_ dd hd). exact. }
  have hso : src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
  { rewrite /src_occb (mvp_bounded_okb_spec kn md bnd b c dd hbi hci hd). move: h => /andP [-> _]. reflexivity. }
  move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
  - exfalso. destruct (decl_type dd) eqn:et; cbn in hn; try discriminate.
    cbn in hdec. injection hdec as _ e1 _ _ _. rewrite -e1 in hm.
    move: hn => /andP [hn _]. by rewrite hm eqb_refl in hn.
  - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
    move: h => /andP [h _]. by rewrite hm eqb_refl in h.
  - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt hargs]]]]].
    injection e as e1 _ e3. subst ind0 args0.
    have hlt' : inductive_ind ind' < #|md.(ind_bodies)|.
    { have hs : nth_error (mvp_arities #|md.(ind_params)| md.(ind_bodies)) (inductive_ind ind') <> None by rewrite hlt.
      apply nth_error_Some in hs. by rewrite /mvp_arities length_map in hs. }
    split; [exact hlt'|split; [exact hargs|split; [|exact hso]]].
    intros g q. rewrite /mvp_occurrence. destruct (mvp_iocc rest kn (decl_type dd)) eqn:hno; [|reflexivity].
    destruct (g <=? q); [|reflexivity].
    destruct (decl_type dd) eqn:et; try reflexivity.
    cbn in hdec. injection hdec as _ e1 _ _ _. rewrite -e1 in hm. cbn in hno.
    move: hno => /andP [hn' _]. by rewrite hm eqb_refl in hn'.
Qed.

Section TCtor.
Context (b : one_inductive_body) (hb : In b md.(ind_bodies)) (c : constructor_body) (hc : In c b.(ind_ctors))
  (Bs : list ZFSet) (hl : #|Bs| = np) (fit : pars_fit gt mt w Bs).
Let Tc := List.rev c.(cstr_args).
Let fo := mvp_first_occ rest kn Tc.
Let rn := nested_map_names (mvp_rename kn tg).
Let o := #|mvp_originals rest kn tg md|.

Lemma tau_field_facts i d : nth_error Tc i = Some d ->
  decl_body d = None /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d).
Proof.
  intros hi.
  move: deps => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps.
  split.
  - move: (proj1 (forallb_forall _ _) (mvp_depsb_assumptions _ _ _ _ _ _ _ hdeps) d (nth_error_In _ _ hi)).
    rewrite /is_assumption. by case: decl_body.
  - move: fok => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) /forallb_forall hf.
    have hd : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
    move: (hf _ hd) => /andP [htg _].
    have hbd := mvp_bounded_okb_spec kn md bnd b c d hb hc hd.
    by apply/andP.
Qed.

Lemma tau_field_corr q d Es : nth_error Tc q = Some d ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb rest kn tg fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  interp gs w Es d.(decl_type) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) o (mvp_original_field rest kn tg md fo q d.(decl_type))).
Proof.
  intros hq hEs capinv.
  destruct (tau_field_facts q d hq) as [hbody htg].
  destruct (mvp_occurrence rest kn tg fo q (decl_type d)) as [[ind k]|] eqn:hocc.
  - have hk := mvp_keys_complete rest kn tg md b c q d ind k hb hc hq hocc.
    move: (deps) => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps.
    have hcaps := mvp_caps_okb_spec rest kn tg md b c q d ind k capsok hb hc hq hocc.
    have hccl := proj2 (proj2 (mvp_copy_capb_spec _ _ _ _ copy)).
    refine (tau_container_field_transfer fo q _ ind k Bs Es hocc hk htg hl fit hEs _ _
      (fun cmd h => certs k cmd hk h) (fun cmd b0 j h => caps_copies k cmd b0 j hk h)).
    + rewrite -hcaps mvp_cap_binders_length. reflexivity.
    + intros p B hp. rewrite -hcaps /mvp_cap_binders nth_error_map nth_error_mapi in hp.
      destruct (nth_error (List.rev (mvp_occ_captures rest q (decl_type d))) p) as [i|] eqn:hi; [|discriminate].
      have hin : In i (mvp_occ_captures rest q (decl_type d)) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
      destruct (mvp_caps_closedb_spec rest kn tg md b c q d (ind, k) hccl hb hc hq hocc i hin) as (e & he & hcl).
      destruct (mvp_depsb_capture _ _ _ _ _ _ _ hdeps q d (ind, k) hq hocc i hin) as (hlt & hfix & _).
      cbn [Nat.add] in hlt, hfix.
      destruct (hfix hlt) as (d' & hd' & hfx). fold Tc in he, hd'. rewrite he in hd'. injection hd' as <-.
      have eqi : q - 1 - i = q - S i by lia.
      cbn in hp. fold Tc in hp. rewrite eqi he in hp. cbn in hp. injection hp as <-.
      have elow : mvp_lower (q - S i) (decl_type e) = decl_type e by rewrite /mvp_lower PCUICClosed.subst_closedn.
      rewrite elow. fold rn.
      have elift : lift0 p (rn (decl_type e)) = rn (decl_type e).
      { rewrite /rn -nested_map_names_lift lift_closed //. }
      rewrite elift.
      have hpl := nth_error_Some_length hi.
      rewrite (nth_indep _ ∅ (Es 0)); [rewrite length_map; exact hpl|].
      rewrite (map_nth Es) (nth_error_nth _ _ _ hi).
      have hpos : q - S i < q by lia.
      pose proof (h := capinv (q - S i) e hpos he hfx hcl).
      have eqj : q - 1 - (q - S i) = i by lia.
      rewrite eqj in h. exact h.
  - rewrite /mvp_original_field hocc mvp_view_of_term_target.
    exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_rename_on g0 kn tg mt caps #|md.(ind_bodies)|)
      (src_occb_ok _ _ _ _ htg)).
Qed.

(* G7e (E4): the types of the compiled fields do not depend on the sort
   annotations of the field list. *)
Lemma mvp_fields_types t u oo f res : forall (T T' : context) q0, map decl_type T = map decl_type T' ->
  map decl_type (nested_constructor_fields t u oo (mvp_fields f q0 T res)) =
  map decl_type (nested_constructor_fields t u oo (mvp_fields f q0 T' res)).
Proof.
  induction T as [|d T IH]; intros [|d' T'] q0 e; try discriminate; [reflexivity|].
  cbn in e. injection e as e1 e2.
  cbn [mvp_fields nested_constructor_fields map vass decl_type]. rewrite e1. now rewrite (IH T' _ e2).
Qed.

Lemma tau_sfields_corr L : forall q R Es Et res,
  (forall i d, nth_error L i = Some d -> nth_error Tc (q + i) = Some d) ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) -> (forall i, Et (q + i) ≡ penv gt w mt Bs i) ->
  tau_env_rel R Es Et ->
  tau_fields_okb tg mt q R (nested_constructor_fields tg (mvp_instance md) o
    (mvp_fields (mvp_original_field rest kn tg md fo) q L res)) (map rn c.(cstr_indices)) = true ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb rest kn tg fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  sfields_corr gt tg mt xpredT v [] caps Bs gs [] kn q L
    (nested_constructor_fields tg (mvp_instance md) o (mvp_fields (mvp_original_field rest kn tg md fo) q L res))
    c.(cstr_indices) (map rn c.(cstr_indices)) Es Et.
Proof.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have eu : ind_universes mt = Monomorphic_ctx by (rewrite -mono; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have Bsl : #|Bs| = ind_npars mt by rewrite hnpt.
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rewrite eu.
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  induction L as [|d L IH]; intros q R Es Et res hL hEs hEt rel okb capinv.
  - cbn [mvp_fields nested_constructor_fields sfields_corr]. cbn [mvp_fields nested_constructor_fields tau_fields_okb] in okb.
    rewrite map_map. apply ST.map_eqS. intros t ht.
    destruct (andb_prop _ _ (proj1 (forallb_forall _ _) okb (rn t) (in_map _ _ _ ht))) as [hnoR hfree].
    have hso := mvp_indices_okb_spec kn tg md idx b c t hb hc ht.
    refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_rename_on g0 kn tg mt caps #|md.(ind_bodies)|)
      (src_occb_ok _ _ _ _ hso)) _).
    refine (trans (tau_free_interp g0 tg mt caps [] v _ _ Es hfree) _).
    exact (tau_noR_interp gt w R _ Es Et hnoR rel).
  - cbn [mvp_fields nested_constructor_fields sfields_corr decl_type vass].
    cbn [mvp_fields nested_constructor_fields tau_fields_okb decl_type vass] in okb.
    set (tt := nested_field_target tg (mvp_instance md) o (mvp_original_field rest kn tg md fo q (decl_type d))) in *.
    destruct (andb_prop _ _ okb) as [okd okr].
    have hq : nth_error Tc q = Some d. { have h := hL 0 d eq_refl. now rewrite Nat.add_0_r in h. }
    pose proof (e1 := tau_field_corr q d Es hq hEs capinv).
    pose proof (e2 := tau_field_interp g0 hg0 tg mt caps nopi cnt pars [] v utl Bs Bsl q R Es Et tt okd hEt rel).
    split; [split|].
    + unfold sfield_sem. revert e2.
      destruct (classify_ifield _ _ _ _ _ tt); intros e2; first [exact (trans e1 e2)|exact e2].
    + intros Δ ind' u' args' s' hdec hm.
      have hin : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hq).
      destruct (tau_rec_arg_facts b c d Δ ind' u' args' s' hb hc hin hdec hm) as [hlt [hargs [hocc hso]]].
      have ett : tt = rn (decl_type d).
      { unfold tt. rewrite /mvp_original_field hocc mvp_view_of_term_target. reflexivity. }
      destruct (decompose_prods_rename (mvp_rename kn tg) _ _ _ _ _ hdec) as [Δ' [hdec' hlen]].
      fold rn in hdec'. rewrite -ett in hdec'.
      destruct ind' as [m' i']. cbn in hm. subst m'.
      unfold rn in hdec'. cbn [nested_map_names] in hdec'.
      rewrite /nested_map_inductive /mvp_rename /= eqb_refl in hdec'.
      have okd2 := okd. unfold tau_field_okb in okd2. cbv zeta in okd2. apply andb_prop in okd2 as [noR okd'].
      revert okd'.
      destruct (classify_ifield _ _ _ _ _ tt) as [j it| |] eqn:kind; intros okd'.
      * destruct (classify_irec_spec _ _ _ _ _ _ _ _ kind) as [ett' _].
        rewrite ett' in hdec'. cbn [PCUICInductiveRenaming.decompose_prods] in hdec'.
        assert (hΔ := f_equal (fun x => fst (fst x)) hdec'). cbn [fst] in hΔ.
        assert (hT := f_equal (fun x => snd (fst x)) hdec'). cbn [fst snd] in hT.
        injection hT as hji hu ha.
        rewrite -hΔ in hlen. cbn in hlen.
        split; [rewrite -hlen; reflexivity|]. split; [cbn; rewrite -hji; reflexivity|].
        assert (ea : map (interp gs w Es) args' ≡ map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) args')).
        { rewrite map_map. apply ST.map_eqS. intros a0 ha0.
          have hs0 : src_occb kn tg #|md.(ind_bodies)| a0.
          { have hT' := decompose_prods_noocc tg _ _ _ _ _ (proj1 (andb_prop _ _ hso)) hdec. cbn in hT'.
            move: hT' => /andP [_ /forallb_forall /(_ a0 ha0) ht].
            rewrite /src_occb ht /=. apply (ind_occ_ok_impl (fun i => negb (kn == i.(inductive_mind)))).
            - intros [mi ii] hi. rewrite /kn_bounded /=. cbn in hi.
              destruct (eqb_spec mi kn) as [->|]; [by rewrite eqb_refl in hi|reflexivity].
            - apply no_ind_occ_ok. move: hargs => /forallb_forall. now apply. }
          exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_rename_on g0 kn tg mt caps #|md.(ind_bodies)|)
            (src_occb_ok _ _ _ _ hs0)). }
        unfold mvp_rename in ea. rewrite -ha map_app in ea.
        assert (eB : map (interp g' w Es) (container_args (ind_npars mt) q) ≡ Bs).
        { have h := @iblock_args_interp cf gt tg mt xpredT sht [] v Es Bs q Bsl hEs.
          unfold container_args in h |- *. rewrite map_map in h. rewrite map_map. exact h. }
        assert (eit : map (interp g' w Es) it ≡ map (interp gt w Et) it).
        { refine (trans (tau_free_interp_map g0 tg mt caps [] v _ it Es okd') _).
          apply ST.map_eqS. intros a0 ha0. apply (tau_noR_interp gt w R a0 Es Et); [|exact rel].
          unfold tau_noR in noR |- *. apply forallb_forall. intros r hr.
          have h := proj1 (forallb_forall _ _) noR r hr. rewrite ett' in h. cbn in h.
          rewrite forallb_app in h. apply andb_prop in h as [_ h].
          exact (proj1 (forallb_forall _ _) h a0 ha0). }
        refine (trans ea _).
        exact (trans (fequal (fun l => l ++ map (interp g' w Es) it) eB) (fequal (fun l => Bs ++ l) eit)).
      * discriminate okd'.
      * unfold tau_free in okd'.
        have h := decompose_prods_wfm_head _ _ _ _ _ _ _ _ _ okd' hdec'.
        cbn in h. rewrite eqb_refl in h. discriminate h.
    + intros a a' link.
      apply (IH (S q) (tau_bump (tau_field_recb tg mt q tt) R) (scons a' Es) (scons a Et) res).
      * intros i d' hi. have h := hL (S i) d' hi. now rewrite -plus_n_Sm in h.
      * intros i. exact (hEs i).
      * intros i. exact (hEt i).
      * apply tau_env_rel_scons; [exact rel|]. intros hrec. unfold tau_field_recb in hrec.
        unfold sfield_link in link. revert hrec link.
        destruct (classify_ifield _ _ _ _ _ tt); intros hrec link; try discriminate. exact (fstS link).
      * exact okr.
      * intros p e hp hpe hfix hcl. destruct (Nat.eq_dec p q) as [->|ne'].
        -- rewrite hq in hpe. injection hpe as <-.
           have e0 : S q - 1 - q = 0 by lia. rewrite e0. cbn [scons].
           destruct (andb_prop _ _ hfix) as [hnokn hnone].
           destruct (mvp_occurrence rest kn tg fo q (decl_type d)) as [ik|] eqn:hocc; [discriminate|].
           have ett : tt = rn (decl_type d) by rewrite /tt /mvp_original_field hocc mvp_view_of_term_target.
           destruct (tau_field_facts q d hq) as [_ htg]. destruct (andb_prop _ _ htg) as [hnotg _].
           have hno := no_ind_occ_mvp_rename_target kn tg _ hnokn hnotg.
           unfold sfield_link in link. rewrite ett in link.
           rewrite (no_ind_occ_fixed tg xpredT _ _ q _ hno) in link.
           pose proof (h := transpS (fun X => X ∈ _) (sym (fstS link)) (sndS link)).
           refine (transpS (fun X => a' ∈ X) _ h).
           apply (interp_noccur gt w _ xpredT); [|intros i hi; discriminate].
           intros k _. rewrite noccur_between_nested_map_names. apply closedn_noccur_between.
           apply (closed_upwards (k := 0)); [exact hcl|lia].
        -- have hp' : p < q by lia.
           have e0 : S q - 1 - p = S (q - 1 - p) by lia. rewrite e0. cbn [scons].
           exact (capinv p e hp' hpe hfix hcl).
Qed.

End TCtor.


(** ** Parameters and the inductive semantics (G6b) *)

Context (hpa : forallb is_assumption md.(ind_params)) (hnp : md.(ind_npars) = np).

Lemma tau_ptel_target : ptel mt = ptel md.
Proof. rewrite /ptel /mt. cbn [mvp_compile nested_declaration_block ind_params]. now rewrite (mvp_params_context md hpa). Qed.

Lemma tau_penv_transfer pv j : penv gs w md pv j ≡ penv gt w mt pv j.
Proof.
  unfold penv. rewrite tau_ptel_target. apply ST.tenv_assumptions; [| |reflexivity]; rewrite /ptel forallb_rev; exact hpa.
Qed.

Section TBody.
Context (i : nat) (b : one_inductive_body) (hb : nth_error md.(ind_bodies) i = Some b)
  (Bs : list ZFSet) (hl : #|Bs| = np) (fit : pars_fit gt mt w Bs).
Let b' := nested_declaration_body tg (mvp_instance md) #|mvp_originals rest kn tg md| (mvp_params md) i
  (mvp_original_body rest kn tg md b).

Lemma tau_body_target : nth_error mt.(ind_bodies) i = Some b'.
Proof. exact (mvp_compile_original_body rest kn tg md i b hb). Qed.

Lemma tau_sctors_corr : sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) b'.(ind_ctors).
Proof.
  have hbin : In b md.(ind_bodies) := nth_error_In _ _ hb.
  have hb'in : In b' mt.(ind_bodies) := nth_error_In _ _ tau_body_target.
  destruct (andb_prop _ _ blk) as [_ hblk].
  have hctors := proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) hblk b' hb'in).
  revert hctors.
  cbn [b' nested_declaration_body ind_ctors mvp_original_body nbv_constructors nbv_sort].
  rewrite map_map.
  set (F := fun x : constructor_body => nested_declaration_constructor tg (mvp_instance md)
    #|mvp_originals rest kn tg md| (mvp_params md) i (ind_sort b) (mvp_original_constructor rest kn tg md x)).
  intros hctors.
  assert (gen : forall Cs, (forall x, In x Cs -> In x b.(ind_ctors)) ->
    sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn Cs (map F Cs)); [|exact (gen _ (fun x h => h))].
  induction Cs as [|c Cs IH]; intros hsub; cbn [map sctors_corr]; [constructor|].
  split; [|apply IH; intros x hx; apply hsub; now right].
  have hc : In c b.(ind_ctors) by (apply hsub; now left).
  have okb := hctors (F c) (in_map F _ _ hc).
  set (c' := F c) in *.
  have eargs : List.rev c'.(cstr_args) = nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args)))) 0
      (mvp_orig_sorts rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
  { by rewrite /c' /= List.rev_involutive. }
  (* G7e (E4): only the sort annotations of the occurrence fields differ
     from the source field list; the semantic checks read the types. *)
  have etys := mvp_fields_types tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))))
    (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices)) _ _ 0
    (mvp_orig_sorts_types rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
  have eidx : c'.(cstr_indices) = map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices).
  { rewrite /c' /= ST.nested_fields_result skipn_app skipn_all2; [by rewrite mvp_params_at_length /mvp_params List.length_rev length_map|].
    by rewrite mvp_params_at_length /mvp_params List.length_rev length_map Nat.sub_diag skipn_0. }
  rewrite eargs eidx in okb |- *.
  erewrite tau_fields_okb_types in okb; [|exact etys].
  eapply sfields_corr_types; [exact (eq_sym etys)|].
  apply (tau_sfields_corr b hbin c hc Bs hl fit (List.rev c.(cstr_args)) 0 [] _ _ _).
  - intros j d hj. exact hj.
  - intros j. exact (tau_penv_transfer Bs j).
  - intros j. reflexivity.
  - apply tau_env_rel_nil. intros j. exact (tau_penv_transfer Bs j).
  - exact okb.
  - intros p e hp. exfalso. lia.
Qed.

Theorem tau_ind_sem_transfer Is : Sort.is_propositional b.(ind_sort) = false -> caps i = 0 ->
  tau_img gt tg mt xpredT caps [] v Bs i Is ≡ ind_sem gs md b [] v (Bs ++ Is).
Proof.
  intros hsort ci.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have dt : declared_minductive Σt tg mt by (rewrite /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rewrite -mono; reflexivity).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rewrite eu; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have Bsl : #|Bs| = ind_npars mt by rewrite hnpt.
  have Asl : #|Bs| = ind_npars md by rewrite hnp.
  refine (tau_source_realization Σt gt modeled wft tg mt xpredT sht dt φ v valid [] instt caps nopi Bs Bsl fit
    gs md [] Bs Asl i b b' tau_body_target eq_refl ci hsort _ kn Is tau_sctors_corr).
  intros k c hk.
  have hbin : In b md.(ind_bodies) := nth_error_In _ _ hb.
  have hc : In c b.(ind_ctors) := nth_error_In _ _ hk.
  move: deps => /forallb_forall /(_ _ hbin) /forallb_forall /(_ _ hc) hdeps.
  have hass := mvp_depsb_assumptions _ _ _ _ _ _ _ hdeps.
  split; [exact (proj1 (forallb_assumption_spec _) hass)|].
  apply ST.context_assumptions_forallb. rewrite -forallb_rev. exact hass.
Qed.

End TBody.

End TContainer.

End TauSource.
End ModelNestedTauSource.
