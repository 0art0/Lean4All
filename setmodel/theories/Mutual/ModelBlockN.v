(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShapeInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelFixType
  ConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape.
From MetaRocq.PCUIC Require Import PCUICAstUtils PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import ModelGlobal ModelBlocks ModelAccPos SupportedSpec SupportedPositivity.

(** * Nested-aware block records, in parallel (run 242, T2)

    [postel_n] is [postel] with one more constructor, [ptn_nest]: a field
    whose type carries accessibility data ([ModelAccPos.apos]) in the genv
    the block is interpreted over, for every bound in [𝕍 n].  (Run 243: the
    parallel record [block_ok_n] of run 242 is gone; [GM.block_ok] itself now
    carries positivity semantically, as [ctor_mono].)
    [postel_n_of_cpc] reads [postel_n] off the default criterion
    ([comparison_positive_constructor]) for a constructor telescope whose
    [let] bodies are block-free, from the two semantic premises of
    [ModelAccPos.acc_of_cpa].  No existing statement is changed. *)
Module ModelBlockN (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlocks.ModelBlocks Z C.
Include ModelAccPosF Z.
Import L.
Set Default Goal Selector "!".

Inductive postel_n (kn : kername) (mdecl : mutual_inductive_body) (i : nat) (n : nat) (g0 : genv) :
    list context_decl -> term -> Type :=
| ptn_nil (Σ : global_env_ext) Γ t :
    (forall ind u args, t = tInd ind u args -> All (fun occurrence_term => MRSquash.Box (no_block_occ kn Γ occurrence_term)) args) ->
    postel_n kn mdecl i n g0 [] t
| ptn_ass Γ d T t : d.(decl_body) = None -> mpos_arg kn mdecl Γ d.(decl_type) ->
    postel_n kn mdecl i n g0 T t -> postel_n kn mdecl i n g0 (d :: T) t
| ptn_nest d T t : d.(decl_body) = None ->
    (forall bnd, (forall j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd d.(decl_type)) ->
    postel_n kn mdecl i n g0 T t -> postel_n kn mdecl i n g0 (d :: T) t
| ptn_def d b T t : d.(decl_body) = Some b -> no_ind_occ kn b ->
    postel_n kn mdecl i n g0 (subst_telescope [b] 0 T) (subst [b] #|T| t) -> postel_n kn mdecl i n g0 (d :: T) t.

Lemma postel_n_of_postel kn mdecl i n g0 T t :
  postel kn mdecl i T t -> postel_n kn mdecl i n g0 T t.
Proof.
  induction 1 as [Σ Γ t hp|Γ d T t hb ha _ IH|d b T t hb free _ IH].
  - exact (ptn_nil _ _ _ _ _ Σ Γ t hp).
  - exact (ptn_ass _ _ _ _ _ Γ d T t hb ha IH).
  - exact (ptn_def _ _ _ _ _ d b T t hb free IH).
Qed.

(** ** Nested positivity gives semantic positivity, given a bridge (run 243)

    [postel_n_sub2] is [postel_sub2] for [postel_n]: the nested rule needs
    the nested field types to be interpreted monotonically ([hnest]).
    [nest_bridge] states that for the family genvs [gV] of a block; with it
    [ctor_mono_of_postel_n] gives the [GM.bo_pos] field of a nested block. *)
Section NestSub.
  Context (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (g0 g1 g2 : genv) (v : valuation).
  Context (hc : forall c u v', g1.(g_const) c u v' ≡ g2.(g_const) c u v').
  Context (ha : genv_agree (fun c => negb (kn == c)) g1 g2).
  Context (hk : forall ind args, ind.(inductive_mind) = kn ->
    g1.(g_ind) ind (abstract_ind_instance mdecl) v args ⊂
    g2.(g_ind) ind (abstract_ind_instance mdecl) v args).
  Context (hnest : forall T, (forall bnd, (forall j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd T) ->
    forall γ, interp g1 v γ T ⊂ interp g2 v γ T).

  Lemma postel_n_sub2 i T t :
    postel_n kn mdecl i n g0 T t -> forall ind u l, t = tInd ind u l -> forall γ bs,
      (tsat g1 v T γ bs -> tsat g2 v T γ bs) ∧
      map (interp g1 v (tenv g1 v T γ bs)) l ≡ map (interp g2 v (tenv g2 v T γ bs)) l.
  Proof.
    induction 1 as [Σ0 Γ t hp|Γ d T t hb hpa _ IH|d T t hb hac _ IH|d b T t hb free _ IH];
      intros ind u l -> γ bs.
    - split; [easy|]. cbn.
      have hl := hp ind u l eq_refl.
      apply (map_noocc_eq2 kn g1 g2 v hc ha).
      eapply All_impl; [exact hl|]. intros t ht. exact (no_block_occ_noocc _ _ _ (MRSquash.unbox ht)).
    - cbn. rw hb. destruct (IH ind u l eq_refl (scons (hd ∅ bs) γ) (tl bs)) as [h1 h2].
      split; [|exact h2]. intros [hx hs]. split; [|exact (h1 hs)].
      exact (pos_arg_sub2 kn mdecl g1 g2 v hc ha hk Γ _ hpa γ _ hx).
    - cbn. rw hb. destruct (IH ind u l eq_refl (scons (hd ∅ bs) γ) (tl bs)) as [h1 h2].
      split; [|exact h2]. intros [hx hs]. split; [|exact (h1 hs)].
      exact (hnest _ hac γ _ hx).
    - cbn. rw hb.
      destruct (IH ind u (map (subst [b] #|T|) l) eq_refl γ bs) as [h1 h2]. split.
      + intros h. apply (tsat_subst_tel _ v b T γ bs).
        apply h1. apply (tsat_subst_tel _ v b T γ bs). exact h.
      + assert (hcc : forall g, map (interp g v (tenv g v (subst_telescope [b] 0 T) γ bs))
                                 (map (subst [b] #|T|) l) ≡
                            map (interp g v (tenv g v T (scons (interp g v γ b) γ) bs)) l).
        { intros g. rw map_map. clear h1 h2 IH. induction l as [|t l IHl]; [reflexivity|].
          exact (fequal2 (fun x y => x :: y) (interp_subst_tel_concl (fun _ => ∅) _ _ _ _ _ _ _) IHl). }
        exact (trans (sym (hcc _)) (trans h2 (hcc _))).
  Qed.
End NestSub.

(** The remaining semantic premise for a nested block: the field types that
    are accessible at level [n] grow with the family the block is
    interpreted by. *)
Definition nest_bridge (n : nat) (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) : SProp :=
  forall R R' w, vfam_le R R' ->
    forall T, (forall bnd, (forall j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd T) ->
    forall γ, interp (gV g0 kn mdecl R) w γ T ⊂ interp (gV g0 kn mdecl R') w γ T.

Lemma ctor_mono_of_postel_n n g0 kn mdecl
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hb : nest_bridge n g0 kn mdecl)
  (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel_n kn mdecl j n g0 (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)) :
  ctor_mono g0 kn mdecl.
Proof.
  apply ctor_mono_of_all.
  exact (ctor_mono_of_tel g0 kn mdecl hnpars (fun R R' w j idecl k cdecl hR hj hk =>
    postel_n_sub2 kn mdecl n g0 (gV g0 kn mdecl R) (gV g0 kn mdecl R') w (fun _ _ _ => eqS_refl _)
      (gV_agree g0 kn mdecl R R') (gV_sub g0 kn mdecl R R' w hR) (hb R R' w hR) j _ _
      (hpos j idecl k cdecl hj hk))).
Qed.

(** Run 245: the bridge below a bound [B].  Unlike [nest_bridge] it can
    hold for a container that checks its parameter's level: the families
    below [B] have small fibres (design note R245). *)
Definition nest_bridge_below (n : nat) (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body)
    (B : vfam) : SProp :=
  forall R R' w, vfam_le R R' -> vfam_le R' B ->
    forall T, (forall bnd, (forall j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd T) ->
    forall γ, interp (gV g0 kn mdecl R) w γ T ⊂ interp (gV g0 kn mdecl R') w γ T.

Lemma ctor_mono_below_of_postel_n n g0 kn mdecl B
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hb : nest_bridge_below n g0 kn mdecl B)
  (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel_n kn mdecl j n g0 (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)) :
  ctor_mono_below g0 kn mdecl B.
Proof.
  exact (ctor_mono_below_of_tel g0 kn mdecl hnpars B (fun R R' w j idecl k cdecl hR hRB hj hk =>
    postel_n_sub2 kn mdecl n g0 (gV g0 kn mdecl R) (gV g0 kn mdecl R') w (fun _ _ _ => eqS_refl _)
      (gV_agree g0 kn mdecl R R') (gV_sub g0 kn mdecl R R' w hR) (hb R R' w hR hRB) j _ _
      (hpos j idecl k cdecl hj hk))).
Qed.

(** Constructor telescopes whose [let] bodies are block-free. *)
Definition nested_tel (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) Δ.

Lemma nested_tel_of_plain kn Δ : plain_tel kn Δ -> nested_tel kn Δ.
Proof.
  unfold plain_tel, nested_tel. induction 1 as [|d Δ [h1 _] _ IH]; constructor; [exact h1|exact IH].
Qed.

Lemma nested_tel_subst kn b k Δ :
  no_ind_occ kn b -> nested_tel kn Δ -> nested_tel kn (subst_context [b] k Δ).
Proof.
  intros free. induction Δ as [|d Δ IH]; intros plain; [constructor|].
  inversion plain as [|? ? body rest]; subst.
  rw subst_context_snoc. constructor; [|exact (IH rest)].
  destruct d as [na [value|] A sd]; cbn in *; [|reflexivity].
  apply no_ind_occ_subst; [cbn; now rw free|exact body].
Qed.

Section OfCriterion.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (kn : kername)
  (mdecl : mutual_inductive_body) (n : nat) (g0 : genv).
Context (hred : forall bnd, red_sem g0 kn bnd Σ).
Context (hnest : forall bnd Γ ind u args, inductive_mind ind <> kn ->
     comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ (tInd ind u args) ->
     forall v γ, nest_sem n (opT g0 kn bnd v γ (tInd ind u args))).

Lemma postel_n_of_cpc i m : forall Γ Δ s t, #|Δ| = m -> nested_tel kn Δ ->
  comparison_positive_constructor (convSpec0 typing) Σ kn mdecl i Γ (it_mkProd_or_LetIn Δ s t) ->
  postel_n kn mdecl i n g0 (List.rev Δ) t.
Proof.
  induction m as [m IH] using (well_founded_induction_type Wf_nat.lt_wf). intros Γ Δ s t hm hpl h.
  destruct Δ as [|d Δ'] using rev_ind.
  - apply (ptn_nil _ _ _ _ _ Σ Γ t). intros ind u args ->. now inversion h.
  - rw List.rev_app_distr. cbn [List.rev app].
    rw it_mkProd_or_LetIn_app in h. cbn in h. unfold mkProd_or_LetIn in h.
    rw length_app in hm. cbn in hm.
    pose proof (proj1 (Forall_app _ _ _ hpl)) as hpl'.
    pose proof (Forall_inv (proj2 (Forall_app _ _ _ hpl))) as hd1. cbv beta in hd1.
    destruct (decl_body d) as [b|] eqn:hb.
    + inversion h as [| | ? ? ? ? ? ? h']; subst.
      rw subst_it_mkProd_or_LetIn in h'. cbn in h'.
      apply (ptn_def _ _ _ _ _ d b); [exact hb|exact hd1|].
      rw subst_telescope_subst_context List.length_rev. rw Nat.add_0_r in h'.
      exact (IH #|Δ'| ltac:(lia) Γ _ _ _ (subst_context_length _ _ _)
               (nested_tel_subst _ _ _ _ hd1 hpl') h').
    + inversion h as [| ? ? ? ? ? ha h' |]; subst.
      apply (ptn_nest _ _ _ _ _ d); [exact hb| |exact (IH #|Δ'| ltac:(lia) _ Δ' _ t eq_refl hpl' h')].
      intros bnd _. exact (acc_of_cpa n g0 kn bnd Σ mdecl (hred bnd) (hnest bnd) _ _ ha).
Qed.
End OfCriterion.

(** ** Run 244: [nest_bridge] is false for a level-checking container

    [ctor_mono] and [nest_bridge] quantify over every pair of families
    [R ⊑ R'].  At the full family, a fibre of a non-propositional body is
    the whole bound [bbnd w j = 𝕍 (lvl w s)], which is not in [𝕍 m] for
    [m <= lvl w s] (Russell, [univ_not_in_le]; no foundation needed).  A
    container that only has values at parameters in [𝕍 m] — every
    recursive block of the model, whose fibres check the parameter
    telescope ([rec_block_params]) — is then not monotone between the
    empty and the full family ([checked_container_not_mono]).  The test
    [ModelBlockNTests.rose_nest_bridge_false] instantiates this for the
    rose field [list rose].  Design note [design/R244-nested-env.md]. *)
Lemma univ_sub_le a b : b <= a -> 𝕍 b ⊂ 𝕍 a.
Proof.
  induction 1 as [|a _ IH]; [intros x hx; exact hx|].
  intros x hx. exact (ZFuniv_trans (S a) x (𝕍 a) (IH x hx) (ZFuniv_hierarchy a)).
Qed.

(** A set containing [𝕍 a] is not in [𝕍 b] for [b <= a] (Russell). *)
Lemma univ_not_in_le a b X : b <= a -> 𝕍 a ⊂ X -> X ∈ 𝕍 b -> FalseS.
Proof.
  intros hle hX h.
  pose (Rs := { x ϵ X ∣ x ∈ x -> FalseS }).
  assert (hR : Rs ∈ X).
  { apply hX, (univ_sub_le a b hle).
    apply (sub_in_univ b Rs X); [|exact h]. intros x hx. apply ZFincomp in hx. exact (fstS hx). }
  assert (hn : Rs ∈ Rs -> FalseS).
  { intros hx. pose proof hx as hx'. apply ZFincomp in hx'. exact (sndS hx' hx). }
  apply hn. apply ZFincomp. split; [exact hR|exact hn].
Qed.

Lemma checked_container_not_mono (g0 : genv) ind u w idx m P0 P1 y
  (hpar : forall P z, z ∈ g0.(g_ind) ind u w (P :: idx) -> P ∈ 𝕍 m)
  (hy : y ∈ g0.(g_ind) ind u w (P0 :: idx)) (hbig : P1 ∈ 𝕍 m -> FalseS) :
  g0.(g_ind) ind u w (P0 :: idx) ⊂ g0.(g_ind) ind u w (P1 :: idx) -> FalseS.
Proof. intros hs. exact (hbig (hpar P1 y (hs y hy))). Qed.

Lemma rec_block_params g kn mdecl ind u w args y idecl
  (hg : genv_ok (block_base g kn mdecl))
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV (block_base g kn mdecl) kn mdecl R) w
                                (gV (block_base g kn mdecl) kn mdecl R') w (ptel mdecl))
  (hmono : ctor_mono (block_base g kn mdecl) kn mdecl) :
  block_noocc kn mdecl = false -> inductive_mind ind = kn ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  y ∈ (block_step g kn mdecl).(g_ind) ind u w args ->
  tsat (gV (block_base g kn mdecl) kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl))
    (subst_instance_valuation u w) (ptel mdecl) junk (firstn mdecl.(ind_npars) args).
Proof.
  intros hno hk hj hy. rw (block_step_rec g kn mdecl hno) in hy. cbn in hy. rw hk eqb_refl in hy.
  exact (fstS (sndS (fib_lfp_params _ kn mdecl hg hnpars hpar hmono _ _ idecl args y hj hy))).
Qed.

End ModelBlockN.
