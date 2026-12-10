(** * Run 86 (D85-2): a sound decidable index check for born containers with indices

    The born index-instance check [mvp_born_ixb] of [NestedMvpBornChecks]
    refuses every born container with indices.  On the real environment the
    index arguments of a born reference are arbitrary terms ([rev _ (..)],
    [snoc _ x y], [array_value _ (tRel i)], constructors, variables), so a
    "variables only" check is too weak; but the index telescopes of the
    born keys are assumption telescopes of source types ([context],
    [list term], [term], ...).  The check below types the index arguments
    against the key-instantiated index telescope [mvp_key_indices k' bc] in
    a given (target) context [Γ] with the certified application-aware
    inference [mvp_inst_check_app] (no conversion, syntactic comparisons),
    plus universe-freeness side conditions.  Its soundness is the
    [ctx_inst] hypothesis of [copy_ref_typed_g], so the born copy reference
    is typed with general indices ([born_copy_ref_typed_ix]), which
    generalises [born_copy_ref_typed] (the case [bc'.(ind_indices) = []]).

    The context [Γ] is a parameter: the walk instantiates it with the copy
    context of the field ([params ,,, captures ,,, earlier copy fields]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornTyping NestedMvpConv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** The index arguments of a born reference: the last [nind] arguments
    (after the captured variables and the moved arguments). *)
Definition mvp_born_ixargs (nind : nat) (idx : list term) : list term :=
  skipn (#|idx| - nind) idx.

Section IxCheck.
Context {orc : mvp_orc}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

(** The check: the index arguments are inferred to have exactly the types of
    the key-instantiated index telescope, which is an assumption telescope. *)
Definition mvp_born_ixcb (ue : option LevelSet.t) (Γ : context) (k' : mvp_key) (bc : one_inductive_body)
  (idx : list term) : bool :=
  let ts := mvp_born_ixargs #|bc.(ind_indices)| idx in
  let Δ := List.rev (mvp_key_indices k' bc) in
  mvp_inst_check_app lk oki Γ ts Δ && forallb (mvp_ufreeb ue) ts &&
  forallb (fun d => mvp_ufreeb ue d.(decl_type)) Δ.

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Theorem mvp_born_ixcb_sound ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) Γ k' bc idx :
  mvp_born_ixcb ue Γ k' bc idx -> wf_local Σ Γ ->
  ctx_inst (typing Σ) Γ (mvp_born_ixargs #|bc.(ind_indices)| idx) (List.rev (mvp_key_indices k' bc)).
Proof.
  rw /mvp_born_ixcb. move=> /andP [/andP [hc hts] hΔ] hw.
  have hu1 : forallb (wf_universes Σ) (mvp_born_ixargs #|bc.(ind_indices)| idx).
  { apply forallb_forall. intros t ht. move/forallb_forall: hts => /(_ t ht).
    exact (mvp_ufreeb_wf Σ ue t hue). }
  have hu2 : forallb (fun d => wf_universes Σ d.(decl_type)) (List.rev (mvp_key_indices k' bc)).
  { apply forallb_forall. intros d hd. move/forallb_forall: hΔ => /(_ d hd).
    exact (mvp_ufreeb_wf Σ ue _ hue). }
  eapply ctx_inst_impl; [exact (mvp_inst_check_app_sound lk oki Σ hlk hoki Γ _ _ hc hw hu1 hu2)|].
  intros t T [ht _]. exact ht.
Qed.

End IxCheck.

(** The born copy reference with general indices. *)
Section BornTypingIx.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : mvp_btab).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
(* Run 117 (T3 / D116-3): the conversion oracle of the index test is a
   parameter, with its soundness [mvp_cvx_sound] (NestedMvpCtorTyping.v);
   both implicit, the instance [mvp_copy_cv D] being found by a hint. *)
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hpa : forallb is_assumption md.(ind_params)).

(** As [born_copy_ref_typed], with index arguments [idx] typed against the
    key-instantiated index telescope. *)
Lemma born_copy_ref_typed_ix ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) k' cmd' b0 bc'
  (hin : In k' (mvp_bkeys T)) (hc : mvp_container D k' = Some cmd')
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (mvp_bcaps T k') k' cmd' = true)
  (hb : nth_error cmd'.(ind_bodies) b0 = Some bc')
  (hix : mvp_copy_ix_wb mvp_wx cvx ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context) args idx
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (ha : All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) args (mvp_bcaps T k'))
  (hi : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx (List.rev (mvp_key_indices k' bc'))) :
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k' + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ (args ++ idx)) : tSort (mvp_cap_sort (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  pose proof (fun b1 bc1 h => @mvp_block_T_body hxf D kn target md ft univs ik keys T k' cmd' b1 bc1 hin hc h) as hcpb.
  exact (copy_ref_typed_g Σ0 kn target md cps wfΣ0 hud onI hpa ue hue k' cmd' hc hcons (mvp_bcaps T k') mt hargs
    (mvp_base_in D (mvp_bkeys T) k') hcpb Ξ b0 bc' args idx hb hix hs hw ha hi).
Qed.

(** With the index check of [mvp_born_ixcb] run in the copy context, at
    the lookup of [Σt]. *)
Theorem born_copy_ref_typed_ixc ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) k' cmd' b0 bc'
  (hin : In k' (mvp_bkeys T)) (hc : mvp_container D k' = Some cmd')
  (hcons : consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (mvp_bcaps T k') k' cmd' = true)
  (hb : nth_error cmd'.(ind_bodies) b0 = Some bc')
  (hix : mvp_copy_ix_wb mvp_wx cvx ue D k' bc')
  (hs : wf_sort Σ bc'.(ind_sort)@[k'.1.2]) (Ξ : context) args idx
  (hw : wf_local Σt (md.(ind_params) ,,, Ξ))
  (ha : All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) args (mvp_bcaps T k'))
  (hck : mvp_born_ixcb (lookup_env Σt.1) mvp_mono_inst ue (md.(ind_params) ,,, Ξ) k' bc' idx) :
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k' + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ (args ++ mvp_born_ixargs #|bc'.(ind_indices)| idx))
    : tSort (mvp_cap_sort (mvp_bcaps T k') k'.1.2 cmd' bc'.(ind_sort)@[k'.1.2]).
Proof.
  apply (born_copy_ref_typed_ix ue hue k' cmd' b0 bc' hin hc hcons hargs hb hix hs Ξ args _ hw ha).
  refine (mvp_born_ixcb_sound (lookup_env Σt.1) mvp_mono_inst Σt (fun _ => eq_refl) _ ue hue _ k' bc' idx hck hw).
  intros ud u h _. exact (mvp_mono_inst_sound Σt ud u h).
Qed.

End BornTypingIx.

(** ** The whole index instance of a key-only born reference, up to conversion

    In the key-only walk ([NestedMvpBornIxK]) a born reference carries
    [idx = captures ++ moved ++ raw index arguments], and the copy body
    ([mvp_copy_body_bixk]) has captures [mvp_bcaps T k'] and indices
    [mvp_copy_indices k' bc].  The run 86 probes (D4-D6) show that the raw
    index arguments only type against that telescope up to delta conversion
    ([context] versus [list context_decl], [mfixpoint _ _] versus
    [list (def _)]), so the check uses the conversion-aware instance check
    [mvp_inst_check_cvi] with an oracle [cv]; any oracle with
    [mvp_cv_sound] (e.g. [mvp_cv_ext], [mvp_cv_d2]) gives the [ctx_inst]
    the copy reference typing consumes. *)
Definition mvp_bixk_ixtele (T : mvp_btab) (k' : mvp_key) (bc : one_inductive_body) : context :=
  List.rev (nested_binders_context (mvp_bcaps T k' ++ mvp_copy_indices k' bc)).

Section IxCvCheck.
Context {orc : mvp_orc}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (cv : context -> Sort.t -> term -> term -> bool).

Definition mvp_born_ixcvb (ue : option LevelSet.t) (Γ : context) (T : mvp_btab) (k' : mvp_key)
  (bc : one_inductive_body) (idx : list term) : bool :=
  let Δ := mvp_bixk_ixtele T k' bc in
  mvp_inst_check_cvi lk oki cv Γ idx Δ && forallb (mvp_ufreeb ue) idx &&
  forallb (fun d => mvp_ufreeb ue d.(decl_type)) Δ.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}
  (hcv : mvp_cv_sound Σ cv).

Theorem mvp_born_ixcvb_sound ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) Γ T k' bc idx :
  mvp_born_ixcvb ue Γ T k' bc idx -> wf_local Σ Γ ->
  ctx_inst (typing Σ) Γ idx (mvp_bixk_ixtele T k' bc).
Proof.
  rw /mvp_born_ixcvb. move=> /andP [/andP [hc hts] hΔ] hw.
  have hu1 : forallb (wf_universes Σ) idx.
  { apply forallb_forall. intros t ht. move/forallb_forall: hts => /(_ t ht).
    exact (mvp_ufreeb_wf Σ ue t hue). }
  have hu2 : forallb (fun d => wf_universes Σ d.(decl_type)) (mvp_bixk_ixtele T k' bc).
  { apply forallb_forall. intros d hd. move/forallb_forall: hΔ => /(_ d hd).
    exact (mvp_ufreeb_wf Σ ue _ hue). }
  eapply ctx_inst_impl;
    [exact (mvp_inst_check_cvi_sound lk oki Σ wfΣ hlk hoki cv hcv Γ _ _ hc hw hu1 hu2)|].
  intros t U [ht _]. exact ht.
Qed.

End IxCvCheck.
