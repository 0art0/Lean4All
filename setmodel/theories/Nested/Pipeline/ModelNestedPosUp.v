(* Distributed under the terms of the MIT license. *)
(** * Run 103 (D99-1): lifted recursive arguments in the positivity chain

    ModelRecursive.v now has the semantic case [mpos_up] (a universe lift
    of a positive argument is positive; [interp] erases [tUp]).  This file
    1. mirrors the structural readers over the larger lift-aware shape
       [prod_ind_shape_u] / [plain_tel_u] (SupportedPositivityUp.v):
       [positivity_step_shape_u], [positivity_reduction_shape_u],
       [mpos_of_positive_u] (top-level lift = [pos_arg_up]),
       [mpos_of_comparison_u] (top-level lift = [cpa_up] of the comparison
       criterion), [postel_of_u];
    2. connects the run-99 lifted field view ([nfu_up], NestedMvpBornUp.v)
       to the copy-block telescope positivity: a parallel constructor view
       [nested_constructor_view_u] whose fields are lifted-field views, its
       validity, the plain_tel_u shape of its fields, and
       [specialized_constructor_model_telescope_u] (the run-1
       [specialized_constructor_model_telescope] for lifted fields), with
       the embedding of the old view ([ncu_of_ncv]) preserving fields.
    No new hypothesis; [arity lifts] ([tUpA]) remain refused. *)
From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope
  ModelInductive ModelCase ModelSound ConsistencySpec SupportedSpec SupportedPositivity SupportedPositivityUp
  ModelRecursive NestedMutualSyntax NestedMutualDeclarations NestedMvpBornUp.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornUp.ModelNestedSyntax.

Module ModelNestedPosUp (Import Z : IZFU).
Module Import S := ModelNestedSyntax.ModelNestedSyntax Z.
Import S.M.

(** ** 1. Lift-aware structural readers *)

Lemma positivity_step_shape_u kn mdecl Σ Γ t u :
  positivity_step Σ Γ t u -> prod_ind_shape_u kn t ->
  prod_ind_shape_u kn u * (mpos_arg kn mdecl Γ u -> mpos_arg kn mdecl Γ t).
Proof.
  destruct 1; intros shape; cbn in shape; try discriminate;
    try solve [rw prod_ind_shape_u_mkApps_fix in shape; discriminate].
  split.
  - exact (prod_ind_shape_u_zeta kn na sB b B t T shape).
  - intros positive. now apply mpos_let.
Qed.

Lemma positivity_reduction_shape_u kn mdecl Σ Γ t u :
  positivity_reduction Σ Γ t u -> prod_ind_shape_u kn t ->
  prod_ind_shape_u kn u * (mpos_arg kn mdecl Γ u -> mpos_arg kn mdecl Γ t).
Proof.
  induction 1 as [t|t u v step rest IH]; intros shape.
  - split; [exact shape|trivial].
  - destruct (positivity_step_shape_u kn mdecl Σ Γ t u step shape) as [hu back].
    destruct (IH hu) as [hv back']. split; [exact hv|].
    intros positive. exact (back (back' positive)).
Qed.

Lemma mpos_of_positive_u {Σ kn mdecl Γ t} :
  positive_cstr_arg Σ kn mdecl Γ t ->
  no_ind_occ kn t || prod_ind_shape_u kn t -> mpos_arg kn mdecl Γ t.
Proof.
  induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH
                 |Γ na sA sB ty ty' hty _ IH|Γ ty ty' hr _ IH|Γ s s' ty _ IH]; intros hpre.
  - apply mpos_closed. unfold no_block_occ in hty. now rtoProp.
  - apply (mpos_concl _ _ _ _ _ idecl); [exact hl| |exact hat].
    eapply All_impl; [exact hall|]. intros x [hx]. unfold no_block_occ in hx. now rtoProp.
  - destruct (no_ind_occ kn (tLetIn na s b ty ty' T)) eqn:h; [exact (mpos_closed _ _ _ _ h)|].
    apply mpos_let, IH. apply orb_true_iff. right.
    apply prod_ind_shape_u_zeta with (na := na) (s := s) (A := ty) (T := T).
    exact hpre.
  - destruct (no_ind_occ kn (tProd na sA sB ty ty')) eqn:h; [exact (mpos_closed _ _ _ _ h)|].
    apply mpos_ass; [unfold no_block_occ in hty; now rtoProp|]. apply IH.
    cbn in hpre. now rw hpre orb_true_r.
  - destruct (no_ind_occ kn ty) eqn:h; [exact (mpos_closed _ _ _ _ h)|]. cbn in hpre.
    change (positivity_reduction Σ Γ ty ty') in hr.
    destruct (positivity_reduction_shape_u _ mdecl _ _ _ _ hr hpre) as [shape back].
    apply back, IH. apply orb_true_iff. now right.
  - (* top-level lift: [pos_arg_up] read by [mpos_up] *)
    destruct (no_ind_occ kn (tUp s s' ty)) eqn:h; [exact (mpos_closed _ _ _ _ h)|].
    apply mpos_up, IH. cbn in h, hpre |- *. apply orb_true_iff. right. exact hpre.
Qed.

Lemma mpos_of_comparison_u {cf : checker_flags} {Σ kn mdecl Γ t} :
  comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ t ->
  no_ind_occ kn t || prod_ind_shape_u kn t -> mpos_arg kn mdecl Γ t.
Proof.
 revert Γ t. fix IH 3. intros Γ t positive hpre.
 destruct (no_ind_occ kn t) eqn:absent; [exact (mpos_closed _ _ _ _ absent)|].
 cbn in hpre. depelim positive.
 - apply mpos_closed. unfold no_block_occ in i. now rtoProp.
 - eapply mpos_concl; [eassumption| |eassumption].
   eapply All_impl; [eassumption|]. intros x [hx]. unfold no_block_occ in hx. now rtoProp.
 - apply mpos_ass; [unfold no_block_occ in i; now rtoProp|].
   apply (IH _ _ positive). cbn in hpre. now rw hpre orb_true_r.
 - apply mpos_let. apply (IH _ _ positive). apply orb_true_iff. right.
   eapply prod_ind_shape_u_zeta; exact hpre.
 - change (positivity_reduction Σ Γ t reduct) in p.
   destruct (positivity_reduction_shape_u _ mdecl _ _ _ _ p hpre) as [shape back].
   apply back. apply (IH _ _ positive). apply orb_true_iff. now right.
 - contradiction.
 - cbn in hpre. apply eqb_eq in hpre. contradiction.
 - (* top-level lift: [cpa_up] read by [mpos_up] *)
   apply mpos_up. apply (IH _ _ positive). cbn in hpre. apply orb_true_iff. now right.
 - (* an arity lift is still refused *)
   discriminate hpre.
Qed.

Lemma plain_tel_u_subst kn b k Δ :
  no_ind_occ kn b -> plain_tel_u kn Δ -> plain_tel_u kn (subst_context [b] k Δ).
Proof.
  intros hb. apply plain_tel_u_subst_values. cbn. now rw hb.
Qed.

Lemma postel_of_u {cf : checker_flags} Σ kn mdecl i n : forall Γ Δ s t, #|Δ| = n -> plain_tel_u kn Δ ->
  comparison_positive_constructor (convSpec0 typing) Σ kn mdecl i Γ (it_mkProd_or_LetIn Δ s t) ->
  postel kn mdecl i (List.rev Δ) t.
Proof.
  induction n as [n IH] using (well_founded_induction_type Wf_nat.lt_wf). intros Γ Δ s t hn hpl h.
  destruct Δ as [|d Δ'] using rev_ind; [|].
  - apply (pt_nil _ _ _ Σ Γ t). intros ind u args ->. now inversion h.
  -
  rw List.rev_app_distr. cbn [List.rev app].
  rw it_mkProd_or_LetIn_app in h. cbn in h. unfold mkProd_or_LetIn in h.
  rw length_app in hn. cbn in hn.
  pose proof (proj1 (Forall_app _ _ _ hpl)) as hpl'.
  pose proof (Forall_inv (proj2 (Forall_app _ _ _ hpl))) as hpd.
  pose proof (proj1 hpd) as hd1. pose proof (proj2 hpd) as hd2. cbv beta in hd1, hd2.
  destruct (decl_body d) as [b|] eqn:hb.
  + inversion h as [| | ? ? ? ? ? ? h']; subst.
    rw subst_it_mkProd_or_LetIn in h'. cbn in h'.
    apply (pt_def _ _ _ d b); [exact hb|exact hd1|].
    rw subst_telescope_subst_context List.length_rev. rw Nat.add_0_r in h'.
    exact (IH #|Δ'| ltac:(lia) Γ _ _ _ (subst_context_length _ _ _)
             (plain_tel_u_subst _ _ _ _ hd1 hpl') h').
  + inversion h as [| ? ? ? ? ? ha h' |]; subst.
    exact (pt_ass _ _ _ _ _ _ _ hb (mpos_of_comparison_u ha (hd2 eq_refl))
             (IH #|Δ'| ltac:(lia) _ Δ' _ t eq_refl hpl' h')).
Qed.

(** ** 2. Lifted fields in the copy-block telescope *)

Lemma specialized_field_model_positive_u source target md originals (Σ : global_env_ext) Γ w :
  nested_field_valid source target md originals Γ (nfu_view w) ->
  mpos_arg target md Γ (nested_field_target_u target (abstract_ind_instance md) originals w).
Proof.
  intros valid. destruct w as [v|s s' v]; cbn in valid |- *.
  - exact (specialized_field_model_positive source target md originals Σ Γ v valid).
  - apply mpos_up. exact (specialized_field_model_positive source target md originals Σ Γ v valid).
Qed.

Lemma nested_field_target_u_plain_u source target md originals Γ w :
  nested_field_valid source target md originals Γ (nfu_view w) ->
  is_true (no_ind_occ target (nested_field_target_u target (abstract_ind_instance md) originals w) ||
           prod_ind_shape_u target (nested_field_target_u target (abstract_ind_instance md) originals w)).
Proof.
  intros valid. have h := nested_field_target_plain _ _ _ _ _ _ valid.
  destruct w as [v|s s' v]; cbn in h |- *;
    apply orb_true_iff in h as [h|h]; apply orb_true_iff; (now left) || (right; exact (prod_ind_shape_u_of _ _ h)).
Qed.

Inductive nested_constructor_view_u :=
| ncu_result (args : list term)
| ncu_argument (na : aname) (sA sB : sort) (field : nested_field_view_u) (rest : nested_constructor_view_u).

Fixpoint ncu_of_ncv (view : nested_constructor_view) : nested_constructor_view_u :=
  match view with
  | ncv_result args => ncu_result args
  | ncv_argument na sA sB field rest => ncu_argument na sA sB (nfu_plain field) (ncu_of_ncv rest)
  end.

Fixpoint nested_constructor_fields_u target u originals view : context :=
  match view with
  | ncu_result _ => []
  | ncu_argument na sA sB field rest =>
      vass na sA (nested_field_target_u target u originals field) ::
      nested_constructor_fields_u target u originals rest
  end.

Fixpoint nested_constructor_result_u view : list term :=
  match view with ncu_result args => args | ncu_argument _ _ _ _ rest => nested_constructor_result_u rest end.

Inductive nested_constructor_valid_u source target md originals (Γ : context) : nested_constructor_view_u -> Type :=
| ncu_valid_result args : All (nested_retained source target Γ) args ->
    nested_constructor_valid_u source target md originals Γ (ncu_result args)
| ncu_valid_argument na sA sB field rest :
    nested_field_valid source target md originals Γ (nfu_view field) ->
    nested_constructor_valid_u source target md originals
      (vass na sA (nested_field_target_u target (abstract_ind_instance md) originals field) :: Γ) rest ->
    nested_constructor_valid_u source target md originals Γ (ncu_argument na sA sB field rest).

Lemma nested_constructor_fields_u_of target u originals view :
  nested_constructor_fields_u target u originals (ncu_of_ncv view) = nested_constructor_fields target u originals view.
Proof. induction view; cbn; [reflexivity|now rw IHview]. Qed.

Lemma nested_constructor_result_u_of view :
  nested_constructor_result_u (ncu_of_ncv view) = nested_constructor_result view.
Proof. induction view; cbn; [reflexivity|exact IHview]. Qed.

Lemma nested_constructor_valid_u_of source target md originals Γ view :
  nested_constructor_valid source target md originals Γ view ->
  nested_constructor_valid_u source target md originals Γ (ncu_of_ncv view).
Proof.
  induction 1 as [Γ args retained | Γ na sA sB field rest field_ok rest_ok IH]; cbn.
  - now constructor.
  - constructor; [exact field_ok|exact IH].
Qed.

Lemma nested_constructor_fields_u_plain source target md originals Γ view :
  nested_constructor_valid_u source target md originals Γ view ->
  plain_tel_u target (nested_constructor_fields_u target (abstract_ind_instance md) originals view).
Proof.
  induction 1 as [Γ args retained | Γ na sA sB field rest field_ok rest_ok IH]; cbn; [constructor|].
  constructor; [|exact IH].
  split; [reflexivity|]. intros _. exact (nested_field_target_u_plain_u _ _ _ _ _ _ field_ok).
Qed.

Theorem specialized_constructor_model_telescope_u source target md originals (Σ : global_env_ext) Γ result view :
  nested_constructor_valid_u source target md originals Γ view ->
  postel target md result (nested_constructor_fields_u target (abstract_ind_instance md) originals view)
    (tInd (mkInd target result) (abstract_ind_instance md) (nested_constructor_result_u view)).
Proof.
  induction 1 as [Γ args retained | Γ na sA sB field rest field_ok rest_ok IH]; cbn.
  - eapply (pt_nil target md result Σ Γ).
    intros ind u actuals same. inversion same; subst.
    eapply All_impl; [eassumption|]. intros t ht. constructor. exact (nested_retained_target source target Γ t ht).
  - eapply pt_ass; [reflexivity| |exact IH].
    exact (specialized_field_model_positive_u source target md originals Σ Γ field field_ok).
Qed.

(** The lifted telescope theorem specialises to the run-1 one on plain views. *)
Corollary specialized_constructor_model_telescope_of_u source target md originals (Σ : global_env_ext) Γ result view :
  nested_constructor_valid source target md originals Γ view ->
  postel target md result (nested_constructor_fields target (abstract_ind_instance md) originals view)
    (tInd (mkInd target result) (abstract_ind_instance md) (nested_constructor_result view)).
Proof.
  intros valid. rewrite <- nested_constructor_fields_u_of, <- nested_constructor_result_u_of.
  exact (specialized_constructor_model_telescope_u source target md originals Σ Γ result _
           (nested_constructor_valid_u_of _ _ _ _ _ _ valid)).
Qed.

(** A positive lifted field is monotone in the family (via [pos_arg_mono]
    and [mpos_up], not through the erasure lemma of run 99). *)
Theorem specialized_field_interpretation_monotone_mpos_u source target md originals (Σ : global_env_ext) Γ w
  (valid : nested_field_valid source target md originals Γ (nfu_view w)) g bound R R' :
  fam_le R R' -> forall v env,
  interp (gfam g target bound R) v env (nested_field_target_u target (abstract_ind_instance md) originals w) ⊂
  interp (gfam g target bound R') v env (nested_field_target_u target (abstract_ind_instance md) originals w).
Proof.
  intros included. eapply pos_arg_mono; [|exact included].
  exact (specialized_field_model_positive_u source target md originals Σ Γ w valid).
Qed.
End ModelNestedPosUp.
