(** * Run 132 (D131-1 b): soundness of the extended re-check (A3)

    [mvp_np_ctorb2_sound]: in any environment [Σ] whose lookup is [lk] and
    for any sound oracle [cv], a constructor accepted by [mvp_np_ctorb2]
    has
    - its arguments as a [sorts_local_ctx] over the parameters, with the
      sorts [mvp_np_sorts] of its assumptions (the field [on_cargs]);
    - its indices as a [ctx_inst] of [lift_typing typing] against the
      lifted index telescope (the field [on_cindices]);
    given the parameters well formed and the universes of the read terms
    well formed ([mvp_np_wfud]).  [mvp_np_checkb2_sound] instantiates it in
    the arities environment of [md' := mvp_np_md md] (declarations
    [mvp_src_decls D kn md']) with the oracle [mvp_cv_d11]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses PCUICSubslet PCUICSubstitution PCUICCtxInst.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpConv NestedMvpInferA NestedMvpInferAP NestedMvpConvTmpl NestedMvpNonUniformCheck2
  NestedMvpConvRup3 NestedMvpArgSOpen NestedMvpNonUniform.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2.NestedMvpConvPTmpl.
Set Default Goal Selector "!".

(** The sorts of the assumptions of a context, innermost first. *)
Fixpoint mvp_np_sorts (Δ : context) : list sort :=
  match Δ with
  | [] => []
  | d :: Δ' => match d.(decl_body) with None => d.(decl_sort) :: mvp_np_sorts Δ' | Some _ => mvp_np_sorts Δ' end
  end.

(** The universes read by the check of a declaration are well formed. *)
Definition mvp_np_wfud {cf : checker_flags} (Σ : global_env_ext) (d : context_decl) : bool :=
  wf_universes Σ (tSort d.(decl_sort)) && wf_universes Σ d.(decl_type) &&
  match d.(decl_body) with Some b => wf_universes Σ b | None => true end.

Section TelApp.
Context {orc : mvp_orc} (lk : kername -> option global_decl) (cv : context -> Sort.t -> term -> term -> bool).
Lemma mvp_np_telb2_app Γ l1 l2 :
  mvp_np_telb2 lk cv Γ (l1 ++ l2) = mvp_np_telb2 lk cv Γ l1 && mvp_np_telb2 lk cv (Γ ,,, List.rev l1) l2.
Proof.
  induction l1 as [|d l1 IH] in Γ |- *; cbn; [reflexivity|].
  rw IH andbA. f_equal. f_equal. rw /app_context -app_assoc. reflexivity.
Qed.
End TelApp.

Section Sound.
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (lk : kername -> option global_decl)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  {hup : mvp_up_sound (global_constraints Σ.1)}
  (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σ cv).

Lemma mvp_np_declb2_sound Γ d : mvp_np_declb2 lk cv Γ d -> wf_local Σ Γ -> mvp_np_wfud Σ d ->
  lift_typing typing Σ Γ (j_decl_s d (Some d.(decl_sort))).
Proof.
  rw /mvp_np_declb2 /mvp_np_wfud. intros hd hw hu.
  move/ssrbool.andP: hd => [hd hbd]. move/ssrbool.andP: hd => [er hty].
  move/ssrbool.andP: hu => [hu hub]. move/ssrbool.andP: hu => [hus huT].
  apply eqb_eq in er.
  have tS : Σ ;;; Γ |- tSort d.(decl_sort) : tSort (Sort.super d.(decl_sort)).
  { apply type_Sort; [exact hw|]. cbn in hus. now apply/wf_sort_reflect. }
  have tT := mvp_check_cviap_sound lk mvp_poly_inst (pst := pst) (gcc := gcc) Σ wfΣ hlk (mvp_poly_inst_sound Σ) (hup := hup) cv hcv Γ _ _ _ hty hw huT tS.
  split.
  - destruct d as [na [b|] T s]; cbn in *; [|exact tt].
    exact (mvp_check_cviap_sound lk mvp_poly_inst (pst := pst) (gcc := gcc) Σ wfΣ hlk (mvp_poly_inst_sound Σ) (hup := hup) cv hcv Γ _ _ _ hbd hw hub tT).
  - exists d.(decl_sort). split; [exact tT|]. constructor. split; [reflexivity|exact er].
Qed.

Lemma mvp_np_telb2_sound Γ Δ : wf_local Σ Γ -> forallb (mvp_np_wfud Σ) Δ -> mvp_np_telb2 lk cv Γ (List.rev Δ) ->
  sorts_local_ctx (lift_typing typing) Σ Γ Δ (mvp_np_sorts Δ) × wf_local Σ (Γ ,,, Δ).
Proof.
  intros hw. induction Δ as [|d Δ IH]; intros hu ht.
  - split; [exact tt|exact hw].
  - cbn in hu. move/ssrbool.andP: hu => [hud hu].
    cbn in ht. rw mvp_np_telb2_app List.rev_involutive in ht. cbn in ht.
    move/ssrbool.andP: ht => [ht /andP [hd _]].
    destruct (IH hu ht) as [hs hw'].
    have hl := mvp_np_declb2_sound _ d hd hw' hud.
    split.
    + destruct d as [na [b|] T s]; cbn in *.
      * exact (hs, hl).
      * exact (hs, (hl, box eq_refl)).
    + exact (All_local_env_snoc hw' hl).
Qed.
Lemma mvp_np_inst2_sound Γ (hw : wf_local Σ Γ) args : forallb (wf_universes Σ) args ->
  forall Δ0, wf_local Σ (Γ ,,, Δ0) ->
  mvp_inst_loop (mvp_infer_cvap lk mvp_poly_inst cv Γ) (mvp_cmp_cv cv Γ) args (List.rev Δ0) ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ args (List.rev Δ0).
Proof.
  induction args as [|a l IH]; intros hua Δ0 hwΔ hin.
  - destruct (List.rev Δ0); [constructor|discriminate].
  - cbn in hua. move/ssrbool.andP: hua => [hua hual].
    destruct (List.rev Δ0) as [|d Δ'] eqn:eΔ; [discriminate|].
    have e0 : Δ0 = List.rev Δ' ++ [d].
    { rw -(List.rev_involutive Δ0) eΔ. reflexivity. }
    subst Δ0. clear eΔ. cbn in hin.
    destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
    destruct (mvp_infer_cvap lk mvp_poly_inst cv Γ a) as [Ta|] eqn:ha'; [|discriminate].
    move/ssrbool.andP: hin => [hc hin].
    have hwd : wf_local Σ (Γ ,,, [vass na s ty] ,,, List.rev Δ').
    { move: hwΔ. rw /app_context -app_assoc. exact. }
    have hwd0 := (All_local_env_app_inv hwd).1.
    have tty : Σ ;;; Γ |- ty : tSort s.
    { inversion hwd0 as [|? ? ? ? hΓ hj|]; subst.
      destruct hj as [_ [s' [hs [[es _]]]]]. cbn in es, hs. subst s'. exact hs. }
    have ta0 := mvp_infer_cvap_sound lk mvp_poly_inst (pst := pst) (gcc := gcc) Σ wfΣ hlk (mvp_poly_inst_sound Σ)
      (hup := hup) cv hcv a Γ _ ha' hw hua.
    have ta : Σ ;;; Γ |- a : ty := mvp_cmp_cv_sound Σ cv hcv Γ s a Ta ty hc hw ta0 tty.
    constructor.
    + split; [exact ta|]. exists s. split; [exact tty|]. exact (box (conj I I)).
    + pose proof (substitution_wf_local (Γ' := [vass na s ty]) (subslet_ass_tip ta) hwd) as hws.
      specialize (IH hual (subst_context [a] 0 (List.rev Δ')) hws).
      rw -subst_telescope_subst_context List.rev_involutive in IH. exact (IH hin).
Qed.

(** The constructor fields read by A5 ([on_cargs], [on_cindices]). *)
Theorem mvp_np_ctorb2_sound pars b c :
  wf_local Σ pars ->
  forallb (mvp_np_wfud Σ) c.(cstr_args) ->
  forallb (mvp_np_wfud Σ) (lift_context #|c.(cstr_args)| 0 b.(ind_indices)) ->
  forallb (wf_universes Σ) c.(cstr_indices) ->
  mvp_np_ctorb2 lk cv pars b c ->
  sorts_local_ctx (lift_typing typing) Σ pars c.(cstr_args) (mvp_np_sorts c.(cstr_args)) ×
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (pars ,,, c.(cstr_args)) c.(cstr_indices)
    (List.rev (lift_context #|c.(cstr_args)| 0 b.(ind_indices))).
Proof.
  intros hw hua hui huc. rw /mvp_np_ctorb2. move/ssrbool.andP => [/ssrbool.andP [ha hx] hin].
  destruct (mvp_np_telb2_sound _ _ hw hua ha) as [hs hwa].
  destruct (mvp_np_telb2_sound _ _ hwa hui hx) as [_ hwx].
  split; [exact hs|].
  exact (mvp_np_inst2_sound _ hwa _ huc _ hwx hin).
Qed.
End Sound.

(** The instance read by A5: the arities environment of [md'] and the
    oracle [mvp_cv_d11] (sound by [mvp_cv_d11_sound]). *)
Section SoundEnv.
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Theorem mvp_np_recheckb2_sound (Σ : global_env_ext) (wfΣ : wf Σ) {hup : mvp_up_sound (global_constraints Σ.1)}
  D kn m (eD : Σ.1.(declarations) = mvp_src_decls D kn m) :
  mvp_np_recheckb2 D kn m ->
  forall b c, In b m.(ind_bodies) -> In c b.(ind_ctors) ->
  wf_local Σ m.(ind_params) ->
  forallb (mvp_np_wfud Σ) c.(cstr_args) ->
  forallb (mvp_np_wfud Σ) (lift_context #|c.(cstr_args)| 0 b.(ind_indices)) ->
  forallb (wf_universes Σ) c.(cstr_indices) ->
  sorts_local_ctx (lift_typing typing) Σ m.(ind_params) c.(cstr_args) (mvp_np_sorts c.(cstr_args)) ×
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (m.(ind_params) ,,, c.(cstr_args)) c.(cstr_indices)
    (List.rev (lift_context #|c.(cstr_args)| 0 b.(ind_indices))).
Proof.
  intros hr b c hb hc hw hua hui huc.
  have hlk : forall k, mvp_np_lk2 D kn m k = lookup_env Σ.1 k.
  { intros k. rw /mvp_np_lk2 /lookup_env eD. reflexivity. }
  have hcv : mvp_cv_sound Σ (mvp_np_cv2 D kn m).
  { rw /mvp_np_cv2. rw -eD. intros Γ s T B h.
    destruct (mvp_cv_d11 _ _ _ Γ s T B) eqn:hd.
    - exact (mvp_cv_d11_sound (lookup_global Σ.1.(declarations)) mvp_poly_inst Σ wfΣ (fun _ => eq_refl)
        (mvp_poly_inst_sound Σ) (hup := hup) Σ.1.(declarations) Γ s T B hd).
    - exact (mvp_cv_ptmpl_sound (lookup_global Σ.1.(declarations)) mvp_poly_inst Σ wfΣ (fun _ => eq_refl)
        (mvp_poly_inst_sound Σ) (hup := hup) Γ s T B h). }
  rw /mvp_np_recheckb2 in hr.
  have hb' := proj1 (forallb_forall _ _) hr b hb.
  have hc' := proj1 (forallb_forall _ _) hb' c hc.
  exact (mvp_np_ctorb2_sound Σ wfΣ _ hlk (hup := hup) _ hcv _ b c hw hua hui huc hc').
Qed.

(** A3 for A′: the check of the regrouped block [md' := mvp_np_md md]. *)
Corollary mvp_np_checkb2_sound (Σ : global_env_ext) (wfΣ : wf Σ) {hup : mvp_up_sound (global_constraints Σ.1)}
  D kn md (eD : Σ.1.(declarations) = mvp_src_decls D kn (mvp_np_md md)) :
  mvp_np_checkb2 D kn md ->
  forall b c, In b (mvp_np_md md).(ind_bodies) -> In c b.(ind_ctors) ->
  wf_local Σ (mvp_np_md md).(ind_params) ->
  forallb (mvp_np_wfud Σ) c.(cstr_args) ->
  forallb (mvp_np_wfud Σ) (lift_context #|c.(cstr_args)| 0 b.(ind_indices)) ->
  forallb (wf_universes Σ) c.(cstr_indices) ->
  sorts_local_ctx (lift_typing typing) Σ (mvp_np_md md).(ind_params) c.(cstr_args) (mvp_np_sorts c.(cstr_args)) ×
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) ((mvp_np_md md).(ind_params) ,,, c.(cstr_args)) c.(cstr_indices)
    (List.rev (lift_context #|c.(cstr_args)| 0 b.(ind_indices))).
Proof. exact (mvp_np_recheckb2_sound Σ wfΣ (hup := hup) D kn (mvp_np_md md) eD). Qed.
End SoundEnv.
