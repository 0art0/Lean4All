(** * Run 106: the trace oracle with the ambient sort compared two-sided

    [mvp_cv_z] ([NestedMvpConvZ]) checks a trace at [Ty := tSort s], where [s]
    is the sort supplied by the caller (in the inference, the annotation of the
    expected type).  Its product, sort and lift steps then require [Ty] to be
    SYNTACTICALLY the intrinsic sort of the inferred side ([tSort (sort_of_product
    s1 s2)], [tSort (super x)], [tSort s']).  When the inferred side carries
    different but oracle-equal universe levels (the C4 class of the real block:
    [lift_typing0] at 1440 vs 526), the trace fails at that first comparison
    although every inner step is fine.

    [mvp_cv_zt] reads the intrinsic sort [s0] of the inferred side, compares it
    with the caller's sort through [mvp_eqsb] (both directions through the
    oracle, so [eq_sort] by antisymmetry), retypes the expected side at [s0] by
    [type_Conv]/[conv_Sort], and runs the unchanged [mvp_cv_z] at [s0].
    [mvp_cv_d4] adds it (and its lowered variant) after [mvp_cv_d3].  Soundness
    uses only [mvp_up_sound]; nothing is wired into the gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpConvD NestedMvpConvZ.

Definition mvp_isrt (T : term) : option sort :=
  match T with
  | tProd _ s1 s2 _ _ => Some (Sort.sort_of_product s1 s2)
  | tSort x => Some (Sort.super x)
  | tUp _ s' _ => Some s'
  | _ => None
  end.

Section ZTConv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Definition mvp_cv_zt (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_isrt T with
  | Some s0 => mvp_eqsb s0 s && mvp_cv_z lk oki decls Γ s0 T B
  | None => false
  end.

Definition mvp_cv_ztu (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_isup T then
    (if isSome (mvp_infer_app lk oki Γ T) then mvp_cv_zt decls Γ s (mvp_up_strip T) B else false)
  else false.

Definition mvp_cv_d4 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d3 lk oki decls Γ s T B then true else
  if mvp_cv_zt decls Γ s T B then true else mvp_cv_ztu decls Γ s T B.

Lemma mvp_cv_d4_of_d3 decls Γ s T B : mvp_cv_d3 lk oki decls Γ s T B -> mvp_cv_d4 decls Γ s T B.
Proof. rw /mvp_cv_d4 => ->. reflexivity. Qed.

End ZTConv.

Section ZTSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_isrt_wf T s0 : mvp_isrt T = Some s0 -> wf_universes Σ T -> wf_sort Σ s0.
Proof.
  destruct T; cbn [mvp_isrt]; try discriminate; intros [= <-] hu; cbn in hu.
  - exact (wf_sort_super (wf_sort_reflect _ hu)).
  - destruct (andb_prop _ _ hu) as [hu1 _]. destruct (andb_prop _ _ hu1) as [_ h].
    exact (wf_sort_reflect _ h).
  - destruct (andb_prop _ _ hu) as [h1 hu1]. destruct (andb_prop _ _ hu1) as [h2 _].
    exact (wf_sort_product (wf_sort_reflect _ h1) (wf_sort_reflect _ h2)).
Qed.

Lemma mvp_eqsb_sym_sound s s' : mvp_eqsb s s' -> eq_sort Σ s' s.
Proof.
  rw /mvp_eqsb. move=> /orP [e|/andP [h1 h2]].
  - apply eqb_eq in e. subst. reflexivity.
  - apply leq_sort_antisym; [exact (mvp_up_sound_ext Σ hup _ _ h2)|exact (mvp_up_sound_ext Σ hup _ _ h1)].
Qed.

Lemma mvp_cv_zt_sound decls : mvp_cv_sound Σ (mvp_cv_zt lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_zt.
  destruct (mvp_isrt T) as [s0|] eqn:hi; [|discriminate].
  move=> /andP [he hz] hw t tT tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ tT))) as huT.
  have hws0 : wf_sort Σ s0 := mvp_isrt_wf T s0 hi huT.
  pose proof (typing_wf_sort wfΣ tB) as hws.
  have e : eq_sort Σ s s0 := mvp_eqsb_sym_sound s0 s he.
  have tB0 : Σ ;;; Γ |- B : tSort s0.
  { refine (type_Conv _ _ _ _ _ _ tB (type_Sort _ _ _ hw hws0) _).
    exact (conv_Sort typing Σ Γ s s0 hw hws hws0 e). }
  exact (mvp_cv_z_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls Γ s0 T B hz hw t tT tB0).
Qed.

Lemma mvp_cv_ztu_sound decls : mvp_cv_sound Σ (mvp_cv_ztu lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_ztu.
  destruct (mvp_isup T); [|discriminate].
  destruct (mvp_infer_app lk oki Γ T) as [S|] eqn:hT; [|discriminate]. cbn [isSome].
  intros h hw t t0 tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT : Σ ;;; Γ |- T : S := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hT hw hu0.
  exact (mvp_cv_zt_sound decls Γ s _ B h hw t (mvp_up_lower Σ Γ t T _ tT t0) tB).
Qed.

Theorem mvp_cv_d4_sound decls : mvp_cv_sound Σ (mvp_cv_d4 lk oki decls).
Proof.
  intros Γ s T B. rw /mvp_cv_d4.
  destruct (mvp_cv_d3 lk oki decls Γ s T B) eqn:h1; [intros _; exact (mvp_cv_d3_sound lk oki Σ wfΣ hlk hoki (hup := hup) decls Γ s T B h1)|].
  destruct (mvp_cv_zt lk oki decls Γ s T B) eqn:h2; [intros _; exact (mvp_cv_zt_sound decls Γ s T B h2)|].
  exact (mvp_cv_ztu_sound decls Γ s T B).
Qed.

End ZTSound.
