(* Run 135: generated twin of NestedMvpXOracleSTyp at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(* Distributed under the terms of the MIT license. *)
(** * Run 122 (T2, class c6): soundness of the subset-selection oracle in
    the target environment

    [mvp_xoko_x] (NestedMvpXOracleS.v) is the gate's open-argument oracle
    [mvp_xoko] first and, only when it fails, the subset-selection oracle
    [mvp_xoko_s].  [mvp_xoko_x_sound] is its soundness in the form
    [mvp_xo_sound] read by the β-field lemmas of NestedMvpCtorTyping.v:
    an accepted argument is typed in the target environment, in any
    context that types [tRel i] at each closed domain.

    The section context is that of Section Env of NestedMvpCtorTyping.v.
    Nothing here is called by a gate.  No new hypothesis, no fuel. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpXOracle NestedMvpXOracleTyp
  NestedMvpBetaX NestedMvpXOracleS NestedMvpCtorTyping.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpXOracleSTyp NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpCtorTypingI5 NestedMvpBodyCheckI5.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section SoundX.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body) (cps : list nested_body_view).
Local Abbreviation univs := (md.(ind_universes)) (only parsing).
Local Abbreviation Σ := ((Σ0, univs)) (only parsing).
Local Abbreviation D := (Σ0.(declarations)) (only parsing).
Local Abbreviation mt := (nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps) (only parsing).
Local Abbreviation Σt := (arities_env Σ target mt) (only parsing).
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies D kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).

Lemma mvp_xoko_x_sound ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) :
  mvp_xo_sound Σ0 kn target md cps (mvp_xoko_x D ue).
Proof.
  intros wfΣt Γ doms x A hw hinv h. rw /mvp_xoko_x in h.
  destruct (mvp_xoko D ue doms x A) eqn:e.
  - exact (mvp_xoko_sound Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue wfΣt Γ doms x A hw hinv e).
  - destruct (mvp_xoko_s_typed Σ wfΣ0 D (fun _ => eq_refl) ue hue doms x A h)
      as (Γ0 & x0 & em & eb & -> & hcx & hcA & hw0 & ht).
    have hcl : forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None.
    { intros d hd. split; [|exact (eb d hd)]. apply (mvp_wfu_closed 0).
      have hin : In d.(decl_type) (filter (mvp_wfu 0) doms) by rw -em; exact (in_map decl_type _ _ hd).
      exact (proj2 (proj1 (filter_In _ _ _) hin)). }
    apply (mvp_xs_typed_target Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 wfΣt Γ Γ0 _ x0 A
      ht hw0 hcx hcA hcl hw).
    have hs := mvp_xs_sel_spec mvp_wfu doms []. cbn in hs. rw -em in hs.
    have aux : forall sel (G : context), All2 (fun j B => nth_error doms j = Some B) sel (map decl_type G) ->
      (forall d, In d G -> closedn 0 d.(decl_type)) ->
      All2 (fun a d => Σt ;;; Γ |- a : d.(decl_type)) (map tRel sel) G.
    { intros sel G. induction G as [|d G IH] in sel |- *; intros ha hc; cbn in ha;
        inversion ha as [|j B sel' l' h1 h2]; subst; cbn; constructor.
      - apply hinv; [assumption|apply hc; now left].
      - apply IH; [assumption|intros d' hd'; apply hc; now right]. }
    exact (aux _ _ hs (fun d hd => proj1 (hcl d hd))).
Qed.

End SoundX.
