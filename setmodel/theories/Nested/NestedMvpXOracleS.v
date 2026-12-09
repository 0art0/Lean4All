(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.NestedMvpBetaX.
Require MetaRocq.SetModel.Nested.NestedMvpBetaX MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** * Run 122 (T2, class c6): the open-argument oracle over a selection of
    the domains, with projections

    The open-argument oracle [mvp_xoko] (NestedMvpXOracle.v) types an
    argument of a β-field in the compact context of the usable domains.
    Two of its restrictions are lifted here, in a new oracle
    [mvp_xoko_s]; nothing upstream is edited and no gate reads it.

    - (c6b) [mvp_xoko] keeps the longest SUFFIX of the domain list whose
      entries are all closed: one non closed domain (a field whose type
      mentions an earlier field, e.g. [isdecl : declared_constant Σ c decl])
      hides every later field.  Here the compact context is made of ALL
      the closed domains ([filter (wf 0) doms]); [mvp_xs_sel] lists their
      positions and [mvp_xs_low] is the substitution that renumbers the
      variables of the argument (a variable at a non selected position is
      sent out of range).  The lowered argument [x0] is validated, not
      trusted: [subst (map tRel sel) 0 x0 == x] and [closedn #|l| x0].
    - (c6a) the level test is [mvp_levels_all] (NestedMvpBornLevels.v:
      [on_universes] at the level set, every term constructor) and the
      argument is checked by the inference with a projection case
      ([mvp_check_cvpi], NestedMvpInferP.v).

    [mvp_xoko_s_typed] is its soundness in the environment the gate reads;
    [mvp_xs_subst_typed] (NestedMvpBetaX.v) moves the typing of [x0] to any
    context that types the selected variables.
    [mvp_xoko_x] is "[mvp_xoko], else [mvp_xoko_s]": it accepts whatever
    the gate's oracle accepts. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses PCUICClosed PCUICWeakeningTyp PCUICSubstitution PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpConvD NestedMvpInferP NestedMvpXOracle NestedMvpBetaX NestedMvpBornLevels.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
Set Default Goal Selector "!".

(** ** The selection *)
Fixpoint mvp_xs_sel (wf : nat -> term -> bool) (i : nat) (doms : list term) : list nat :=
  match doms with
  | [] => []
  | B :: l => if wf 0 B then i :: mvp_xs_sel wf (S i) l else mvp_xs_sel wf (S i) l
  end.

(** The lowering substitution: the selected position of rank [p] goes to
    [tRel p]; a non selected position goes to [tRel N], out of range when
    [N] is the number of selected positions. *)
Fixpoint mvp_xs_low (wf : nat -> term -> bool) (p N : nat) (doms : list term) : list term :=
  match doms with
  | [] => []
  | B :: l => if wf 0 B then tRel p :: mvp_xs_low wf (S p) N l else tRel N :: mvp_xs_low wf p N l
  end.

Lemma mvp_xs_sel_spec wf doms : forall pre,
  All2 (fun j B => nth_error (pre ++ doms) j = Some B) (mvp_xs_sel wf #|pre| doms) (filter (wf 0) doms).
Proof.
  induction doms as [|B l IH]; intros pre; cbn; [constructor|].
  have e : pre ++ B :: l = (pre ++ [B]) ++ l by rw -app_assoc.
  have el : S #|pre| = #|pre ++ [B]| by rw length_app /=; lia.
  destruct (wf 0 B).
  - constructor.
    + rw nth_error_app_ge; [lia|]. by rw Nat.sub_diag.
    + rw e el. exact (IH (pre ++ [B])).
  - rw e el. exact (IH (pre ++ [B])).
Qed.

Section XS.
Context {cf : checker_flags} {orc : mvp_orc} (D : global_declarations).

Definition mvp_xoko_sg (wf : nat -> term -> bool) (cv : context -> sort -> term -> term -> bool)
  (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  match ue with
  | Some L =>
    let l := filter (wf 0) doms in
    let x0 := subst (mvp_xs_low wf 0 #|l| doms) 0 x in
    match mvp_xo_ctx D l with
    | Some Γ0 =>
      if subst (map tRel (mvp_xs_sel wf 0 doms)) 0 x0 == x then if closedn #|l| x0 then
      if forallb (closedu 0) l then if forallb (mvp_levels_xb L) l then
      if closedu 0 x0 then if mvp_levels_all L x0 then
      if closedu 0 A then if closedn 0 A then if wf 0 A then if mvp_levels_xb L A then
      if mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 then
        match mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A with
        | Some (tSort s) => mvp_check_cvpi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A
        | _ => false
        end
      else false else false else false else false else false else false else false else false else false
      else false else false
    | None => false
    end
  | None => false
  end.

Definition mvp_xoko_s (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  mvp_xoko_sg mvp_wfu (mvp_xo_cvy D) ue doms x A.

(** The gate's oracle first. *)
Definition mvp_xoko_x (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  if mvp_xoko D ue doms x A then true else mvp_xoko_s ue doms x A.

Lemma mvp_xoko_x_of ue doms x A : mvp_xoko D ue doms x A = true -> mvp_xoko_x ue doms x A = true.
Proof. rw /mvp_xoko_x. by move=> ->. Qed.

Lemma mvp_xoko_sg_inv wf cv ue doms x A : mvp_xoko_sg wf cv ue doms x A = true ->
  { L : LevelSet.t & { Γ0 : context & { x0 : term & { s : sort | ue = Some L /\
    map decl_type Γ0 = filter (wf 0) doms /\ (forall d, In d Γ0 -> d.(decl_body) = None) /\
    x = subst (map tRel (mvp_xs_sel wf 0 doms)) 0 x0 /\ closedn #|Γ0| x0 /\
    forallb (mvp_levels_xb L) (filter (wf 0) doms) /\
    mvp_levels_all L x0 /\ closedn 0 A /\ wf 0 A /\ mvp_levels_xb L A /\
    mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A = Some (tSort s) /\
    mvp_check_cvpi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A } } } }.
Proof.
  rw /mvp_xoko_sg. destruct ue as [L|]; [|discriminate]. cbv zeta.
  destruct (mvp_xo_ctx _ _) as [Γ0|] eqn:eΓ; [|discriminate].
  destruct (mvp_xo_ctx_spec _ _ _ eΓ) as [em [eb ei]].
  have el : #|filter (wf 0) doms| = #|Γ0| by rw -em length_map.
  rw el. intros h.
  repeat match type of h with context [if ?b then _ else _] =>
    lazymatch type of b with bool => let e := fresh "e" in destruct b eqn:e; [|discriminate h] end end.
  destruct (mvp_infer_cv _ _ _ Γ0 A) as [T0|] eqn:eA; [|discriminate h].
  destruct T0; try discriminate h.
  exists L, Γ0, (subst (mvp_xs_low wf 0 #|Γ0| doms) 0 x). eexists.
  repeat split; try eassumption.
  symmetry. exact (eqb_eq _ _ e).
Qed.
End XS.

Section SoundS.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (D : global_declarations)
  (hlk : forall k, lookup_global D k = lookup_env Σ.1 k)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_xoko_s_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) doms x A : mvp_xoko_s D ue doms x A = true ->
  { Γ0 : context & { x0 : term &
    (map decl_type Γ0 = filter (mvp_wfu 0) doms) × (forall d, In d Γ0 -> d.(decl_body) = None) ×
    (x = subst (map tRel (mvp_xs_sel mvp_wfu 0 doms)) 0 x0) × (closedn #|Γ0| x0) × (closedn 0 A) ×
    wf_local Σ Γ0 × Σ ;;; Γ0 |- x0 : A } }.
Proof.
  intros h. destruct (mvp_xoko_sg_inv D _ _ ue doms x A h) as
    (L & Γ0 & x0 & s & eL & em & eb & ex & hcl & hlv & hlvx & hclA & hwA & hlvA & hctx & hinf & hck).
  exists Γ0, x0.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  have hcvs : mvp_cv_sound Σ (mvp_xo_cvy D).
  { exact (NestedMvpConvD.mvp_cv_d2_sound (hup := hup) (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D). }
  have hw : wf_local Σ Γ0.
  { rw -(app_context_nil_l Γ0). refine (mvp_ctx_check_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs [] Γ0 hctx localenv_nil _).
    apply forallb_forall. intros d hd.
    apply (mvp_levels_xb_wf Σ L _ hL).
    have hin : In d.(decl_type) (filter (mvp_wfu 0) doms) by rw -em; exact (in_map decl_type _ _ hd).
    exact (proj1 (forallb_forall _ _) hlv _ hin). }
  have tA : Σ ;;; Γ0 |- A : tSort s.
  { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs
      A Γ0 _ hinf hw (mvp_levels_xb_wf Σ L _ hL hlvA)). }
  have tx : Σ ;;; Γ0 |- x0 : A.
  { exact (mvp_check_cvpi_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs
      Γ0 s x0 A hck hw (mvp_levels_all_wf Σ L _ hL hlvx) tA). }
  repeat split; assumption.
Qed.
End SoundS.

(* ---- run 212: merged from NestedMvpXOracleSTyp.v ---- *)
Module NestedMvpXOracleSTyp.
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
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.NestedMvpBetaX MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section SoundX.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body) (cps : list nested_body_view).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_asmb orc hxf md)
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
End NestedMvpXOracleSTyp.
