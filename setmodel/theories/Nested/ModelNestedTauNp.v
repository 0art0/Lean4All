(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.SetModel.SetTheory.
Require MetaRocq.SetModel.SetLogic MetaRocq.SetModel.ModelSets MetaRocq.SetModel.ModelInterp.
Require MetaRocq.SetModel.ModelTelescope MetaRocq.SetModel.ModelInductive.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpNonUniform.
Require MetaRocq.SetModel.Nested.NestedMvpNpCapSyn MetaRocq.PCUIC.PCUICInductiveRenaming.
Require MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.
(** Run 135 (A4/A5): the recursive-argument premises [hrecarg] and [hrec_lt]
    of the np block record ([ModelNestedTauNiBlockNp]) from the field check
    [mvp_fields_okb] of the source block, as [tau_ni_recarg] and
    [rec_arg_facts] do for the uniform block. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICInductiveRenaming.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget ModelNestedNewInd.

Section RecArgNp.
Context {hxf : mvp_hxf} (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (fok : mvp_fields_okb rest kn tg md).

Lemma np_field_cases j bj k c q dd Δd ind' u' args' s' : nth_error md.(ind_bodies) j = Some bj ->
  nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn ->
  u' = mvp_instance md /\ nth_error (mvp_arities (mvp_npars md) md.(ind_bodies)) ind'.(inductive_ind) = Some #|args'|.
Proof.
  intros hb hk hq hdec hm.
  have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
  assert (h : mvp_field_okb rest kn tg md dd.(decl_type)).
  { move: fok => /forallb_forall /(_ bj hbi) /forallb_forall /(_ c hci) /forallb_forall
      /(_ dd (nth_error_In _ _ hq)). exact. }
  move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
  - exfalso. destruct (decl_type dd) eqn:et; cbn in hn; try discriminate.
    cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm.
    move: hn => /andP [hn _]. by rw hm eqb_refl in hn.
  - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
    move: h => /andP [h _]. by rw hm eqb_refl in h.
  - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt _]]]]].
    injection e as e1 e2 e3. subst ind0 args0. split; [exact e2|exact hlt].
Qed.

Lemma np_hrecarg j bj k c q dd Δd ind' u' args' s' : nth_error md.(ind_bodies) j = Some bj ->
  nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn -> u' = abstract_ind_instance md.
Proof. intros hb hk hq hdec hm. exact (proj1 (np_field_cases j bj k c q dd Δd ind' u' args' s' hb hk hq hdec hm)). Qed.

Lemma np_hrec_lt j bj k c q dd Δd ind' u' args' s' : nth_error md.(ind_bodies) j = Some bj ->
  nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn -> ind'.(inductive_ind) < #|md.(ind_bodies)|.
Proof.
  intros hb hk hq hdec hm.
  have hlt := proj2 (np_field_cases j bj k c q dd Δd ind' u' args' s' hb hk hq hdec hm).
  have hs : nth_error (mvp_arities (mvp_npars md) md.(ind_bodies)) (inductive_ind ind') <> None by rw hlt.
  apply nth_error_Some in hs. by rw /mvp_arities length_map in hs.
Qed.

End RecArgNp.

(* ---- run 211: merged from NestedMvpNpCtorShape.v ---- *)
(** * Option (A′), layer A4 (run 135): the constructors of an np-compiled
    original body are [mvp_np_tctor]s with the moved parameters before the
    first occurrence

    For a target body [nested_declaration_body tg u o params j
    (mvp_original_body (mvp_np_body gs b))] whose moved parameters [gs] do
    not mention [kn], every constructor is [mvp_np_tctor c] for a source
    constructor [c] of [b], with [#|gs| <= mvp_first_occ (rev (args c ++ gs))]:
    the premise [hct]/[hctb] of ModelNestedTauCapNpC.v / ModelNestedTauCapNpB.v.
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpNonUniform.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

From MetaRocq.SetModel Require Import NestedMvpNonUniform NestedMvpNpCapSyn.

Set Default Goal Selector "!".

Section NpCtorShape.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Lemma mvp_first_occ_noocc_app (A T : context) :
  (forall d, In d A -> no_ind_occ kn d.(decl_type)) -> #|A| <= mvp_first_occ Σ kn (A ++ T).
Proof.
  induction A as [|d A IH]; intros h; [cbn; lia|]. cbn.
  rw /mvp_genuine (h d (or_introl eq_refl)) andb_false_r /=.
  have := IH (fun d' hd => h d' (or_intror hd)). lia.
Qed.

Lemma mvp_np_first_occ (gs : context) (c : constructor_body) :
  (forall d, In d gs -> no_ind_occ kn d.(decl_type)) ->
  #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs)).
Proof.
  intros h. rw List.rev_app_distr -(List.length_rev gs). apply mvp_first_occ_noocc_app.
  intros d hd. apply h. now apply List.in_rev.
Qed.

Lemma mvp_np_body_ctors (gs : context) (tg : kername) (u : Instance.t) (o : nat) (params : list nested_binder)
    (j : nat) (b : one_inductive_body) :
  (forall d, In d gs -> no_ind_occ kn d.(decl_type)) ->
  forall k (t : constructor_body), nth_error (nested_declaration_body tg u o params j
                 (mvp_original_body Σ kn target md (mvp_np_body gs b))).(ind_ctors) k = Some t ->
  exists c, t = mvp_np_tctor Σ kn target md gs tg u o params j b.(ind_sort) c /\
    #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs)).
Proof.
  intros h k t ht. cbn in ht. rw !nth_error_map in ht.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hc; cbn in ht; [|discriminate].
  injection ht as <-. exists c. split; [reflexivity|]. now apply mvp_np_first_occ.
Qed.

End NpCtorShape.

(* ---- run 211: merged from ModelNestedTauNp.v ---- *)
(** * The np chain of the tau route, in one functor (run 142)

    Run 142 merged the twenty files of the np chain
    (ModelNestedTauSourceNp ... ModelNestedTauNpCompileB) into this file, in
    chain order, without changing any statement: every part below is the
    functor body of the former file of the same name, so the submodule paths
    (TauSourceNp, ..., NpCompileB) are unchanged.  Reason: each level of the
    linear Include chain stores a full copy of the chain in its .vo (about
    4.5 MB), and every downstream file loads all of them; the twenty levels
    cost about 1.8 s per born/KK file (run 141 timings).  The part headers
    keep the original documentation. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp ModelSound ModelGlobal.
From MetaRocq.SetModel Require Import ModelInductive ModelTelescope ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualSyntax NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpNpCapSyn ModelNestedTauGenv.
From MetaRocq.SetModel Require Import ModelNestedTauSource ModelFixOk ModelRealizedEnvironment.
From MetaRocq.PCUIC Require Import PCUICInduction.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization.

Definition mvp_np_noocb (kn tg : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type)) md.(ind_params) &&
  forallb (fun b => forallb (fun d => is_assumption d && no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type))
    b.(ind_indices)) md.(ind_bodies).

Section NpNoocc.
Context (kn tg : kername) (md : mutual_inductive_body) (hok : mvp_np_okbw md = true) (h : mvp_np_noocb kn tg md = true).

Lemma np_noocb_params d : In d md.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  intros hd. move: h => /andP [/forallb_forall /(_ d hd) /andP [h1 h2] _]. now split.
Qed.

Lemma np_noocb_md0 d : In d (mvp_np_md md).(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  rw (mvp_np_md_raw_eqw md hok) /= /mvp_np_params. intros hd. apply np_noocb_params.
  rw -(firstn_skipn (mvp_np_k md) md.(ind_params)). apply in_or_app. now right.
Qed.

Lemma np_noocb_gs d : In d (mvp_np_gs md) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  rw /mvp_np_gs. intros hd. apply np_noocb_params.
  rw -(firstn_skipn (mvp_np_k md) md.(ind_params)). apply in_or_app. now left.
Qed.

Lemma np_noocb_body j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall d, In d bj.(ind_indices) -> is_assumption d /\ no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof.
  intros hj d hd. move: h => /andP [_ /forallb_forall hb].
  move: (hb bj (nth_error_In _ _ hj)) => /forallb_forall /(_ d hd) /andP [/andP [h1 h2] h3]. now repeat split.
Qed.

Lemma np_noocb_bnone j bj : nth_error md.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices).
Proof.
  intros hj. apply Forall_forall. intros [na [b|] ty] hd; [|reflexivity].
  destruct (np_noocb_body j bj hj _ hd) as [ha _]. discriminate.
Qed.

Lemma np_noocb_bnoc j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type).
Proof. intros hj d hd. exact (proj2 (np_noocb_body j bj hj d hd)). Qed.

End NpNoocc.


Module ModelNestedTauNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNewIndG.ModelNestedTauNewIndG Z C.

(* ======== part: former ModelNestedTauSourceNp.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 133): the τ realisation of a source body
    with non-uniform parameters

    The twin of [tau_source_realization] ([ModelNestedTauCopy.v], Section
    [TSource]) for a source body [b] of a block [md] whose last [ncap]
    parameters are not uniform.  In the compiled block these parameters are
    leading captures of every constructor of the compiled body [bt]
    (telescope [Cap], all fields fixed) and leading result indices
    ([capix_val]); τ erases them ([caps i = ncap]).  The source is read at
    the parameters [As0 ++ Gs], the compiled body at the indices [Gs ++ Is].
    The old theorem is the case [ncap = 0] (not restated).

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.

Module TauSourceNp.

(** All-fixed telescopes: τ is the identity on them. *)
Lemma tau_fields_fixed_inv {cf : checker_flags} g kn md sel u v P (T : context) :
 Forall (fun d => d.(decl_body) = None) T -> forall q E vs vs',
 (forall q' d, nth_error T q' = Some d ->
    classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) (q' + q) d.(decl_type) = ik_fixed) ->
 tau_fields g kn md sel u v P q E T vs vs' ->
 (#|vs| ≡ #|T| ∧ vs' ≡ vs) ∧ tsat g (subst_instance_valuation u v) T E vs.
Proof.
 induction 1 as [|d T body _ IH]; intros q E vs vs' hfix h.
 - destruct vs; destruct vs'; cbn in h; try (destruct h; fail). split; [split; reflexivity|constructor].
 - destruct vs as [|a vs]; destruct vs' as [|a' vs']; cbn in h; try (destruct h; fail).
   destruct h as [hf hr].
   have e0 := hfix 0 d eq_refl. cbn in e0. unfold tau_field in hf. rw e0 in hf. destruct hf as [ha ea].
   have hfix' : forall q' d', nth_error T q' = Some d' ->
     classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) (q' + S q) d'.(decl_type) = ik_fixed.
   { intros q' d' e. rw Nat.add_succ_r. exact (hfix (S q') d' e). }
   destruct (IH (S q) (scons a E) vs vs' hfix' hr) as [[hl hv] hs].
   split; [split; [exact (fequal S hl)|exact (trans (fequal (fun l => a' :: l) hv) (fequal (fun x => x :: vs) ea))]|].
   cbn. rw body. cbn. split; [exact ha|exact hs].
Qed.

Lemma tau_fields_fixed_intro {cf : checker_flags} g kn md sel u v P (T : context) :
 Forall (fun d => d.(decl_body) = None) T -> forall q E vs,
 (forall q' d, nth_error T q' = Some d ->
    classify_ifield kn sel (abstract_instance md.(ind_universes)) md.(ind_npars) (q' + q) d.(decl_type) = ik_fixed) ->
 #|vs| = #|T| -> tsat g (subst_instance_valuation u v) T E vs ->
 tau_fields g kn md sel u v P q E T vs vs.
Proof.
 induction 1 as [|d T body _ IH]; intros q E vs hfix hl hs.
 - destruct vs; [constructor|discriminate].
 - destruct vs as [|a vs]; [discriminate|]. cbn in hs. rw body in hs. cbn in hs. destruct hs as [ha hs].
   have e0 := hfix 0 d eq_refl. cbn in e0. cbn. split.
   + unfold tau_field. rw e0. split; [exact ha|reflexivity].
   + apply IH; [|now injection hl|exact hs].
     intros q' d' e. rw Nat.add_succ_r. exact (hfix (S q') d' e).
Qed.

Lemma app_eqS_split {A} (l1 l2 l1' l2' : list A) : #|l1| = #|l1'| -> l1 ++ l2 ≡ l1' ++ l2' -> l1 ≡ l1' ∧ l2 ≡ l2'.
Proof.
 intros hl e. split.
 - have e1 := fequal (firstn #|l1|) e. rw firstn_app_len in e1. rw hl firstn_app_len in e1. exact e1.
 - have e1 := fequal (skipn #|l1|) e. rw skipn_app_len in e1. rw hl skipn_app_len in e1. exact e1.
Qed.

Section TSourceNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars)) (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs)
 (gs : genv) (md : mutual_inductive_body) (us : Instance.t)
 (ncap : nat) (As0 Gs : list ZFSet) (As_length : #|As0| + ncap = md.(ind_npars)) (Gs_length : #|Gs| = ncap)
 (i : nat) (b bt : one_inductive_body)
 (hbt : nth_error mt.(ind_bodies) i = Some bt) (si : selt i = true) (ci : caps i = ncap)
 (hsort : Sort.is_propositional b.(ind_sort) = false)
 (sshape : forall k c, nth_error b.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (ks : kername).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.
Let Et0 := penv g wt mt Bs.
Let Es0 := penv gs ws md (As0 ++ Gs).

(** The capture telescope: the first [ncap] fields of every constructor of
    [bt], fixed fields whose values are the first [ncap] result indices. *)
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap Et0 gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (Gs_sat : tsat g wt Cap Et0 Gs).

Fixpoint sctors_corr_np (Cs Ct : list constructor_body) : SProp :=
 match Cs, Ct with
 | [], [] => TrueS
 | c :: Cs, t :: Ct =>
   sfields_corr g kt mt selt v ut caps Bs gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) Es0 (tenv g wt Cap Et0 Gs) ∧ sctors_corr_np Cs Ct
 | _, _ => FalseS
 end.

Lemma sctors_corr_np_left Cs Ct k c : sctors_corr_np Cs Ct -> nth_error Cs k = Some c ->
 match nth_error Ct k with
 | Some t => sfields_corr g kt mt selt v ut caps Bs gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) Es0 (tenv g wt Cap Et0 Gs)
 | None => FalseS end.
Proof.
 revert Ct k. induction Cs as [|c0 Cs IH]; intros [|t Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.
Lemma sctors_corr_np_right Cs Ct k t : sctors_corr_np Cs Ct -> nth_error Ct k = Some t ->
 match nth_error Cs k with
 | Some c => sfields_corr g kt mt selt v ut caps Bs gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) Es0 (tenv g wt Cap Et0 Gs)
 | None => FalseS end.
Proof.
 revert Ct k. induction Cs as [|c0 Cs IH]; intros [|t0 Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.

Lemma ctel_split k t : nth_error bt.(ind_ctors) k = Some t ->
 List.rev t.(cstr_args) = Cap ++ skipn ncap (List.rev t.(cstr_args)).
Proof. intros e. rw -{1}(firstn_skipn ncap (List.rev t.(cstr_args))). now rw (cap_shape k t e). Qed.

Lemma cindices_split k t gv rv : nth_error bt.(ind_ctors) k = Some t -> #|gv| = ncap ->
 cindices g wt mt t Bs (gv ++ rv) ≡
 gv ++ map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap Et0 gv) rv)) (skipn ncap t.(cstr_indices)).
Proof.
 intros e hl. unfold cindices, ctel. fold Et0.
 have es := ctel_split k t e. set R := skipn ncap (List.rev t.(cstr_args)) in es |- *.
 rw es (tenv_app_none g wt Cap Cap_none).
 rw Cap_length -hl firstn_app_len skipn_app_len. rw hl.
 rw -{1}(firstn_skipn ncap t.(cstr_indices)) map_app.
 exact (fequal (fun l => l ++ _) (capix_val k t e gv rv hl)).
Qed.

Theorem tau_source_realization_np Is : sctors_corr_np b.(ind_ctors) bt.(ind_ctors) ->
 timg i (Gs ++ Is) ≡ ind_sem gs md b us v (As0 ++ Gs ++ Is).
Proof.
 intros corr. have Asl : #|As0 ++ Gs| = md.(ind_npars) by rw length_app Gs_length.
 rw app_assoc. apply ZFext; intros y member.
 - destruct (tau_img_elim Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length
               i _ y si member) as [x r].
   have step := nested_lfp_unfold _ (tau_operator_mono g kt mt selt caps ut v Bs) _ r.
   unfold tau_operator in step; cbn in step. rw si hbt in step.
   destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
   destruct step as [values [values' [fields [hi [cx cy]]]]].
   have c' := sctors_corr_np_right _ _ k ct corr tk. revert c'.
   destruct (nth_error b.(ind_ctors) k) as [c|] eqn:fk; intro c'; [|destruct c'].
   destruct (sshape k c fk) as [ns ass].
   have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k ct tk si.
   rw (ctel_split k ct tk) in nt fields.
   destruct (Forall_app _ _ _ nt) as [_ ntr].
   destruct (tau_fields_split g kt mt selt ut v _ Cap Cap_none _ 0 _ values values' fields) as [f1 f2].
   rw Cap_length in f1 f2.
   destruct (tau_fields_fixed_inv g kt mt selt ut v _ Cap Cap_none 0 _ _ _ Cap_fixed f1) as [[hl hv] _].
   rw Cap_length in hl. have hl' := eqS_nat _ _ hl.
   have hi2 := cindices_split k ct (firstn ncap values) (skipn ncap values) tk hl'.
   rw -{1}(firstn_skipn ncap values) in hi. have hi3 := trans (sym hi2) hi.
   destruct (app_eqS_split _ _ _ _ (eq_trans hl' (eq_sym Gs_length)) hi3) as [eg ei].
   rw Nat.add_0_r in f2.
   have f2' := transpS (fun l => tau_fields g kt mt selt ut v trel ncap (tenv g wt Cap Et0 l)
                  (skipn ncap (List.rev ct.(cstr_args))) (skipn ncap values) (skipn ncap values')) eg f2.
   destruct (sfields_fwd Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length Bs_fit
               gs us ks _ _ _ _ ncap _ _ (skipn ncap values) (skipn ncap values') ns ntr c' f2') as [[len sat] hix].
   have ei' := transpS (fun l => map (interp g wt (tenv g wt (skipn ncap (List.rev ct.(cstr_args))) (tenv g wt Cap Et0 l)
                  (skipn ncap values))) (skipn ncap ct.(cstr_indices)) ≡ Is) eg ei.
   rw ci in cy.
   assert (fits : ctor_fits gs ws md b (As0 ++ Gs) Is k (skipn ncap values')).
   { unfold ctor_fits. rw fk. split; [|split; [exact sat|exact (trans hix ei')]].
     rw ass. rw List.length_rev in len. exact len. }
   have hin := ind_sem_intro gs md b k us v (As0 ++ Gs) Is _ Asl fits.
   unfold ctor_sem, ctor_val in hin. rw hsort -Asl skipn_app_len in hin.
   exact (transpS (fun z => z ∈ _) (sym cy) hin).
 - destruct (ind_sem_elim gs md b us v (As0 ++ Gs) Is y Asl member) as [k [bs [hy fits]]].
   unfold ctor_fits in fits. destruct (nth_error b.(ind_ctors) k) as [c|] eqn:fk; [|destruct fits].
   destruct fits as [len [sat hix]].
   have c' := sctors_corr_np_left _ _ k c corr fk. revert c'.
   destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
   destruct (sshape k c fk) as [ns ass].
   have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k ct tk si.
   rw (ctel_split k ct tk) in nt.
   destruct (Forall_app _ _ _ nt) as [_ ntr].
   rw ass -(List.length_rev c.(cstr_args)) in len.
   destruct (sfields_bwd Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length
               gs us ks _ _ _ _ ncap _ _ bs ns ntr c' len sat) as [rv [fields hi2]].
   assert (f1 : tau_fields g kt mt selt ut v trel 0 Et0 Cap Gs Gs).
   { apply (tau_fields_fixed_intro g kt mt selt ut v _ Cap Cap_none 0 Et0 Gs Cap_fixed); [|exact Gs_sat].
     now rw Cap_length. }
   assert (fall : tau_fields g kt mt selt ut v trel 0 Et0 (List.rev ct.(cstr_args)) (Gs ++ rv) (Gs ++ bs)).
   { rw (ctel_split k ct tk). apply (tau_fields_join g kt mt selt ut v trel Cap Cap_none); [exact f1|].
     rw Cap_length Nat.add_0_r. exact fields. }
   apply (tau_img_intro Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length Bs_fit
            i _ ⟨tag k;enc (Gs ++ rv)⟩ y si).
   apply (nested_lfp_closed _ (tau_operator_mono g kt mt selt caps ut v Bs)).
   unfold tau_operator; cbn. rw si hbt. exists k. rw tk. exists (Gs ++ rv), (Gs ++ bs).
   split; [exact fall|split; [|split; [reflexivity|]]].
   + exact (trans (cindices_split k ct Gs rv tk Gs_length) (fequal (fun l => Gs ++ l) (trans (sym hi2) hix))).
   + rw ci -Gs_length skipn_app_len. unfold ctor_val in hy. rw hsort in hy. exact hy.
Qed.
End TSourceNp.
End TauSourceNp.

(* ======== part: former ModelNestedTauSctorsNp.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (i) (run 134): the constructor correspondence
    of a source body with non-uniform parameters, read off the one of the
    transformed block [md′]

    [tau_source_realization_np] (ModelNestedTauSourceNp.v) needs
    [sctors_corr_np] between the constructors of a body of the source
    block [md] (read at the parameters [As0 ++ Gs]) and those of the
    compiled body.  The compile works on [md′ = mvp_np_md md], whose
    constructors are [mvp_np_ctor gs c]: the non-uniform parameters [gs]
    become the first fields and the first result indices.  The old
    correspondence [sctors_corr] (as given by [tau_sctors_corr] for any
    source block, here [md′] at the parameters [As0]) therefore starts with
    [ncap] fixed fields on both sides; [sctors_corr_np_of_np_md] drops them
    at the values [Gs] and drops the matching leading indices.

    - [sfields_corr_prefix]: an all-fixed common prefix of fields is
      consumed at given values;
    - [sfields_corr_ixs]: equal-length leading index prefixes are dropped;
    - [penv_np_split]: the parameter environment of [md] at [As0 ++ Gs] is
      the one of [md′] at [As0] extended by [gs] at [Gs];
    - [sctors_corr_np_of]: the reduction for any constructor list;
    - [sctors_corr_np_of_np_md]: the instance at a body of [mvp_np_md md].

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.

Module TauSctorsNp.

Section Prefix.
Context {cf : checker_flags} (g gs : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (us : Instance.t) (ks : kername).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.

Lemma sfields_corr_prefix (U1 : context) : Forall (fun d => d.(decl_body) = None) U1 ->
  forall (T1 : context) q T2 U2 ixs ixt Es Et vs,
  Forall (fun d => d.(decl_body) = None) T1 -> #|T1| = #|U1| ->
  (forall q' d, nth_error U1 q' = Some d ->
     classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q' + q) d.(decl_type) = ik_fixed) ->
  #|vs| = #|U1| -> tsat g wt U1 Et vs ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q (T1 ++ T2) (U1 ++ U2) ixs ixt Es Et ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks (#|U1| + q) T2 U2 ixs ixt (tenv gs ws T1 Es vs) (tenv g wt U1 Et vs).
Proof.
  induction 1 as [|d U1 body _ IH]; intros T1 q T2 U2 ixs ixt Es Et vs hT hl hfix hvs hsat h.
  - destruct T1; [|discriminate]. exact h.
  - destruct T1 as [|s T1]; [discriminate|]. destruct vs as [|a vs]; [discriminate|].
    have bs := Forall_inv hT. have hT' := Forall_inv_tail hT.
    cbn in h. destruct h as [_ h].
    cbn in hsat. rw body in hsat. cbn in hsat. destruct hsat as [ha hsat].
    have e0 := hfix 0 d eq_refl. cbn in e0.
    have h' := h a a ltac:(unfold sfield_link; rw e0; split; [reflexivity|exact ha]).
    cbn [tenv]. rw body bs. cbn [hd tl length].
    replace (S #|U1| + q) with (#|U1| + S q) by lia.
    apply (IH T1 (S q) T2 U2 ixs ixt (scons a Es) (scons a Et) vs hT'); [now injection hl| |now injection hvs|exact hsat|exact h'].
    intros q' d' e. rw Nat.add_succ_r. exact (hfix (S q') d' e).
Qed.

Lemma sfields_corr_ixs (Ts : context) : forall Tt q l1 l2 r1 r2 Es Et, #|l1| = #|r1| ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt (l1 ++ l2) (r1 ++ r2) Es Et ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt l2 r2 Es Et.
Proof.
  induction Ts as [|s Ts IH]; intros [|t Tt] q l1 l2 r1 r2 Es Et hl h; cbn in h |- *; try (destruct h; fail).
  - rw !map_app in h.
    have hl' : #|map (interp gs ws Es) l1| = #|map (interp g wt Et) r1| by rw !length_map.
    destruct (app_eqS_split _ _ _ _ hl' h) as [_ h2]. exact h2.
  - destruct h as [h1 h2]. split; [exact h1|].
    intros a a' hk. exact (IH Tt (S q) l1 l2 r1 r2 _ _ hl (h2 a a' hk)).
Qed.

End Prefix.

(** The parameter environment of the source block at [As0 ++ Gs]. *)
Lemma penv_np_split g w (md md' : mutual_inductive_body) (gsrc : context) As0 Gs :
  md.(ind_params) = gsrc ++ md'.(ind_params) ->
  Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)) -> #|As0| = #|md'.(ind_params)| ->
  penv g w md (As0 ++ Gs) = tenv g w (List.rev gsrc) (penv g w md' As0) Gs.
Proof.
  intros hp hn hA. unfold penv, ptel. rw hp List.rev_app_distr.
  rw (tenv_app_none g w _ hn). rw List.length_rev -hA firstn_app_len skipn_app_len. reflexivity.
Qed.

Section Reduce.
Context {cf : checker_flags} (g gs : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (us : Instance.t) (ks : kername)
  (md md' : mutual_inductive_body) (ncap : nat) (As0 Gs : list ZFSet) (gsrc Cap : context).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.
Let Et0 := penv g wt mt Bs.
Context (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params))) (hAs : #|As0| = #|md'.(ind_params)|)
  (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc)) (gsrc_length : #|gsrc| = ncap)
  (gsrc_ca : context_assumptions gsrc = ncap) (Gs_length : #|Gs| = ncap)
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
  (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
  (Gs_sat : tsat g wt Cap Et0 Gs).

Lemma sctors_corr_np_of (Cs Ct : list constructor_body) :
  Forall (fun t => firstn ncap (List.rev t.(cstr_args)) = Cap /\ ncap <= #|t.(cstr_indices)|) Ct ->
  sctors_corr g kt mt selt v ut caps Bs gs md' us As0 ks (map (mvp_np_ctor gsrc) Cs) Ct ->
  sctors_corr_np g kt mt selt v ut caps Bs gs md us ncap As0 Gs ks Cap Cs Ct.
Proof.
  revert Ct. induction Cs as [|c Cs IH]; intros [|t Ct] hCt h; cbn in h |- *; try (destruct h; fail); [exact ttS|].
  destruct (Forall_inv hCt) as [hcap hix]. have hCt' := Forall_inv_tail hCt.
  destruct h as [h1 h2]. split; [|exact (IH Ct hCt' h2)].
  cbn in h1. rw List.rev_app_distr in h1.
  rw -{1}(firstn_skipn ncap (List.rev t.(cstr_args))) hcap in h1.
  have hp := sfields_corr_prefix g gs kt mt selt v ut caps Bs us ks Cap Cap_none (List.rev gsrc) 0 _ _ _ _ _ _ Gs
    gsrc_none ltac:(now rw List.length_rev gsrc_length Cap_length) Cap_fixed
    ltac:(now rw Gs_length Cap_length) Gs_sat h1.
  rw Cap_length Nat.add_0_r in hp.
  rw -(penv_np_split gs ws md md' gsrc As0 Gs hparams hpn hAs) in hp.
  rw -{1}(firstn_skipn ncap t.(cstr_indices)) in hp.
  refine (sfields_corr_ixs g gs kt mt selt v ut caps Bs us ks _ _ _ _ _ _ _ _ _ _ hp).
  rw to_extended_list_k_length gsrc_ca. rw length_firstn. lia.
Qed.

End Reduce.

Lemma ca_none (Γ : context) : Forall (fun d => d.(decl_body) = None) Γ -> context_assumptions Γ = #|Γ|.
Proof. induction 1 as [|d Γ e _ IH]; [reflexivity|]. cbn. rw e. cbn. now rw IH. Qed.

(** The instance at a body of [md′ = mvp_np_md md]. *)
Lemma sctors_corr_np_of_np_md {cf : checker_flags} (g gs : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (us : Instance.t) (ks : kername)
  (md : mutual_inductive_body) (As0 Gs : list ZFSet) (Cap : context) (i : nat) (b : one_inductive_body) (Ct : list constructor_body) :
  mvp_np_okbw md = true ->
  nth_error md.(ind_bodies) i = Some b ->
  #|As0| = #|(mvp_np_md md).(ind_params)| -> #|Gs| = mvp_np_k md ->
  Forall (fun d => d.(decl_body) = None) Cap -> #|Cap| = mvp_np_k md ->
  (forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed) ->
  tsat g (subst_instance_valuation ut v) Cap (penv g (subst_instance_valuation ut v) mt Bs) Gs ->
  Forall (fun t => firstn (mvp_np_k md) (List.rev t.(cstr_args)) = Cap /\ mvp_np_k md <= #|t.(cstr_indices)|) Ct ->
  (forall b', nth_error (mvp_np_md md).(ind_bodies) i = Some b' ->
     sctors_corr g kt mt selt v ut caps Bs gs (mvp_np_md md) us As0 ks b'.(ind_ctors) Ct) ->
  sctors_corr_np g kt mt selt v ut caps Bs gs md us (mvp_np_k md) As0 Gs ks Cap b.(ind_ctors) Ct.
Proof.
  intros hok hb hA hG cn cl cf' gsat hCt hcorr.
  have hb' : nth_error (mvp_np_md md).(ind_bodies) i = Some (mvp_np_body (mvp_np_gs md) b).
  { rw (mvp_np_md_bodies_w md hok) nth_error_map hb. reflexivity. }
  have hc := hcorr _ hb'. cbn in hc.
  have hpa : forallb is_assumption md.(ind_params) by move: (proj1 (mvp_np_okbw_spec md) hok) => [_ [_ h]].
  have hnone : forall Γ : context, forallb is_assumption Γ -> Forall (fun d => d.(decl_body) = None) Γ.
  { intros Γ h. apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) h d hd).
    rw /is_assumption. by case: decl_body. }
  have hsplit : md.(ind_params) = mvp_np_gs md ++ (mvp_np_md md).(ind_params).
  { rw (mvp_np_md_params_w md hok). symmetry. exact (mvp_np_params_split md). }
  have hall : Forall (fun d => d.(decl_body) = None) md.(ind_params) := hnone _ hpa.
  rw hsplit in hall. apply Forall_app in hall. destruct hall as [hgs hps].
  have hgl := mvp_np_gs_length_w md hok.
  refine (sctors_corr_np_of g gs kt mt selt v ut caps Bs us ks md (mvp_np_md md) (mvp_np_k md) As0 Gs (mvp_np_gs md) Cap
    hsplit (Forall_rev hps) hA (Forall_rev hgs) hgl _ hG cn cl cf' gsat b.(ind_ctors) Ct hCt hc).
  rw -hgl. exact (ca_none _ hgs).
Qed.

End TauSctorsNp.

(* ======== part: former ModelNestedTauNewIndNp.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (ii) core (run 134): the τ image of a source
    body with non-uniform parameters at arbitrary fitting arguments

    The [_np] twin of [tau_sem_nil] (ModelNestedTauNewIndG.v), the
    equation behind [ni_ind]: for arguments [args] fitting the parameters
    of the source block [md] (all [md.(ind_npars) = npt + ncap] of them),
    the τ image of the compiled body at the target parameters
    [firstn npt args] and the indices [skipn npt args] (the non-uniform
    parameters [Gs] followed by the source indices) is [ind_sem] of the
    source body at [args].  It is [tau_source_realization_np] at the split
    [args = As0 ++ Gs ++ Is]; the target parameter fit and [Gs_sat] are
    read off [pars_fit] of [md] through the parameter split
    [md.(ind_params) = gsrc ++ md'.(ind_params)] and two transfer
    hypotheses (the source-to-target agreement of the parameter
    telescopes, as [params_tagree] in NewIndG).

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSctorsNp.

Module TauNewIndNp.

(** A telescope of assumptions reads only its first [#|T|] values. *)
Lemma tsat_app_extra g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  forall γ bs cs, #|bs| = #|T| -> tsat g w T γ (bs ++ cs) -> tsat g w T γ bs.
Proof.
  induction 1 as [|d T e _ IH]; intros γ bs cs hl h; [exact ttS|].
  destruct bs as [|a bs]; [discriminate|]. cbn in h |- *. rw e in h |- *. cbn in h |- *.
  destruct h as [h1 h2]. split; [exact h1|]. exact (IH _ bs cs ltac:(now injection hl) h2).
Qed.

Lemma tenv_app_extra g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  forall γ bs cs, #|bs| = #|T| -> tenv g w T γ (bs ++ cs) = tenv g w T γ bs.
Proof.
  induction 1 as [|d T e _ IH]; intros γ bs cs hl; [reflexivity|].
  destruct bs as [|a bs]; [discriminate|]. cbn. rw e. cbn. exact (IH _ bs cs ltac:(now injection hl)).
Qed.

Section SemNilNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (gs : genv) (md md' : mutual_inductive_body) (us : Instance.t) (ncap : nat) (gsrc : context)
 (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
 (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
 (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc))
 (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
 (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
 (i : nat) (b bt : one_inductive_body)
 (hbt : nth_error mt.(ind_bodies) i = Some bt) (si : selt i = true) (ci : caps i = ncap)
 (hsort : Sort.is_propositional b.(ind_sort) = false)
 (sshape : forall k c, nth_error b.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (ks : kername).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall Bs k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap (penv g wt mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (fit_tr : forall As0, #|As0| = mt.(ind_npars) -> tsat gs ws (ptel md') junk As0 -> pars_fit g mt wt As0)
 (gs_tr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs -> tsat g wt Cap (penv g wt mt As0) Gs)
 (corr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap -> pars_fit g mt wt As0 ->
    tsat g wt Cap (penv g wt mt As0) Gs ->
    sctors_corr_np g kt mt selt v ut caps As0 gs md us ncap As0 Gs ks Cap b.(ind_ctors) bt.(ind_ctors)).

Theorem tau_sem_nil_np args : pars_fit gs md ws args ->
  tau_img g kt mt selt caps ut v (firstn mt.(ind_npars) args) i (skipn mt.(ind_npars) args) ≡ ind_sem gs md b us v args.
Proof.
  intros hf. have hl := pars_fit_len _ _ _ _ hf. rw hnp in hl.
  destruct hf as [_ hs]. rw hnp /ptel hparams List.rev_app_distr in hs.
  set As0 := firstn mt.(ind_npars) args. set R := skipn mt.(ind_npars) args.
  set Gs := firstn ncap R. set Is := skipn ncap R.
  have hA : #|As0| = mt.(ind_npars) by rw /As0 length_firstn; lia.
  have hG : #|Gs| = ncap by rw /Gs /R length_firstn length_skipn; lia.
  have eargs : firstn (mt.(ind_npars) + ncap) args = As0 ++ Gs by rw firstn_add.
  rw eargs in hs. apply tsat_app in hs. destruct hs as [h1 h2].
  have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
  { rw (ca_none _ hpn) List.length_rev hA hnpt. reflexivity. }
  rw hca skipn_app_len in h2.
  have hl' : #|As0| = #|List.rev md'.(ind_params)| by rw List.length_rev hnpt hA.
  rw (tenv_app_extra gs ws _ hpn junk As0 Gs hl') in h2.
  have h1' := tsat_app_extra gs ws _ hpn junk As0 Gs hl' h1.
  have bfit := fit_tr As0 hA h1'.
  have gsat := gs_tr As0 Gs hA hG h2.
  have e := tau_source_realization_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi
    As0 hA bfit gs md us ncap As0 Gs ltac:(rw hA hnp; reflexivity) hG i b bt hbt si ci hsort sshape ks
    Cap Cap_none Cap_length Cap_fixed cap_shape (capix_val As0) gsat Is (corr As0 Gs hA hG bfit gsat).
  have eR : R = Gs ++ Is by rw /Gs /Is firstn_skipn.
  have ea : args = As0 ++ Gs ++ Is by rw -eR /As0 /R firstn_skipn.
  rw eR. rw [in ind_sem _ _ _ _ _ args]ea. exact e.
Qed.

End SemNilNp.
End TauNewIndNp.

(* ======== part: former ModelNestedTauCapNp.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the capture hypotheses of the [_np]
    source realization, from the syntactic shape of the target constructors

    [tau_sem_nil_np] (ModelNestedTauNewIndNp.v) and
    [tau_source_realization_np] (ModelNestedTauSourceNp.v) take three
    hypotheses on the leading captures [Cap] of the target body [bt]:
    [Cap_fixed] (every capture field is classified [ik_fixed]), [cap_shape]
    (the first [ncap] fields of every target constructor are [Cap]) and
    [capix_val] (the first [ncap] result indices read back the capture
    values).  Here they are reduced to syntax:
    - [classify_ifield_noocc]: a field without occurrence of the target is
      [ik_fixed], hence [Cap_fixed_of_noocc];
    - [capix_val_rels]: indices that are the variables of the captures,
      [to_extended_list_k (rev Cap) #|rest|] under [rest] further fields,
      read back the capture values, hence [capix_val_of_rels];
    - [cap_shape_of_split]: a constructor whose reversed arguments split
      as [Cap ++ rest] has [firstn ncap (rev args) = Cap].
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.

Module TauCapNp.

(** A field without occurrence of the target is fixed. *)
Lemma indexed_rec_noocc kt sel uv n depth t : no_ind_occ kt t -> indexed_rec kt sel uv n depth t = None.
Proof.
  destruct t; cbn; try reflexivity.
  move=> /andP [hne _]. move: hne. case: (eqb_spec kt (inductive_mind ind)) => [e|ne] //= _.
  case: (eqb_spec (inductive_mind ind) kt) => [e'|_] //=. by subst.
Qed.

Lemma classify_ifield_noocc kt sel uv n depth t : no_ind_occ kt t -> classify_ifield kt sel uv n depth t = ik_fixed.
Proof.
  intros h. rw /classify_ifield (indexed_rec_noocc _ _ _ _ _ _ h).
  destruct t; try reflexivity. cbn in h. move/andP: h => [_ hB].
  case: Sort.is_propositional => //. by rw (indexed_rec_noocc _ _ _ _ _ _ hB).
Qed.

Lemma Cap_fixed_of_noocc kt sel uv n (Cap : context) :
  (forall q d, nth_error Cap q = Some d -> no_ind_occ kt d.(decl_type)) ->
  forall q d, nth_error Cap q = Some d -> classify_ifield kt sel uv n (q + 0) d.(decl_type) = ik_fixed.
Proof. intros h q d hd. exact (classify_ifield_noocc _ _ _ _ _ _ (h q d hd)). Qed.

(** The variables of the captures read back the capture values. *)
Lemma capix_val_rels g w γ (Cap rest : context) gv rv :
  Forall (fun d => d.(decl_body) = None) Cap -> #|gv| = #|Cap| ->
  map (interp g w (tenv g w rest (tenv g w Cap γ gv) rv)) (to_extended_list_k (List.rev Cap) #|rest|) ≡ gv.
Proof.
  intros hn hl.
  rw -(Nat.add_0_r #|rest|) to_extended_list_k_lift map_map.
  refine (trans (map_eqS_all _ (fun t => interp g w (fun n => tenv g w Cap γ gv n) t) _ _) _).
  { intros t. refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intros n. exact (tenv_shift _ _ _ _ _ n). }
  apply (to_extended_list_sem g w w (List.rev Cap) γ gv).
  - rw context_assumptions_rev hl. clear hl. induction hn as [|d Cap e _ IH]; [reflexivity|].
    cbn. rw e. cbn. congruence.
  - intros i _. rw List.rev_involutive. reflexivity.
Qed.

(** The [capix_val] hypothesis, from the syntactic shape of a constructor:
    its first [ncap] reversed arguments are [Cap] and its first [ncap]
    result indices are the variables of [Cap]. *)
Lemma capix_val_of_rels g w γ (Cap : context) ncap (t : constructor_body) gv rv :
  Forall (fun d => d.(decl_body) = None) Cap -> #|Cap| = ncap -> #|gv| = ncap ->
  firstn ncap t.(cstr_indices) = to_extended_list_k (List.rev Cap) (#|t.(cstr_args)| - ncap) ->
  ncap <= #|t.(cstr_args)| ->
  map (interp g w (tenv g w (skipn ncap (List.rev t.(cstr_args))) (tenv g w Cap γ gv) rv))
    (firstn ncap t.(cstr_indices)) ≡ gv.
Proof.
  intros hn hl hg ei hle. rw ei.
  have -> : #|t.(cstr_args)| - ncap = #|skipn ncap (List.rev t.(cstr_args))| by rw length_skipn List.length_rev.
  apply capix_val_rels; [exact hn|congruence].
Qed.

(** The [cap_shape] hypothesis, from a split of the reversed arguments. *)
Lemma cap_shape_of_split (Cap : context) ncap (t : constructor_body) rest :
  #|Cap| = ncap -> List.rev t.(cstr_args) = Cap ++ rest -> firstn ncap (List.rev t.(cstr_args)) = Cap.
Proof. intros hl e. rw e -hl firstn_app Nat.sub_diag firstn_O app_nil_r firstn_all //. Qed.

End TauCapNp.

(* ======== part: former ModelNestedTauGsFitNp.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the fitness of the moved parameters
    from membership in the target

    [ni_sub] for the [_np] source realization must recover, from an element
    of the target family, that the moved non-uniform parameters [Gs] fit
    the leading captures [Cap].  The target body carries them as its first
    [ncap] result indices, read back by the captures ([capix_val]).  So the
    first [ncap] fields of any constructor value of the target family at
    [Bs ++ (Gs ++ Is)] are [Gs] and satisfy [Cap]: [cap_fit_of_fits],
    [cap_fit_of_mem].
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.

Module TauGsFitNp.

Lemma eqS_nat_eq (n m : nat) : n ≡ m -> n = m.
Proof.
  intros e. destruct (Nat.eq_dec n m) as [h|h]; [exact h|].
  have hb := transpS (fun x => if Nat.eqb n x then TrueS else FalseS) e
               ltac:(cbn; rw Nat.eqb_refl; exact ttS).
  cbn in hb. rw (proj2 (Nat.eqb_neq n m) h) in hb. destruct hb.
Qed.

Lemma context_assumptions_none (T : context) :
  Forall (fun d => d.(decl_body) = None) T -> context_assumptions T = #|T|.
Proof. induction 1 as [|d T e _ IH]; [reflexivity|]. cbn. now rw e IH. Qed.

Lemma map_eqS_all' {A} (f f' : A -> ZFSet) l : (forall a, f a ≡ f' a) -> map f l ≡ map f' l.
Proof. intros h. apply map_eqS. induction l as [|a l IH]; [exact All_nil|exact (All_cons (box (h a)) IH)]. Qed.

(** The constructor-level statement. *)
Lemma cap_fit_of_fits g w mt bt (Cap : context) ncap pv Gs Is k bs
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap) (Gs_length : #|Gs| = ncap)
  (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
  (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g w (tenv g w (skipn ncap (List.rev t.(cstr_args))) (tenv g w Cap (penv g w mt pv) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
  (sshape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|) :
  (forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|) ->
  ctor_fits g w mt bt pv (Gs ++ Is) k bs -> tsat g w Cap (penv g w mt pv) Gs.
Proof.
  intros hle. rw /ctor_fits. destruct (nth_error (ind_ctors bt) k) as [t|] eqn:ht; [|intros []].
  intros [hbs [hsat hidx]].
  have hl := eqS_nat_eq _ _ hbs. rw (sshape _ _ ht ltac:(rw Cap_length; exact (hle _ _ ht))) in hl.
  have hn := hle _ _ ht.
  have esp : List.rev t.(cstr_args) = Cap ++ skipn ncap (List.rev t.(cstr_args)).
  { rw -(cap_shape _ _ ht). symmetry. apply firstn_skipn. }
  have ca : context_assumptions Cap = ncap by rw context_assumptions_none // Cap_length.
  rw /ctel esp in hsat. destruct (fstS (tsat_app _ _ _ _ _ _) hsat) as [h1 _].
  set gv := firstn ncap bs.
  have hgv : #|gv| = ncap by rw /gv length_firstn hl; lia.
  have e0 : bs = gv ++ skipn ncap bs by rw /gv firstn_skipn.
  rw e0 in h1.
  have h1' := tsat_args_app g w Cap (penv g w mt pv) gv (skipn ncap bs) ltac:(rw ca hgv; lia) h1.
  refine (transpS (tsat g w Cap (penv g w mt pv)) _ h1').
  have hc := capix_val _ _ ht gv (skipn ncap bs) hgv.
  rw /cindices /ctel in hidx.
  have fa : firstn ncap (Gs ++ Is) = Gs.
  { rw firstn_app Gs_length Nat.sub_diag firstn_O app_nil_r. apply firstn_all2. lia. }
  have e2 := fequal (firstn ncap) hidx. rw fa firstn_map in e2.
  refine (trans (sym hc) (trans _ e2)).
  apply map_eqS_all'. intros x. apply interp_ext. intros j.
  set R := skipn ncap (List.rev (cstr_args t)) in esp |- *. rw esp. refine (trans _ (sym (tenv_app _ _ _ _ _ _ j))). rw ca.
  apply tenv_ext. intros j'. rw -(firstn_skipn ncap bs).
  apply sym. apply tenv_args_app. rw ca hgv. lia.
Qed.

(** The membership-level statement: an element of the target family at
    [pv ++ (Gs ++ Is)] witnesses that [Gs] fits the captures. *)
Lemma cap_fit_of_mem g mt bt u v (Cap : context) ncap pv Gs Is x
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap) (Gs_length : #|Gs| = ncap)
  (pv_length : #|pv| = mt.(ind_npars))
  (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
  (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g (subst_instance_valuation u v) (tenv g (subst_instance_valuation u v) (skipn ncap (List.rev t.(cstr_args)))
      (tenv g (subst_instance_valuation u v) Cap (penv g (subst_instance_valuation u v) mt pv) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
  (sshape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|)
  (hle : forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|) :
  x ∈ ind_sem g mt bt u v (pv ++ (Gs ++ Is)) -> tsat g (subst_instance_valuation u v) Cap (penv g (subst_instance_valuation u v) mt pv) Gs.
Proof.
  intros hx. destruct (ind_sem_elim g mt bt u v pv (Gs ++ Is) x pv_length hx) as [k [bs [_ hf]]].
  exact (cap_fit_of_fits g _ mt bt Cap ncap pv Gs Is k bs Cap_none Cap_length Gs_length cap_shape capix_val sshape hle hf).
Qed.

End TauGsFitNp.

(* ======== part: former ModelNestedTauSubNp.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the [ni_sub] core of the [_np]
    source realization

    An element [x] of the τ image of the compiled body at the target
    parameters [As] and the indices [Is] comes from an element [x'] of the
    target family at [As ++ Is].  If the target is sub-modeled ([hsub]: the
    target parameters fit and [x'] is in [ind_sem] of [bt]), then [Is]
    starts with the moved parameters [Gs] (at least [ncap] indices,
    [ncap_le_of_fits]), [Gs] fits the captures ([cap_fit_of_mem]), and with
    the backward parameter transfers ([fit_bwd], [gs_bwd]) the source
    arguments [As ++ Is] fit the source parameters ([pars_fit_np_join]);
    then [tau_sem_nil_np] puts [x] in [ind_sem] of the source body:
    [tau_sub_np].
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSctorsNp.
Import TauNewIndNp.
Import TauGsFitNp.

Module TauSubNp.

(** Extending the values of a telescope of assumptions. *)
Lemma tsat_app_extra_r g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  forall γ bs cs, #|bs| = #|T| -> tsat g w T γ bs -> tsat g w T γ (bs ++ cs).
Proof.
  induction 1 as [|d T e _ IH]; intros γ bs cs hl h; [exact ttS|].
  destruct bs as [|a bs]; [discriminate|]. cbn in h |- *. rw e in h |- *. cbn in h |- *.
  destruct h as [h1 h2]. split; [exact h1|]. exact (IH _ bs cs ltac:(now injection hl) h2).
Qed.

(** The source parameters from the target ones and the moved ones. *)
Lemma pars_fit_np_join gs ws (md md' : mutual_inductive_body) (gsrc : context) ncap
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (hnp : md.(ind_npars) = #|md'.(ind_params)| + ncap) (As0 Gs Is : list ZFSet) :
  #|As0| = #|md'.(ind_params)| -> #|Gs| = ncap ->
  tsat gs ws (ptel md') junk As0 -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs ->
  pars_fit gs md ws (As0 ++ Gs ++ Is).
Proof.
  intros hA hG h1 h2. split.
  - rw hnp !length_app hA hG. have -> : (#|ind_params md'| + ncap <=? #|ind_params md'| + (ncap + #|Is|)) = true by apply Nat.leb_le; lia.
    exact ttS.
  - rw hnp /ptel hparams List.rev_app_distr.
    have e : firstn (#|md'.(ind_params)| + ncap) (As0 ++ Gs ++ Is) = As0 ++ Gs.
    { rw app_assoc firstn_app length_app hA hG Nat.sub_diag firstn_O app_nil_r. apply firstn_all2. rw length_app. lia. }
    rw e. apply tsat_app. split.
    + refine (tsat_app_extra_r gs ws _ hpn junk As0 Gs ltac:(rw List.length_rev; exact hA) h1).
    + have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
      { rw (ca_none _ hpn) List.length_rev hA. reflexivity. }
      rw hca skipn_app_len.
      rw (tenv_app_extra gs ws _ hpn junk As0 Gs ltac:(rw List.length_rev; exact hA)). exact h2.
Qed.

(** A constructor value of the target at [iv] has at least [ncap] indices. *)
Lemma ncap_le_of_fits g w mt bt (Cap : context) ncap pv iv k bs
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
  (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g w (tenv g w (skipn ncap (List.rev t.(cstr_args))) (tenv g w Cap (penv g w mt pv) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
  (sshape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|)
  (hle : forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|) :
  ctor_fits g w mt bt pv iv k bs -> ncap <= #|iv|.
Proof.
  intros hfit. destruct (le_dec ncap #|iv|) as [hok|hko]; [exact hok|].
  refine (match (_ : FalseS) with end). revert hfit.
  rw /ctor_fits. destruct (nth_error (ind_ctors bt) k) as [t|] eqn:ht; [|intros []].
  intros [hbs [_ hidx]].
  have hl := eqS_nat_eq _ _ hbs. rw (sshape _ _ ht ltac:(rw Cap_length; exact (hle _ _ ht))) in hl.
  have hn := hle _ _ ht.
  have hgv : #|firstn ncap bs| = ncap by rw length_firstn hl; lia.
  have hc := capix_val _ _ ht (firstn ncap bs) (skipn ncap bs) hgv.
  have e1 := eqS_nat_eq _ _ (fequal (@List.length ZFSet) hc). rw length_map length_firstn hgv in e1.
  have e2 := eqS_nat_eq _ _ (fequal (@List.length ZFSet) hidx). rw /cindices length_map in e2.
  destruct (hko ltac:(lia)).
Qed.

Section SubNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (gs : genv) (md md' : mutual_inductive_body) (us : Instance.t) (ncap : nat) (gsrc : context)
 (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
 (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
 (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc))
 (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
 (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
 (i : nat) (b bt : one_inductive_body)
 (hbt : nth_error mt.(ind_bodies) i = Some bt) (si : selt i = true) (ci : caps i = ncap)
 (hsort : Sort.is_propositional b.(ind_sort) = false)
 (sshape : forall k c, nth_error b.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (ks : kername).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall Bs k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap (penv g wt mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (fit_tr : forall As0, #|As0| = mt.(ind_npars) -> tsat gs ws (ptel md') junk As0 -> pars_fit g mt wt As0)
 (gs_tr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs -> tsat g wt Cap (penv g wt mt As0) Gs)
 (corr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap -> pars_fit g mt wt As0 ->
    tsat g wt Cap (penv g wt mt As0) Gs ->
    sctors_corr_np g kt mt selt v ut caps As0 gs md us ncap As0 Gs ks Cap b.(ind_ctors) bt.(ind_ctors)).

Context (fit_bwd : forall As0, #|As0| = mt.(ind_npars) -> pars_fit g mt wt As0 -> tsat gs ws (ptel md') junk As0)
 (gs_bwd : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat g wt Cap (penv g wt mt As0) Gs -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs)
 (bt_le : forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|)
 (bt_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|).

(** The [ni_sub] core. *)
Theorem tau_sub_np As Is x : #|As| = mt.(ind_npars) ->
  (forall x', x' ∈ g.(g_ind) (mkInd kt i) ut v (As ++ Is) -> pars_fit g mt wt As ∧ x' ∈ ind_sem g mt bt ut v (As ++ Is)) ->
  x ∈ tau_img g kt mt selt caps ut v As i Is ->
  pars_fit gs md ws (As ++ Is) ∧ x ∈ ind_sem gs md b us v (As ++ Is).
Proof.
  intros hA hsub hx.
  have hx0 := hx. unfold tau_img in hx0. rw hbt in hx0. apply ZFincomp in hx0.
  destruct (sndS hx0) as [x' [hx' _]].
  destruct (hsub x' hx') as [hpf hmem].
  destruct (ind_sem_elim g mt bt ut v As Is x' hA hmem) as [k [bs [_ hf]]].
  have hle := ncap_le_of_fits g wt mt bt Cap ncap As Is k bs Cap_none Cap_length (capix_val As) bt_shape bt_le hf.
  set Gs := firstn ncap Is. set Is' := skipn ncap Is.
  have hG : #|Gs| = ncap by rw /Gs length_firstn; lia.
  have eI : Is = Gs ++ Is' by rw /Gs /Is' firstn_skipn.
  rw eI in hmem.
  have gsat := cap_fit_of_mem g mt bt ut v Cap ncap As Gs Is' x' Cap_none Cap_length hG hA cap_shape (capix_val As)
    bt_shape bt_le hmem.
  have hfit := pars_fit_np_join gs ws md md' gsrc ncap hparams hpn ltac:(rw hnp hnpt; reflexivity) As Gs Is'
      ltac:(rw hA hnpt; reflexivity) hG (fit_bwd As hA hpf) (gs_bwd As Gs hA hG gsat).
  rw -eI in hfit.
  split; [exact hfit|].
  have e := tau_sem_nil_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi
    gs md md' us ncap gsrc hparams hpn hnpt hgl hnp i b bt hbt si ci hsort sshape ks
    Cap Cap_none Cap_length Cap_fixed cap_shape capix_val fit_tr gs_tr corr (As ++ Is) hfit.
  have e1 : firstn mt.(ind_npars) (As ++ Is) = As by rw -hA firstn_app_len.
  have e2 : skipn mt.(ind_npars) (As ++ Is) = Is by rw -hA skipn_app_len.
  rw e1 e2 in e. exact (transpS (fun X => x ∈ X) e hx).
Qed.

End SubNp.
End TauSubNp.

(* ======== part: former ModelNestedTauCapNpC.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the capture hypotheses at the
    np-compiled originals

    Composes the syntax of the np-compiled original constructors
    (NestedMvpNpCapSyn.v: [mvp_np_cap_shape], [mvp_np_capix],
    [mvp_np_cap_noocc]) with the model reductions (ModelNestedTauCapNp.v):
    for a target body all of whose constructors are [mvp_np_tctor c] with
    the moved parameters [gs] before the first occurrence, the captures
    [Cap := mvp_np_cap] satisfy [cap_shape], [capix_val], [Cap_fixed] (when
    the renamed [gs] do not mention the target) and the constructor shape
    premises [bt_le], [bt_shape] of [tau_sub_np].
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.
Import TauCapNp.

Module TauCapNpC.

Lemma ca_assumptions (Γ : context) : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|]. cbn. move/andP => [h1 h2].
  rw /is_assumption in h1. destruct (decl_body d); [discriminate|]. cbn. now rw IH.
Qed.

Section CapNpC.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (gs : context) (hgs : forallb is_assumption gs).
Context (u : Instance.t) (o : nat) (params : list nested_binder) (res : nat) (s : sort).
Context (hp : #|params| = mvp_npars md).
Context (bt : one_inductive_body)
  (hct : forall k t, nth_error bt.(ind_ctors) k = Some t -> exists c, t = mvp_np_tctor Σ kn target md gs target u o params res s c /\
     #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs))).

Let Cap := mvp_np_cap kn target md gs target u o.

Lemma np_cap_none : Forall (fun d => d.(decl_body) = None) Cap.
Proof. exact (mvp_np_cap_none kn target md gs target u o). Qed.

Lemma np_cap_length : #|Cap| = #|gs|.
Proof. exact (mvp_np_cap_length kn target md gs target u o). Qed.

Lemma np_cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn #|gs| (List.rev t.(cstr_args)) = Cap.
Proof. intros k t ht. destruct (hct k t ht) as [c [-> hocc]]. exact (@mvp_np_cap_shape hxf Σ kn target md gs target u o params res s c hocc). Qed.

Lemma np_bt_le : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|gs| <= #|t.(cstr_args)|.
Proof.
  intros k t ht. destruct (hct k t ht) as [c [-> hocc]].
  rw (@mvp_np_tctor_args_length hxf Σ kn target md gs target u o params res s c hocc). lia.
Qed.

Lemma np_bt_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
  context_assumptions t.(cstr_args) = #|t.(cstr_args)|.
Proof.
  intros k t ht _. destruct (hct k t ht) as [c [-> _]].
  rw /mvp_np_tctor /nested_declaration_constructor /mvp_original_constructor /=.
  apply ca_assumptions. rw forallb_rev. apply mvp_fields_assumption_ctx.
Qed.

Lemma np_capix_val g w γ : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = #|gs| ->
  map (interp g w (tenv g w (skipn #|gs| (List.rev t.(cstr_args))) (tenv g w Cap γ gv) rv))
    (firstn #|gs| t.(cstr_indices)) ≡ gv.
Proof.
  intros k t ht gv rv hl. have hle := np_bt_le k t ht.
  destruct (hct k t ht) as [c [-> hocc]].
  apply capix_val_of_rels; [exact np_cap_none|exact np_cap_length|exact hl| |exact hle].
  exact (@mvp_np_capix hxf Σ kn target md gs hgs target u o params res s hp c hocc).
Qed.

Lemma np_Cap_fixed sel uv n :
  (forall d, In d gs -> no_ind_occ target (nested_map_names (mvp_rename kn target) d.(decl_type))) ->
  forall q d, nth_error Cap q = Some d -> classify_ifield target sel uv n (q + 0) d.(decl_type) = ik_fixed.
Proof. intros h. apply Cap_fixed_of_noocc. exact (mvp_np_cap_noocc kn target md gs target u o h). Qed.

End CapNpC.
End TauCapNpC.

(* ======== part: former ModelNestedTauGenvNp.v ======== *)
Set Default Goal Selector "!".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (iii) (run 135): the τ step for a non-uniform block

    [nested_tau_step_at] reads the constructors and branches of the source
    block [kn] through those of the target [tg].  For the np compile the
    target constructors carry the moved parameters [Gs] as leading fields
    ([mt.(ind_npars) = md.(ind_npars) - ncap]), so [ctor_sem mt] and
    [ctor_sem md] differ (the encoded field list of the target starts with
    [Gs]).  [nested_tau_step_at_np] keeps the τ reading of the inductive
    types and reads the constructors and branches of [kn] from the source
    block itself, as [block_base] does: [ni_ctor] is then definitional and
    [ni_branch] holds for any interpretation, since the source telescopes
    are assumptions.
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauGenv.

Module TauGenvNp.

Definition nested_tau_step_at_np (g gt : genv) (kn tg : kername) (mt md : mutual_inductive_body) (caps : nat -> nat) : genv :=
 let s := nested_tau_step_at g gt kn tg mt caps #|md.(ind_bodies)| in
 mk_genv s.(g_const) s.(g_ind) (ctor_of g kn md) (branch_of g kn md).

Section GenvNp.
Context (g gt : genv) (kn tg : kername) (mt md : mutual_inductive_body) (caps : nat -> nat).
Let gn := nested_tau_step_at_np g gt kn tg mt md caps.

Lemma np_step_ind ind u v args :
  gn.(g_ind) ind u v args = (nested_tau_step_at g gt kn tg mt caps #|md.(ind_bodies)|).(g_ind) ind u v args.
Proof. reflexivity. Qed.

Lemma np_step_ind_kn j u v a : j < #|md.(ind_bodies)| ->
  gn.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a.
Proof. intros hj. rw /gn /nested_tau_step_at_np /nested_tau_step_at /= eqb_refl. by rw (proj2 (Nat.ltb_lt _ _) hj). Qed.

Lemma np_step_ok : genv_ok g -> genv_ok gt -> tau_nopib tg mt xpredT = true -> genv_ok gn.
Proof.
  intros hg hgt nopi.
  pose proof (nested_tau_step_at_ok g gt kn tg mt caps #|md.(ind_bodies)| hg hgt nopi) as hs.
  destruct hs as [hc [hi _]].
  pose proof (block_base_ok g kn md hg) as hb. destruct hb as [_ [_ [hk hbr]]].
  split; [exact hc|split; [exact hi|split; [exact hk|exact hbr]]].
Qed.

Lemma np_step_agree : genv_agree (fun c => negb (kn == c)) gn g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [intros; reflexivity|split; [|split]]; cbn.
  - intros ind u v args h. now rw (fr _ h).
  - intros ind k u v args h. rw /ctor_of. now rw (fr _ h).
  - intros ind k u v pv cv h. rw /branch_of. now rw (fr _ h).
Qed.

Lemma np_step_ctor j b k u v args : nth_error md.(ind_bodies) j = Some b ->
  gn.(g_ctor) (mkInd kn j) k u v args = ctor_sem md b k u v args.
Proof. intros hb. rw /gn /nested_tau_step_at_np /= /ctor_of /= eqb_refl hb. reflexivity. Qed.

Lemma np_step_branch j b k u v pv cv : nth_error md.(ind_bodies) j = Some b ->
  gn.(g_branch) (mkInd kn j) k u v pv cv = branch_sem g md b k u v pv cv.
Proof. intros hb. rw /gn /nested_tau_step_at_np /= /branch_of /= eqb_refl hb. reflexivity. Qed.

(** A branch over assumption telescopes does not read the interpretation. *)
Lemma branch_sem_assum g1 g2 b k u v pv cv :
  forallb is_assumption (ptel md) ->
  (forall c, In c b.(ind_ctors) -> forallb is_assumption (ctel c)) ->
  branch_sem g1 md b k u v pv cv ≡ branch_sem g2 md b k u v pv cv.
Proof.
  intros hp hc. rw /branch_sem.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hk; [|reflexivity].
  have hci := hc c (nth_error_In _ _ hk).
  apply map_eqS. induction (seq 0 #|cstr_args c|) as [|i l IH]; constructor; [|exact IH].
  constructor. apply tenv_assumptions_env; [exact hci|exact hci|reflexivity|].
  intros q. rw /penv. apply tenv_assumptions_env; [exact hp|exact hp|reflexivity|]. intros; reflexivity.
Qed.

Lemma np_step_branch_sem g' j b k u v pv cv : nth_error md.(ind_bodies) j = Some b ->
  forallb is_assumption (ptel md) ->
  (forall c, In c b.(ind_ctors) -> forallb is_assumption (ctel c)) ->
  gn.(g_branch) (mkInd kn j) k u v pv cv ≡ branch_sem g' md b k u v pv cv.
Proof. intros hb hp hc. rw (np_step_branch j b k u v pv cv hb). exact (branch_sem_assum _ _ b k u v pv cv hp hc). Qed.

End GenvNp.
End TauGenvNp.

(* ======== part: former ModelNestedTauSmallNp.v ======== *)
Set Default Goal Selector "1".
(** * Run 135 (A4): the fields of a non-uniform source constructor read through τ

    The [Fields] section of [ModelNestedTauNewIndG] ([tau_tsmall],
    [tau_tsat_bwd]) is stated inside the large context of the uniform
    block.  Here the same two lemmas are proved in the generic context of a
    selected target block [mt] (any selection [selt], any instance [ut]),
    and composed with the capture telescope [Cap] of the non-uniform
    compilation: the target constructor telescope is [Cap ++ rest], the
    moved parameters [Gs] fill [Cap], and the source fields correspond to
    [rest] read at [tenv Cap Et0 Gs] from the field position [ncap] on.
    - [tsmall_app_none], [tsat_app_none]: a telescope [Cap ++ R] at values
      [Gs] of [Cap];
    - [tau_rec_field_g], [tau_rec_preimage_g]: the recursive fields;
    - [tau_tsmall_g], [tau_tsat_bwd_g]: the generic Fields lemmas;
    - [tau_tsmall_np], [tau_tsat_bwd_np]: past the capture telescope.
    No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauSource.
Set Default Goal Selector "!".

Module TauSmallNp.

Lemma tsmall_app_none g w n (Cap R : context) : Forall (fun d => d.(decl_body) = None) Cap ->
  forall γ Gs, tsmall g w n (Cap ++ R) γ -> tsat g w Cap γ Gs -> tsmall g w n R (tenv g w Cap γ Gs).
Proof.
  intros hn. induction hn as [|d Cap bd hn IH]; intros γ Gs sm st; [exact sm|].
  cbn in sm, st |- *. rw bd in sm. rw bd in st. rw bd. cbn in sm, st |- *.
  destruct st as [s1 s2]. destruct sm as [_ sm2]. exact (IH _ _ (sm2 _ s1) s2).
Qed.

Lemma tsat_app_none g w (Cap R : context) : Forall (fun d => d.(decl_body) = None) Cap ->
  forall γ Gs bs, #|Gs| = #|Cap| -> tsat g w Cap γ Gs -> tsat g w R (tenv g w Cap γ Gs) bs ->
  tsat g w (Cap ++ R) γ (Gs ++ bs).
Proof.
  intros hn. induction hn as [|d Cap bd hn IH]; intros γ Gs bs hl st sr.
  - destruct Gs; [exact sr|discriminate].
  - destruct Gs as [|a Gs]; [discriminate|]. cbn in hl, st, sr |- *. rw bd in st. rw bd in sr. rw bd. cbn in st, sr |- *.
    destruct st as [s1 s2]. split; [exact s1|]. exact (IH _ _ _ (eq_add_S _ _ hl) s2 sr).
Qed.

Section Fields.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars))
 (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs)
 (gs : genv) (us : Instance.t) (ks : kername).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.

Lemma tau_rec_field_g q Et j it t : (forall i, Et (q + i) ≡ penv g wt mt Bs i) ->
  classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q t = ik_rec j it ->
  interp g wt Et t ≡ iblock_original g kt j ut v Bs (map (interp g wt Et) it).
Proof.
  intros hEt cl. destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [et _]. rw et.
  exact (iblock_rec_interp Σ g modeled kt mt selt sht φ ut instt v Et Bs q j it Bs_length hEt).
Qed.

Lemma tau_rec_preimage_g j Is a' : selt j = true -> a' ∈ tau_img g kt mt selt caps ut v Bs j Is ->
  exS ZFSet (fun a => a ∈ iblock_original g kt j ut v Bs Is ∧ tau_rel g kt mt selt caps ut v Bs (j, (Is, (a, a')))).
Proof.
  intros sj ha'.
  destruct (fstS (tau_img_spec Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0
                    Bs Is j a' Bs_length sj) ha') as [a [_ r]].
  exists a. split; [|exact r].
  pose proof (lp := tau_domain g kt mt selt caps ut v Bs _ r). cbn in lp.
  exact (sndS (iblock_fixed_point Σ g modeled kt mt selt sht declared_t φ ut instt v valid Bs Is j a Bs_length Bs_fit sj) lp).
Qed.

Lemma tau_tsmall_g n : forall Ts Tt ixs ixt q Es Et,
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  (forall i, Et (q + i) ≡ penv g wt mt Bs i) ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt ixs ixt Es Et ->
  tsmall g wt n Tt Et -> tsmall gs ws n Ts Es.
Proof.
  intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et ns nt hEt corr sm; cbn in corr;
    try (destruct corr; fail).
  - constructor.
  - inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
    destruct corr as [fc rest']. cbn in sm |- *. rw be in sm. rw bd. cbn in sm |- *. destruct sm as [s1 s2].
    destruct fc as [fc _]. unfold sfield_sem in fc.
    destruct (classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q e.(decl_type))
      as [j it|? ? ? ? ? ?|] eqn:cl; [|destruct fc|].
    + pose proof (eo := tau_rec_field_g q Et j it _ hEt cl).
      destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [_ sj].
      split.
      * refine (transpS (fun X => X ∈ 𝕍 n) (sym fc) _).
        exact (tau_img_small_at Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0
                 n Bs _ j Bs_length sj Bs_fit (transpS (fun X => X ∈ 𝕍 n) eo s1)).
      * intros a' ha'.
        destruct (tau_rec_preimage_g j _ a' sj (transpS (fun X => a' ∈ X) fc ha')) as [a [ha r]].
        refine (IH Tt ixs ixt (S q) _ _ ns' nt' _ (rest' a a' _) (s2 a (transpS (fun X => a ∈ X) (sym eo) ha))).
        -- intros i. exact (hEt i).
        -- unfold sfield_link. rw cl. constructor.
    + split; [exact (transpS (fun X => X ∈ 𝕍 n) (sym fc) s1)|].
      intros a' ha'. pose proof (ha := transpS (fun X => a' ∈ X) fc ha').
      refine (IH Tt ixs ixt (S q) _ _ ns' nt' _ (rest' a' a' _) (s2 a' ha)).
      * intros i. exact (hEt i).
      * unfold sfield_link. rw cl. split; [reflexivity|exact ha].
Qed.

Lemma tau_tsat_bwd_g : forall Ts Tt ixs ixt q Es Et bs,
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  (forall i, Et (q + i) ≡ penv g wt mt Bs i) ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt ixs ixt Es Et ->
  tsat gs ws Ts Es bs ->
  exS (list ZFSet) (fun values => tsat g wt Tt Et values ∧
    map (interp gs ws (tenv gs ws Ts Es bs)) ixs ≡ map (interp g wt (tenv g wt Tt Et values)) ixt).
Proof.
  intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et bs ns nt hEt corr sat; cbn in corr;
    try (destruct corr; fail).
  - exists []. split; [constructor|exact corr].
  - inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
    destruct corr as [fc rest']. cbn in sat. rw bd in sat. cbn in sat. destruct sat as [s1 s2].
    assert (ex : exS ZFSet (fun a => a ∈ interp g wt Et e.(decl_type) ∧ sfield_link g kt mt selt v ut q Et e.(decl_type) a (hd ∅ bs))).
    { destruct fc as [fc _]. unfold sfield_sem in fc. unfold sfield_link.
      destruct (classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q e.(decl_type))
        as [j it|? ? ? ? ? ?|] eqn:cl; [|destruct fc|].
      - pose proof (eo := tau_rec_field_g q Et j it _ hEt cl).
        destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [_ sj].
        destruct (tau_rec_preimage_g j _ _ sj (transpS (fun X => hd ∅ bs ∈ X) fc s1)) as [a [ha r]].
        exists a. split; [exact (transpS (fun X => a ∈ X) (sym eo) ha)|constructor].
      - pose proof (ha := transpS (fun X => hd ∅ bs ∈ X) fc s1).
        exists (hd ∅ bs). split; [exact ha|split; [reflexivity|exact ha]]. }
    destruct ex as [a [ha lk]].
    destruct (IH Tt ixs ixt (S q) _ _ (tl bs) ns' nt' (fun i => hEt i) (rest' a (hd ∅ bs) lk) s2) as [values [st hi]].
    exists (a :: values). cbn. rw bd be. cbn. split; [split; [exact ha|exact st]|exact hi].
Qed.

(** Past the capture telescope. *)
Context (ncap : nat) (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap)
 (Cap_length : #|Cap| = ncap) (Gs : list ZFSet) (Gs_length : #|Gs| = ncap)
 (Gs_sat : tsat g wt Cap (penv g wt mt Bs) Gs).
Let Et0 := penv g wt mt Bs.

Lemma cap_shift i : tenv g wt Cap Et0 Gs (ncap + i) ≡ Et0 i.
Proof.
  have e := tenv_shift g wt Cap Et0 Gs i. rw Cap_length in e. exact e.
Qed.

Lemma tau_tsmall_np n Ts R ixs ixt Es :
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) R ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks ncap Ts R ixs ixt Es (tenv g wt Cap Et0 Gs) ->
  tsmall g wt n (Cap ++ R) Et0 -> tsmall gs ws n Ts Es.
Proof.
  intros ns nr corr sm.
  exact (tau_tsmall_g n Ts R ixs ixt ncap Es _ ns nr cap_shift corr (tsmall_app_none g wt n Cap R Cap_none Et0 Gs sm Gs_sat)).
Qed.

Lemma tau_tsat_bwd_np Ts R ixs ixt Es bs :
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) R ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks ncap Ts R ixs ixt Es (tenv g wt Cap Et0 Gs) ->
  tsat gs ws Ts Es bs ->
  exS (list ZFSet) (fun values => tsat g wt (Cap ++ R) Et0 (Gs ++ values) ∧
    map (interp gs ws (tenv gs ws Ts Es bs)) ixs ≡ map (interp g wt (tenv g wt R (tenv g wt Cap Et0 Gs) values)) ixt).
Proof.
  intros ns nr corr st.
  destruct (tau_tsat_bwd_g Ts R ixs ixt ncap Es _ bs ns nr cap_shift corr st) as [values [sv hi]].
  exists values. split; [|exact hi].
  exact (tsat_app_none g wt Cap R Cap_none Et0 Gs values ltac:(lia) Gs_sat sv).
Qed.
End Fields.

End TauSmallNp.

(* ======== part: former ModelNestedTauNiNp.v ======== *)
Set Default Goal Selector "1".
(** * Run 135 (A4): the constructor-level facts of the np source block read through τ

    In the context of [ModelNestedTauSubNp] (the [SemNilNp] context with the
    backward transfers), at parameters [As] of the target and moved
    parameters [Gs] fitting the source:
    - [np_corr_at]: the field correspondence of constructor [k];
    - [tau_small_np_ctor]: smallness of a source constructor telescope from
      smallness of the target one (the [ni_small] core);
    - [tau_ctor_bwd_np]: a source constructor telescope instance gives a
      target one with values [Gs ++ rv] whose indices are [Gs] followed by
      the source indices (the [ni_cidx] core).
    No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSmallNp.
Set Default Goal Selector "!".

Module TauNiNp.

Section NiNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (gs : genv) (md md' : mutual_inductive_body) (us : Instance.t) (ncap : nat) (gsrc : context)
 (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
 (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
 (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc))
 (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
 (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
 (i : nat) (b bt : one_inductive_body)
 (hbt : nth_error mt.(ind_bodies) i = Some bt) (si : selt i = true) (ci : caps i = ncap)
 (hsort : Sort.is_propositional b.(ind_sort) = false)
 (sshape : forall k c, nth_error b.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (ks : kername).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall Bs k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap (penv g wt mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (fit_tr : forall As0, #|As0| = mt.(ind_npars) -> tsat gs ws (ptel md') junk As0 -> pars_fit g mt wt As0)
 (gs_tr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs -> tsat g wt Cap (penv g wt mt As0) Gs)
 (corr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap -> pars_fit g mt wt As0 ->
    tsat g wt Cap (penv g wt mt As0) Gs ->
    sctors_corr_np g kt mt selt v ut caps As0 gs md us ncap As0 Gs ks Cap b.(ind_ctors) bt.(ind_ctors)).

Context (fit_bwd : forall As0, #|As0| = mt.(ind_npars) -> pars_fit g mt wt As0 -> tsat gs ws (ptel md') junk As0)
 (gs_bwd : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat g wt Cap (penv g wt mt As0) Gs -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs)
 (bt_le : forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|)
 (bt_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|).

Section At.
Context (As Gs : list ZFSet) (hl : #|As| = mt.(ind_npars)) (hG : #|Gs| = ncap)
 (fit : tsat gs ws (ptel md') junk As) (gsat : tsat gs ws (List.rev gsrc) (penv gs ws md' As) Gs).

Lemma np_corr_at k c t : nth_error b.(ind_ctors) k = Some c -> nth_error bt.(ind_ctors) k = Some t ->
  sfields_corr g kt mt selt v ut caps As gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) (penv gs ws md (As ++ Gs)) (tenv g wt Cap (penv g wt mt As) Gs).
Proof.
  intros fk tk.
  have h := sctors_corr_np_left g kt mt selt v ut caps As gs md us ncap As Gs ks Cap _ _ k c
    (corr As Gs hl hG (fit_tr As hl fit) (gs_tr As Gs hl hG gsat)) fk.
  rw tk in h. exact h.
Qed.

Lemma tau_small_np_ctor n k c t : nth_error b.(ind_ctors) k = Some c -> nth_error bt.(ind_ctors) k = Some t ->
  tsmall g wt n (ctel t) (penv g wt mt As) -> tsmall gs ws n (ctel c) (penv gs ws md (As ++ Gs)).
Proof.
  intros fk tk sm.
  have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k t tk si.
  unfold ctel in sm |- *. rw (ctel_split ncap bt Cap cap_shape k t tk) in nt sm.
  destruct (Forall_app _ _ _ nt) as [_ nr].
  exact (tau_tsmall_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi As hl
           (fit_tr As hl fit) gs us ks ncap Cap Cap_none Cap_length Gs (gs_tr As Gs hl hG gsat) n _ _ _ _ _
           (proj1 (sshape k c fk)) nr (np_corr_at k c t fk tk) sm).
Qed.

Lemma tau_ctor_bwd_np k c t bs : nth_error b.(ind_ctors) k = Some c -> nth_error bt.(ind_ctors) k = Some t ->
  tsat gs ws (ctel c) (penv gs ws md (As ++ Gs)) bs ->
  exS (list ZFSet) (fun rv => tsat g wt (ctel t) (penv g wt mt As) (Gs ++ rv) ∧
    cindices g wt mt t As (Gs ++ rv) ≡ Gs ++ cindices gs ws md c (As ++ Gs) bs).
Proof.
  intros fk tk st.
  have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k t tk si.
  rw (ctel_split ncap bt Cap cap_shape k t tk) in nt.
  destruct (Forall_app _ _ _ nt) as [_ nr].
  destruct (tau_tsat_bwd_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi As hl
           (fit_tr As hl fit) gs us ks ncap Cap Cap_none Cap_length Gs hG (gs_tr As Gs hl hG gsat) _ _ _ _ _ bs
           (proj1 (sshape k c fk)) nr (np_corr_at k c t fk tk) st) as [rv [sv hi]].
  exists rv. split.
  - unfold ctel. rw (ctel_split ncap bt Cap cap_shape k t tk). exact sv.
  - exact (trans (cindices_split g mt v ut As ncap bt Cap Cap_none Cap_length cap_shape (capix_val As) k t Gs rv tk hG)
                 (fequal (fun l => Gs ++ l) (sym hi))).
Qed.
End At.
End NiNp.

End TauNiNp.

(* ======== part: former ModelNestedTauRecNp.v ======== *)
Set Default Goal Selector "1".
(** * Run 135 (A4): the induction principle of the np source block read through τ

    The [ni_rec] core of the non-uniform source block.  The τ relation of a
    selected target block [mt] whose bodies (below [#|md.(ind_bodies)|])
    carry the capture telescope [Cap]: every τ point of a source body at
    target parameters [As] satisfies the predicate [P] of a [rec_step] of
    the source block, at the source parameters [As ++ Gs] and indices read
    from the point (the moved parameters [Gs] are the first [ncap] target
    indices).
    - [tau_rec_ih_gen_g]: [tau_rec_ih_gen] of [ModelNestedTauNewIndG] in the
      generic context (any selection, instance, source genv);
    - [ptel_np_join]: the source parameters [As ++ Gs] fit;
    - [tau_rec_np]: the [ni_rec] core.
    No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSubNp.
Set Default Goal Selector "!".

Module TauRecNp.

Section IhGen.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (gs : genv) (us : Instance.t) (ks : kername)
 (nb : nat).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.

Lemma tau_rec_ih_gen_g (P : nat -> list ZFSet -> ZFSet -> SProp) (R : nested_pred tau_point) :
  (forall j Is a a', R (j, (Is, (a, a'))) ->
     if j <? nb then P j (Bs ++ Is) a' else TrueS) ->
  forall Ts Tt ixs ixt q Es Et values values',
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt ixs ixt Es Et ->
  tau_fields g kt mt selt ut v R q Et Tt values values' ->
  forall p dd Δd ind' u' args' s', nth_error (List.rev Ts) p = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ks -> ind'.(inductive_ind) < nb ->
  #|Δd| ≡ 0 ∧
  P ind'.(inductive_ind)
    (map (interp gs ws (fun i => tenv gs ws Ts Es values' (S p + i))) args')
    (tenv gs ws Ts Es values' p).
Proof.
  intros hR Ts. induction Ts as [|d Ts IH];
    intros [|e Tt] ixs ixt q Es Et values values' ns nt corr flds p dd Δd ind' u' args' s' hp hdec hm hlt;
    cbn in corr; try (destruct corr; fail).
  - destruct p; discriminate hp.
  - revert hm. inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst. intros hm.
    destruct values as [|a values]; [destruct flds|]. destruct values' as [|a' values']; [destruct flds|].
    cbn in flds. destruct flds as [fa ftl]. destruct corr as [[fs fr] rest'].
    cbn [tenv]. rw bd. cbn [hd tl].
    cbn in hp.
    destruct (Nat.ltb_spec p #|Ts|) as [hlt'|hge].
    + rw nth_error_app1 in hp; [by rw List.length_rev|].
      assert (lk : sfield_link g kt mt selt v ut q Et e.(decl_type) a a').
      { unfold sfield_link. unfold tau_field in fa. revert fa.
        destruct (classify_ifield _ _ _ _ _ _); intros fa; [constructor|constructor|].
        destruct fa as [f1 f2]. split; [exact f2|exact f1]. }
      exact (IH Tt ixs ixt (S q) _ _ values values' ns' nt' (rest' a a' lk) ftl p dd Δd ind' u' args' s' hp hdec hm hlt).
    + rw nth_error_app2 in hp; [by rw List.length_rev|]. rw List.length_rev in hp.
      have ep : p = #|Ts|.
      { destruct (p - #|Ts|) as [|[|n]] eqn:ee; [lia|discriminate hp|discriminate hp]. }
      subst p. rw Nat.sub_diag in hp. cbn in hp. injection hp as e0. subst dd.
      pose proof (h := fr Δd ind' u' args' s' hdec hm). unfold tau_field in fa.
      revert h fa.
      destruct (classify_ifield _ _ _ _ _ _) as [j it|? ? ? ? ? ?|]; intros h fa; [|destruct h|destruct h].
      destruct h as [h0 [hj ha]].
      split; [exact h0|].
      pose proof (hq := hR _ _ _ _ fa).
      pose proof (hq' := transpS (fun j' => if j' <? nb
        then P j' (Bs ++ map (interp g wt Et) it) a' else TrueS) (sym hj) hq).
      cbn beta in hq'. rw (proj2 (Nat.ltb_lt _ _) hlt) in hq'.
      have e1 := tenv_shift gs ws Ts (scons a' Es) values' 0.
      rw Nat.add_0_r in e1. cbn in e1.
      assert (e2 : forall i, tenv gs ws Ts (scons a' Es) values' (S #|Ts| + i) ≡ Es i).
      { intros i. cbn [Nat.add]. rw -Nat.add_succ_r.
        exact (tenv_shift gs ws Ts (scons a' Es) values' (S i)). }
      assert (ea : map (interp gs ws (fun i => tenv gs ws Ts (scons a' Es) values' (S #|Ts| + i))) args'
         ≡ Bs ++ map (interp g wt Et) it).
      { refine (trans _ ha). apply ST.map_eqS. intros t _. exact (interp_ext _ _ _ _ _ e2). }
      exact (transpS (fun l => P _ l _) (sym ea) (transpS (fun z => P _ _ z) (sym e1) hq')).
Qed.
End IhGen.

Lemma ptel_np_join gs ws (md md' : mutual_inductive_body) (gsrc : context) ncap
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (hnp : md.(ind_npars) = #|md'.(ind_params)| + ncap) (As0 Gs : list ZFSet) :
  #|As0| = #|md'.(ind_params)| -> #|Gs| = ncap ->
  tsat gs ws (ptel md') junk As0 -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs ->
  tsat gs ws (ptel md) junk (As0 ++ Gs).
Proof.
  intros hA hG h1 h2.
  destruct (pars_fit_np_join gs ws md md' gsrc ncap hparams hpn hnp As0 Gs [] hA hG h1 h2) as [_ h].
  rw List.app_nil_r in h. rw firstn_all2 in h; [rw length_app; lia|]. exact h.
Qed.

Section RecNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (gs : genv) (md md' : mutual_inductive_body) (us : Instance.t) (ncap : nat) (gsrc : context)
 (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
 (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
 (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
 (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
 (ks : kername) (btof : nat -> one_inductive_body)
 (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
 (si : forall j, j < #|md.(ind_bodies)| -> selt j = true)
 (ci : forall j, j < #|md.(ind_bodies)| -> caps j = ncap)
 (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
 (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (hrec_lt : forall j bj k c q dd Δd ind' u' args' s', nth_error md.(ind_bodies) j = Some bj ->
    nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
    PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ks -> ind'.(inductive_ind) < #|md.(ind_bodies)|).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall j bj, nth_error md.(ind_bodies) j = Some bj -> forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t ->
    forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap (penv g wt mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (corr : forall j bj, nth_error md.(ind_bodies) j = Some bj -> forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    pars_fit g mt wt As0 -> tsat g wt Cap (penv g wt mt As0) Gs ->
    sctors_corr_np g kt mt selt v ut caps As0 gs md us ncap As0 Gs ks Cap bj.(ind_ctors) (btof j).(ind_ctors))
 (fit_bwd : forall As0, #|As0| = mt.(ind_npars) -> pars_fit g mt wt As0 -> tsat gs ws (ptel md') junk As0)
 (gs_bwd : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat g wt Cap (penv g wt mt As0) Gs -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs).

Theorem tau_rec_np (P : nat -> list ZFSet -> ZFSet -> SProp) : rec_step gs ks md us v P ->
  forall As, #|As| = mt.(ind_npars) -> pars_fit g mt wt As ->
  forall p, tau_rel g kt mt selt caps ut v As p ->
  if p.1 <? #|md.(ind_bodies)| then P p.1 (As ++ p.2.1) p.2.2.2 else TrueS.
Proof.
  intros hstep As hl hf.
  set (Q := fun p : tau_point =>
    if p.1 <? #|md.(ind_bodies)| then P p.1 (As ++ p.2.1) p.2.2.2 else TrueS).
  assert (hQ : nested_le (nested_lfp (tau_operator g kt mt selt caps ut v As)) Q); [|exact hQ].
  apply (nested_lfp_ind _ (tau_operator_mono g kt mt selt caps ut v As) Q).
  intros [i [Is [y y']]] step. unfold Q. cbn [fst snd].
  destruct (Nat.ltb_spec i #|md.(ind_bodies)|) as [hi|hi]; [|constructor].
  destruct (nth_error md.(ind_bodies) i) as [bi|] eqn:hbi; [|apply nth_error_None in hbi; lia].
  unfold tau_operator in step; cbn in step. rw (si i hi) (hbt i bi hbi) in step.
  destruct step as [k step]. destruct (nth_error (btof i).(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
  destruct step as [values [values' [fields [hi' [cx cy]]]]].
  have nt := proj2 (ibs_bodies _ _ sht i _ (hbt i bi hbi)) k ct tk (si i hi).
  rw (ctel_split ncap (btof i) Cap (cap_shape i bi hbi) k ct tk) in nt fields.
  destruct (Forall_app _ _ _ nt) as [_ ntr].
  destruct (tau_fields_split g kt mt selt ut v _ Cap Cap_none _ 0 _ values values' fields) as [f1 f2].
  rw Cap_length in f1 f2.
  destruct (tau_fields_fixed_inv g kt mt selt ut v _ Cap Cap_none 0 _ _ _ Cap_fixed f1) as [[hlv _] hsat].
  rw Cap_length in hlv. have hG := eqS_nat _ _ hlv.
  set (Gs := firstn ncap values) in *.
  have c' := sctors_corr_np_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k ct (corr i bi hbi As Gs hl hG hf hsat) tk.
  revert c'. destruct (nth_error bi.(ind_ctors) k) as [c|] eqn:fk; intro c'; [|destruct c'].
  destruct (sshape i bi k c hbi fk) as [ns ass].
  rw Nat.add_0_r in f2.
  pose proof (f2r := tau_fields_mono g kt mt selt ut v _ (tau_rel g kt mt selt caps ut v As) (fun p h => fstS h) _ _ _ _ _ f2).
  destruct (sfields_fwd Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi As hl hf
              gs us ks _ _ _ _ ncap _ _ (skipn ncap values) (skipn ncap values') ns ntr c' f2r) as [[len sat] hix].
  have hi2 := cindices_split g mt v ut As ncap (btof i) Cap Cap_none Cap_length (cap_shape i bi hbi) (capix_val i bi hbi As)
    k ct Gs (skipn ncap values) tk hG.
  rw -{1}(firstn_skipn ncap values) in hi'. fold Gs in hi'. have hi3 := trans (sym hi2) hi'.
  have pfit := ptel_np_join gs ws md md' gsrc ncap hparams hpn (eq_trans hnp (f_equal (fun n => n + ncap) (eq_sym hnpt)))
    As Gs (eq_trans hl (eq_sym hnpt)) hG (fit_bwd As hl hf) (gs_bwd As Gs hl hG hsat).
  assert (fits : ctor_fits gs ws md bi (As ++ Gs)
    (map (interp g wt (tenv g wt (skipn ncap (List.rev ct.(cstr_args))) (tenv g wt Cap (penv g wt mt As) Gs) (skipn ncap values)))
       (skipn ncap ct.(cstr_indices))) k (skipn ncap values')).
  { unfold ctor_fits. rw fk. split; [|split; [exact sat|exact hix]].
    rw ass. rw List.length_rev in len. exact len. }
  assert (hih : rec_ih gs ks us v ws P c (tenv gs ws (ctel c) (penv gs ws md (As ++ Gs)) (skipn ncap values'))).
  { intros q dd Δd ind' u' args' s' hq hbd hdec hm.
    have hlt := hrec_lt i bi k c q dd Δd ind' u' args' s' hbi fk hq hdec hm.
    have hq' : nth_error (List.rev (List.rev c.(cstr_args))) q = Some dd by rw rev_involutive.
    destruct (tau_rec_ih_gen_g g kt mt selt v ut caps As gs us ks #|md.(ind_bodies)| P _ (fun _ _ _ _ h => sndS h)
                (List.rev c.(cstr_args)) _ _ _ ncap _ _ (skipn ncap values) (skipn ncap values')
                ns ntr c' f2 q dd Δd ind' u' args' s' hq' hdec hm hlt) as [h0 hP].
    destruct Δd as [|x0 Δd'].
    - cbn. intros e0 he hmem. exact hP.
    - assert (ff : FalseS)
        by exact (transpS (fun n => match n with 0 => FalseS | S _ => TrueS end) h0 ttS).
      destruct ff. }
  have hnpl : #|As ++ Gs| = md.(ind_npars) by rw length_app hl hG hnp.
  pose proof (hP := hstep i bi k c (As ++ Gs) _ (skipn ncap values') hbi fk hnpl pfit fits hih).
  unfold ctor_val in hP. rw (hsort i bi hbi) in hP.
  rw (ci i hi) in cy.
  refine (transpS (fun z => P i (As ++ Is) z) (sym cy) _).
  refine (transpS (fun l => P i (As ++ l) _) hi3 _). rw app_assoc. exact hP.
Qed.
End RecNp.

End TauRecNp.

(* ======== part: former ModelNestedTauNiBlockNp.v ======== *)
Set Default Goal Selector "1".
(** * Run 135 (A4): the new-block facts of the np source block

    The [new_ind_model] facts of a non-uniform source block [md] whose model
    is read through the τ relation of its compiled target [mt] (declared at
    [tg]) by [nested_tau_step_at_np]: the moved parameters [gsrc] are the
    first [ncap] fields [Cap] of every target constructor, and its first
    [ncap] indices.  The block-level per-valuation transfer facts
    ([fit_tr], [gs_tr], [corr], [fit_bwd], [gs_bwd], [idx_tr]) are
    hypotheses (they are the A5 discharge, from the np compile); the capture
    facts are hypotheses of the shape [ModelNestedTauCapNpC] proves from
    syntax.
    No axiom, no admitted statement. *)


Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauSource.
Import TauNewInd.
Import TauSourceNp.
Import TauNewIndNp.
Import TauSubNp.
Import TauGenvNp.
Import TauNiNp.
Import TauRecNp.
Set Default Goal Selector "!".

Module TauNiBlockNp.

Section NiBlockNp.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md md' mt : mutual_inductive_body) (g0 gt : genv)
  (caps : nat -> nat) (ncap : nat) (gsrc : context) (btof : nat -> one_inductive_body).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let wv v := subst_instance_valuation [] v.
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT) (declared_t : declared_minductive Σt tg mt)
  (nopi : tau_nopib tg mt xpredT = true)
  (mono : md.(ind_universes) = Monomorphic_ctx) (mt_mono : mt.(ind_universes) = Monomorphic_ctx)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (hnov : md.(ind_variance) = None) (udecl : on_udecl univs md.(ind_universes))
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
  (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
  (hmtp : context_assumptions mt.(ind_params) = mt.(ind_npars))
  (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
  (ci : forall j, j < #|md.(ind_bodies)| -> caps j = ncap)
  (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (bt_sort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_sort) = bj.(ind_sort))
  (bt_inf : forall j bj, nth_error md.(ind_bodies) j = Some bj -> ind_informative (btof j))
  (bt_ctors : forall j bj, nth_error md.(ind_bodies) j = Some bj -> #|(btof j).(ind_ctors)| = #|bj.(ind_ctors)|)
  (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
  (hpa : forallb is_assumption (ptel md))
  (clo : mvp_closedb (declared_name Σc) md)
  (hrecarg : forall j bj k c q dd Δd ind' u' args' s', nth_error md.(ind_bodies) j = Some bj ->
    nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
    PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn -> u' = abstract_ind_instance md)
  (hrec_lt : forall j bj k c q dd Δd ind' u' args' s', nth_error md.(ind_bodies) j = Some bj ->
    nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
    PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn -> ind'.(inductive_ind) < #|md.(ind_bodies)|)
  (hrel : forall j bj, nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_relevance) = bj.(ind_relevance)).
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
  (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
  (cap_shape : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
  (bt_le : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|)
  (bt_shape : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|)
  (capix_val : forall v j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp gt (wv v) (tenv gt (wv v) (skipn ncap (List.rev t.(cstr_args))) (tenv gt (wv v) Cap (penv gt (wv v) mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv).
Context
  (fit_tr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0, #|As0| = mt.(ind_npars) -> tsat gn (wv v) (ptel md') junk As0 -> pars_fit gt mt (wv v) As0)
  (gs_tr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gn (wv v) (List.rev gsrc) (penv gn (wv v) md' As0) Gs -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs)
  (corr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    pars_fit gt mt (wv v) As0 -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs ->
    sctors_corr_np gt tg mt xpredT v [] caps As0 gn md [] ncap As0 Gs kn Cap bj.(ind_ctors) (btof j).(ind_ctors))
  (fit_bwd : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0, #|As0| = mt.(ind_npars) -> pars_fit gt mt (wv v) As0 -> tsat gn (wv v) (ptel md') junk As0)
  (gs_bwd : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs -> tsat gn (wv v) (List.rev gsrc) (penv gn (wv v) md' As0) Gs).

Context
  (idx_tr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall As0 Gs Is, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    pars_fit gt mt (wv v) As0 -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs ->
    tsat gt (wv v) (List.rev (btof j).(ind_indices)) (penv gt (wv v) mt As0) (Gs ++ Is) ->
    tsat gn (wv v) (List.rev bj.(ind_indices)) (penv gn (wv v) md (As0 ++ Gs)) Is).

Lemma np_tinst φ : consistent_instance_ext (Σt, φ) mt.(ind_universes) [].
Proof. rw mt_mono. reflexivity. Qed.

Lemma np_nil_instance φ u : consistent_instance_ext (Σc, φ) md.(ind_universes) u -> u = [].
Proof. rw mono. cbn. destruct u; [reflexivity|discriminate]. Qed.

Lemma np_hv φ v : satisfies v (global_ext_constraints (Σc, φ)) -> satisfies v (global_ext_constraints (Σt, φ)).
Proof. intros h; exact h. Qed.

Lemma np_gn_ok : genv_ok gn.
Proof. exact (np_step_ok g0 gt kn tg mt md caps hg0 hgt nopi). Qed.

Lemma np_decl_target j bj : nth_error md.(ind_bodies) j = Some bj -> declared_inductive Σt (mkInd tg j) mt (btof j).
Proof. intros hb. split; [exact declared_t|exact (hbt j bj hb)]. Qed.

Lemma np_ind_kn j u v a : j < #|md.(ind_bodies)| ->
  gn.(g_ind) (mkInd kn j) u v a = tau_img gt tg mt xpredT caps u v (firstn mt.(ind_npars) a) j (skipn mt.(ind_npars) a).
Proof. intros hj. exact (np_step_ind_kn g0 gt kn tg mt md caps j u v a hj). Qed.

Lemma np_img_inv j bj u v As Is x : nth_error md.(ind_bodies) j = Some bj ->
  x ∈ tau_img gt tg mt xpredT caps u v As j Is ->
  ∃ x' ∈ gt.(g_ind) (mkInd tg j) u v (As ++ Is), tau_rel gt tg mt xpredT caps u v As (j, (Is, (x', x))).
Proof.
  intros hb. unfold tau_img. rw (hbt j bj hb). intros hx.
  apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma np_ni_ind : forall φ ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_informative idecl ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  pars_fit gn mdecl (subst_instance_valuation u v) args ->
  Box (gn.(g_ind) ind u v args ≡ ind_sem gn mdecl idecl u v args).
Proof.
  intros φ [m i] mdecl idecl u v args hd hm _ hcu hv hf.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  have hu := np_nil_instance φ u hcu. subst u.
  rw (np_ind_kn i _ _ _ (nth_error_Some_length hb)).
  constructor.
  exact (tau_sem_nil_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t φ v (np_hv φ v hv) [] (np_tinst φ) caps nopi
    gn md md' [] ncap gsrc hparams hpn hnpt hgl hnp i b (btof i) (hbt i b hb) eq_refl (ci i (nth_error_Some_length hb))
    (hsort i b hb) (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length Cap_fixed (cap_shape i b hb)
    (capix_val v i b hb) (fit_tr φ v (np_hv φ v hv)) (gs_tr φ v (np_hv φ v hv)) (corr φ v (np_hv φ v hv) i b hb) args hf).
Qed.

Lemma np_ptel_closed_tgt : closedu_ctxb (ptel mt).
Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params mt clt). Qed.

Lemma np_ptel_closed_src : closedu_ctxb (ptel md).
Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params md cls). Qed.

Lemma np_hsub φ v (hv : satisfies v (global_ext_constraints (Σc, φ))) i b args :
  nth_error md.(ind_bodies) i = Some b ->
  forall x0, x0 ∈ gt.(g_ind) (mkInd tg i) [] v (firstn mt.(ind_npars) args ++ skipn mt.(ind_npars) args) ->
      pars_fit gt mt (wv v) (firstn mt.(ind_npars) args) ∧ x0 ∈ ind_sem gt mt (btof i) [] v (firstn mt.(ind_npars) args ++ skipn mt.(ind_npars) args).
Proof.
  intros hb x0 hx0. rw firstn_skipn in hx0.
  destruct (rm_sub _ _ modeled φ (mkInd tg i) mt (btof i) [] v args x0 (np_decl_target i b hb)
            (bt_inf i b hb) hv hx0) as [[hf2 [hs2 _]]].
  split; [exact (pars_fit_firstn _ _ _ _ hf2)|]. rw firstn_skipn. exact hs2.
Qed.

Lemma np_ni_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  ind_informative idecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  x ∈ gn.(g_ind) ind u v args ->
  Box (pars_fit gn mdecl (subst_instance_valuation u v) args ∧
       x ∈ ind_sem gn mdecl idecl u v args ∧ projs_ok idecl x).
Proof.
  intros φ [m i] mdecl idecl u v args x hd hm _ hv hx.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (np_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
  assert (goal : pars_fit gn md (subst_instance_valuation u v) args ∧
       x ∈ ind_sem gn md b u v args ∧ projs_ok b x); [|constructor; exact goal].
  destruct (np_img_inv i b _ _ _ _ _ hb hx) as [x' [hx' r]]. rw firstn_skipn in hx'.
  destruct (rm_sub _ _ modeled φ (mkInd tg i) mt (btof i) u v args x' (np_decl_target i b hb)
              (bt_inf i b hb) hv hx') as [h].
  destruct h as [hf _].
  pose proof (hf0 := pars_fit_inst gt mt v u [] args hgt np_ptel_closed_tgt hf).
  pose proof (r0 := tau_rel_agree_c gt hgt tg mt xpredT caps nopi clt u [] v _ _ r).
  pose proof (hf1 := pars_fit_firstn _ _ _ _ hf0).
  have hl := pars_fit_len _ _ _ _ hf0.
  have hl1 : #|firstn mt.(ind_npars) args| = mt.(ind_npars).
  { rw length_firstn Nat.min_l; [exact hl|reflexivity]. }
  pose proof (hi := tau_img_intro Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t
    φ v hv [] (np_tinst φ) caps nopi _ hl1 hf1 i _ x' x eq_refl r0).
  have hsub := np_hsub φ v hv i b args hb.
  have e := tau_sub_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t φ v (np_hv φ v hv) [] (np_tinst φ) caps nopi
    gn md md' [] ncap gsrc hparams hpn hnpt hgl hnp i b (btof i) (hbt i b hb) eq_refl (ci i (nth_error_Some_length hb))
    (hsort i b hb) (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length Cap_fixed (cap_shape i b hb)
    (capix_val v i b hb) (fit_tr φ v (np_hv φ v hv)) (gs_tr φ v (np_hv φ v hv)) (corr φ v (np_hv φ v hv) i b hb)
    (fit_bwd φ v (np_hv φ v hv)) (gs_bwd φ v (np_hv φ v hv)) (bt_le i b hb) (bt_shape i b hb)
    _ _ x hl1 hsub hi.
  rw firstn_skipn in e. destruct e as [ef es].
  split; [exact (pars_fit_inst gn md v [] u args np_gn_ok np_ptel_closed_src ef)|split].
  - have hbc := closedu_mindb_body md i b cls hb.
    exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ args
             (closedu_ind_agree2 gn v [] u md b np_gn_ok (closedu_mindb_params md cls) hbc)) es).
  - apply projs_ok_nil. exact (no_projsb_spec md i b nop hb).
Qed.

Lemma np_ni_noctors : forall ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_ctors) = [] -> x ∈ gn.(g_ind) ind u v args -> Box FalseS.
Proof.
  intros [m i] mdecl idecl u v args x hd hm he hx.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (np_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
  assert (goal : FalseS); [|constructor; exact goal].
  destruct (np_img_inv i b _ _ _ _ _ hb hx) as [x' [hx' r]].
  have hc : (btof i).(ind_ctors) = [].
  { have hl := bt_ctors i b hb. rw he in hl. destruct ((btof i).(ind_ctors)); [reflexivity|discriminate]. }
  destruct (rm_noctors _ _ modeled (mkInd tg i) mt (btof i) u v _ x' (np_decl_target i b hb) hc hx') as [f]. exact f.
Qed.

Lemma np_ni_empty : forall ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ~ ind_informative idecl ->
  pars_fit gn mdecl (subst_instance_valuation u v) args ->
  Box (gn.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros [m i] mdecl idecl u v args hd hm hni _.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  have he := not_informative_ctors _ hni.
  have hs := hsort i b hb.
  have hcb := closedu_mindb_body md i b cls hb.
  rw (closedu_subst_instance_univ u _ (closedu_bodyb_sort b hcb)) (interp_sort_relevant_lvl v _ hs).
  assert (e : gn.(g_ind) (mkInd kn i) u v args ≡ ∅).
  { apply ZFext; [|exact (empty_sub _)]. intros x hx.
    destruct (np_ni_noctors (mkInd kn i) md b u v args x hd eq_refl he hx) as [f]. destruct f. }
  constructor. exact (transpS (fun X => X ∈ 𝕍 (lvl v (ind_sort b))) (sym e) (empty_in_univ _)).
Qed.

Lemma np_ni_ctor : forall ind k mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gn.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
Proof.
  intros [m i] k mdecl idecl u v args hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  rw (np_step_ctor g0 gt kn tg mt md caps i idecl k u v args hb). constructor. reflexivity.
Qed.

Lemma np_ctel_assum j bj c : nth_error md.(ind_bodies) j = Some bj -> In c bj.(ind_ctors) ->
  forallb is_assumption (ctel c).
Proof.
  intros hb hc. destruct (In_nth_error _ _ hc) as [k hk].
  destruct (sshape j bj k c hb hk) as [hf _].
  apply forallb_forall. intros d hd. rw /ctel in hd.
  move: (proj1 (Forall_forall _ _) hf d hd). rw /is_assumption. by move ->.
Qed.

Lemma np_ni_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gn.(g_branch) ind k u v pv cv ≡ branch_sem gn mdecl idecl k u v pv cv).
Proof.
  intros [m i] k mdecl idecl u v pv cv hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  constructor. exact (np_step_branch_sem g0 gt kn tg mt md caps gn i idecl k u v pv cv hb hpa
    (fun c hc => np_ctel_assum i idecl c hb hc)).
Qed.

Lemma np_ni_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat gn v (ctel cdecl) (penv gn v mdecl pv) bs ->
  Box (all_in (fun x => x ≡ ∅) bs).
Proof.
  intros [m i] mdecl idecl s cdecl v pv bs hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  by rw (hsort i idecl hb) in hp.
Qed.

Lemma np_ni_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0.
Proof.
  intros [m i] mdecl idecl s k cdecl hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  by rw (hsort i idecl hb) in hp.
Qed.

Lemma np_ni_irr : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort).
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  intros hr. rw -(bt_sort i idecl hb).
  exact (rm_irr _ _ modeled (mkInd tg i) mt (btof i) (np_decl_target i idecl hb) ltac:(rw (hrel i idecl hb); exact hr)).
Qed.

Lemma np_ni_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat gn v (ctel cdecl) (penv gn v mdecl pv) bs ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
  Box (nth j bs ∅ ≡ ∅).
Proof.
  intros [m i] mdecl idecl cdecl v pv bs hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exfalso. exact (hp (no_projsb_spec md i idecl nop hb)).
Qed.

Lemma np_ptel_split w pv : #|pv| = mt.(ind_npars) + ncap -> tsat gn w (ptel md) junk pv ->
  tsat gn w (ptel md') junk (firstn mt.(ind_npars) pv) ∧
  tsat gn w (List.rev gsrc) (penv gn w md' (firstn mt.(ind_npars) pv)) (skipn mt.(ind_npars) pv).
Proof.
  intros hl hs. rw /ptel hparams List.rev_app_distr in hs.
  set As0 := firstn mt.(ind_npars) pv. set Gs := skipn mt.(ind_npars) pv.
  have hA : #|As0| = mt.(ind_npars) by rw /As0 length_firstn; lia.
  have ea : pv = As0 ++ Gs by rw /As0 /Gs firstn_skipn.
  rw ea in hs. apply tsat_app in hs. destruct hs as [h1 h2].
  have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
  { rw (TauSctorsNp.ca_none _ hpn) List.length_rev hA hnpt. reflexivity. }
  rw hca skipn_app_len in h2.
  have hl' : #|As0| = #|List.rev md'.(ind_params)| by rw List.length_rev hnpt hA.
  rw (tenv_app_extra gn w _ hpn junk As0 Gs hl') in h2.
  split; [exact (tsat_app_extra gn w _ hpn junk As0 Gs hl' h1)|exact h2].
Qed.

Lemma np_ca_params : context_assumptions md.(ind_params) = mt.(ind_npars) + ncap.
Proof.
  rw -context_assumptions_rev (TauCapNpC.ca_assumptions _ hpa) /ptel List.length_rev hparams length_app hgl hnpt. lia.
Qed.

Lemma np_ctel_closed_src j bj k c : nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
  closedu_ctxb (ctel c).
Proof.
  intros hb hk. rw /ctel closedu_ctxb_rev.
  exact (closedu_ctorb_args c (closedu_bodyb_ctor bj k c (closedu_mindb_body md j bj cls hb) hk)).
Qed.

Lemma np_ctel_closed_tgt j bj k t : nth_error md.(ind_bodies) j = Some bj -> nth_error (btof j).(ind_ctors) k = Some t ->
  closedu_ctxb (ctel t).
Proof.
  intros hb hk. rw /ctel closedu_ctxb_rev.
  exact (closedu_ctorb_args t (closedu_bodyb_ctor (btof j) k t (closedu_mindb_body mt j (btof j) clt (hbt j bj hb)) hk)).
Qed.

Lemma np_ni_small : forall ind mdecl idecl k cdecl v pv,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  Box (tsmall gn v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv gn v mdecl pv)).
Proof.
  intros [m i] mdecl idecl k cdecl v pv hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
  intros hk hv hs hl hp. constructor.
  rw np_ca_params in hl.
  have hp' := tsat_vw gn v [] (ptel md) junk junk pv np_gn_ok np_ptel_closed_src (fun _ => eqS_refl _) hp.
  destruct (np_ptel_split (wv v) pv hl hp') as [fit gsat].
  set As := firstn mt.(ind_npars) pv in fit gsat. set Gs := skipn mt.(ind_npars) pv in gsat.
  have hA : #|As| = mt.(ind_npars) by rw /As length_firstn; lia.
  have hG : #|Gs| = ncap by rw /Gs length_skipn; lia.
  have hvt : satisfies v (global_ext_constraints (Σt, md.(ind_universes))) := hv.
  have tfit := fit_tr _ v hvt As hA fit.
  have e := sndS tfit.
  have eAs : firstn mt.(ind_npars) As = As by apply firstn_all2; lia.
  rw eAs in e.
  have hpt := tsat_wv gt v [] _ _ _ As hgt np_ptel_closed_tgt (fun _ => eqS_refl _) e.
  destruct (nth_error (btof i).(ind_ctors) k) as [t|] eqn:tk; cycle 1.
  { apply nth_error_None in tk. rw (bt_ctors i b hb) in tk. apply nth_error_Some_length in hk. lia. }
  have hvm : satisfies v (global_ext_constraints (Σt, mt.(ind_universes))) by rw mt_mono; rw mono in hv; exact hv.
  have hl' : #|As| = context_assumptions mt.(ind_params) by rw hmtp.
  destruct (rm_small _ _ modeled (mkInd tg i) mt (btof i) k t v As (np_decl_target i b hb) tk hvm
     ltac:(rw (bt_sort i b hb); exact hs) hl' hpt) as [h].
  rw (bt_sort i b hb) in h.
  have hw := tsmall_vw gt v [] _ _ _ _ hgt (np_ctel_closed_tgt i b k t hb tk) (penv_vw gt v [] mt As hgt np_ptel_closed_tgt) h.
  have hs' := tau_small_np_ctor Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t _ v hvt [] (np_tinst _) caps nopi
    gn md md' [] ncap gsrc i b (btof i) (hbt i b hb) eq_refl (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length
    (cap_shape i b hb) (fit_tr _ v hvt) (gs_tr _ v hvt) (corr _ v hvt i b hb) As Gs hA hG fit gsat _ k c t hk tk hw.
  have ea : As ++ Gs = pv by rw /As /Gs firstn_skipn.
  rw ea in hs'.
  exact (tsmall_wv gn v [] _ _ _ _ np_gn_ok (np_ctel_closed_src i b k c hb hk)
    (fun j => sym (penv_vw gn v [] md pv np_gn_ok np_ptel_closed_src j)) hs').
Qed.

Lemma np_ni_rec : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
  declared_minductive Σc kn mdecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| -> rec_step gn kn mdecl u v P ->
  forall j a x, x ∈ gn.(g_ind) (mkInd kn j) u v a -> Box (P j a x).
Proof.
  intros φ mdecl u v P hdm hv hu hstep j a x hx.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. rw mono in hu. destruct u; [|discriminate]. clear hu.
  destruct (Nat.ltb_spec j #|md.(ind_bodies)|) as [hj|hj]; cycle 1.
  { move: hx. rw /gn /nested_tau_step_at_np /nested_tau_step_at /= eqb_refl (proj2 (Nat.ltb_ge _ _) hj). intros hx.
    destruct (ZFinempty x hx). }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|apply nth_error_None in hb; lia].
  rw (np_ind_kn j _ _ _ hj) in hx.
  assert (goal : P j a x); [|constructor; exact goal].
  destruct (np_img_inv j b _ _ _ _ _ hb hx) as [x' [hx' r]]. rw firstn_skipn in hx'.
  destruct (rm_sub _ _ modeled φ (mkInd tg j) mt (btof j) [] v a x' (np_decl_target j b hb)
              (bt_inf j b hb) hv hx') as [h].
  destruct h as [hf _].
  pose proof (hf1 := pars_fit_firstn _ _ _ _ hf). have hl := pars_fit_len _ _ _ _ hf.
  have hl1 : #|firstn mt.(ind_npars) a| = mt.(ind_npars).
  { rw length_firstn Nat.min_l; [exact hl|reflexivity]. }
  have hv' := np_hv φ v hv.
  have hq := tau_rec_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t φ v hv' [] (np_tinst φ) caps nopi
    gn md md' [] ncap gsrc hparams hpn hnpt hgl hnp kn btof hbt (fun _ _ => eq_refl) ci hsort sshape hrec_lt
    Cap Cap_none Cap_length Cap_fixed cap_shape (capix_val v) (corr φ v hv') (fit_bwd φ v hv') (gs_bwd φ v hv')
    P hstep _ hl1 hf1 _ r.
  cbn [fst snd] in hq. rw (proj2 (Nat.ltb_lt _ _) hj) firstn_skipn in hq. exact hq.
Qed.

Lemma np_ni_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  tsat gn v (ctel cdecl) (penv gn v mdecl pv) bs ->
  Box (tsat gn v (List.rev idecl.(ind_indices)) (penv gn v mdecl pv) (cindices gn v mdecl cdecl pv bs)).
Proof.
  intros [m i] mdecl idecl k cdecl v pv bs hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
  intros hk hv hl hp hbs. constructor.
  rw np_ca_params in hl.
  have hp' := tsat_vw gn v [] (ptel md) junk junk pv np_gn_ok np_ptel_closed_src (fun _ => eqS_refl _) hp.
  destruct (np_ptel_split (wv v) pv hl hp') as [fit gsat].
  set As := firstn mt.(ind_npars) pv in fit gsat. set Gs := skipn mt.(ind_npars) pv in gsat.
  have hA : #|As| = mt.(ind_npars) by rw /As length_firstn; lia.
  have hG : #|Gs| = ncap by rw /Gs length_skipn; lia.
  have ea : As ++ Gs = pv by rw /As /Gs firstn_skipn.
  have hvt : satisfies v (global_ext_constraints (Σt, md.(ind_universes))) := hv.
  have tfit := fit_tr _ v hvt As hA fit.
  have tgs := gs_tr _ v hvt As Gs hA hG gsat.
  have e := sndS tfit.
  have eAs : firstn mt.(ind_npars) As = As by apply firstn_all2; lia.
  rw eAs in e.
  have hpt := tsat_wv gt v [] _ _ _ As hgt np_ptel_closed_tgt (fun _ => eqS_refl _) e.
  destruct (nth_error (btof i).(ind_ctors) k) as [t|] eqn:tk; cycle 1.
  { apply nth_error_None in tk. rw (bt_ctors i b hb) in tk. apply nth_error_Some_length in hk. lia. }
  have hvm : satisfies v (global_ext_constraints (Σt, mt.(ind_universes))) by rw mt_mono; rw mono in hv; exact hv.
  have hl' : #|As| = context_assumptions mt.(ind_params) by rw hmtp.
  have hbw := tsat_vw gn v [] _ _ _ bs np_gn_ok (np_ctel_closed_src i b k c hb hk)
    (penv_vw gn v [] md pv np_gn_ok np_ptel_closed_src) hbs.
  rw -ea in hbw.
  destruct (tau_ctor_bwd_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t _ v hvt [] (np_tinst _) caps nopi
    gn md md' [] ncap gsrc i b (btof i) (hbt i b hb) eq_refl (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length
    (cap_shape i b hb) (capix_val v i b hb) (fit_tr _ v hvt) (gs_tr _ v hvt) (corr _ v hvt i b hb) As Gs hA hG fit gsat
    k c t bs hk tk hbw) as [rv [htw hci]].
  have htv := tsat_wv gt v [] _ _ _ _ hgt (np_ctel_closed_tgt i b k t hb tk)
                (fun j => sym (penv_vw gt v [] mt As hgt np_ptel_closed_tgt j)) htw.
  destruct (rm_cidx _ _ modeled (mkInd tg i) mt (btof i) k t v As (Gs ++ rv) (np_decl_target i b hb)
              tk hvm hl' hpt htv) as [h].
  have hbct := closedu_mindb_body mt i _ clt (hbt i b hb).
  have hcct := closedu_bodyb_ctor _ k _ hbct tk.
  have hbcs := closedu_mindb_body md i b cls hb.
  have hccs := closedu_bodyb_ctor b k c hbcs hk.
  have hit : closedu_ctxb (List.rev (btof i).(ind_indices)).
  { rw closedu_ctxb_rev. move: hbct => /andP [/andP [_ e'] _]. exact e'. }
  have his : closedu_ctxb (List.rev b.(ind_indices)).
  { rw closedu_ctxb_rev. move: hbcs => /andP [/andP [_ e'] _]. exact e'. }
  have hw := tsat_vw gt v [] _ _ _ _ hgt hit (penv_vw gt v [] mt As hgt np_ptel_closed_tgt) h.
  have hcw := trans (cindices_vw gt v [] mt t As (Gs ++ rv) hgt np_ptel_closed_tgt (np_ctel_closed_tgt i b k t hb tk)
              (proj2 (andb_prop _ _ hcct))) hci.
  have hw' := transpS (fun l => tsat _ _ _ _ l) hcw hw.
  have hs := idx_tr _ v hvt i b hb As Gs _ hA hG tfit tgs hw'.
  rw ea in hs.
  have hs' := tsat_wv gn v [] _ _ _ _ np_gn_ok his (fun j => sym (penv_vw gn v [] md pv np_gn_ok np_ptel_closed_src j)) hs.
  refine (transpS (fun l => tsat _ _ _ _ l) _ hs').
  apply sym. exact (cindices_vw gn v [] md c pv bs np_gn_ok np_ptel_closed_src (np_ctel_closed_src i b k c hb hk)
    (proj2 (andb_prop _ _ hccs))).
Qed.

Lemma np_ni_proj_rec : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_projs) <> [] ->
  ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
    on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
    (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args))).
Proof.
  intros [m i] mdecl idecl hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exfalso. exact (hp (no_projsb_spec md i idecl nop hb)).
Qed.

Lemma np_ni_udecl : forall mdecl, declared_minductive Σc kn mdecl -> on_udecl Σc.(universes) mdecl.(ind_universes).
Proof.
  intros mdecl hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. exact udecl.
Qed.

Lemma np_ni_idxcl : forall ind mdecl idecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  tclosed (declared_name Σc) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exact (mvp_closedb_indices _ md i idecl clo hb).
Qed.

Lemma np_ni_closed : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_closed (declared_name Σc) mdecl idecl.
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exact (mvp_closedb_spec _ md i idecl clo hb).
Qed.

Lemma np_ni_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl.
Proof.
  intros [m i] mdecl idecl k cdecl q dd Δd ind' u' args' s' hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  intros hk hq _ hdec hm'. cbn in hm'.
  exact (hrecarg i idecl k cdecl q dd Δd ind' u' args' s' hb hk hq hdec hm').
Qed.

Lemma np_ni_var : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  mdecl.(ind_variance) = Some vr ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u' ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
  pars_fit gn mdecl (subst_instance_valuation u v) args ->
  pars_fit gn mdecl (subst_instance_valuation u' v) args ->
  Box (gn.(g_ind) ind u v args ≡ gn.(g_ind) ind u' v args).
Proof.
  intros φ ind mdecl idecl vr u u' v args hd hm hvr.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> _]. rw hnov in hvr. discriminate.
Qed.

(** ** The new np block's model and the environment step *)
Definition np_new_ind_model : new_ind_model Σc gn kn :=
  {| ni_ind := np_ni_ind; ni_sub := np_ni_sub; ni_empty := np_ni_empty; ni_noctors := np_ni_noctors;
     ni_ctor := np_ni_ctor; ni_branch := np_ni_branch; ni_closed := np_ni_closed;
     ni_udecl := np_ni_udecl; ni_small := np_ni_small; ni_single_ctors := np_ni_single_ctors;
     ni_single_args := np_ni_single_args; ni_irr := np_ni_irr; ni_proj_rec := np_ni_proj_rec;
     ni_field_prop := np_ni_field_prop; ni_rec := np_ni_rec; ni_recarg := np_ni_recarg;
     ni_idxcl := np_ni_idxcl; ni_cidx := np_ni_cidx; ni_var := np_ni_var |}.

Theorem np_env_model_cons : realized_env_model Σc gn.
Proof.
  exact (env_model_cons_ind univs retro kn md rest g0 gn fkn modeled0 np_gn_ok
    (np_step_agree g0 gt kn tg mt md caps) np_new_ind_model).
Qed.

End NiBlockNp.
End TauNiBlockNp.

(* ======== part: former ModelNestedTauCorrNp.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4/A5 (run 135): the constructor correspondence of
    the np block from the one of [md′] under the uniform step genv

    The section of ModelNestedTauNiBlockNp.v takes [corr], the np
    correspondence [sctors_corr_np] read with the np step genv
    [gn := nested_tau_step_at_np].  The uniform layer
    ([tau_sctors_corr], ModelNestedTauSourceG.v, instantiated at the
    transformed block [md′ = mvp_np_md md]) gives the uniform
    correspondence [sctors_corr] for [md′] read with any genv that has the
    same interpretation of inductives, e.g. the uniform step genv
    [nested_tau_step_at].  The two step genvs differ only on the
    constructors and the branches of [kn], which source field types do not
    mention.

    - [wfmi P t]: [t] mentions constants, constructors, cases and
      projections only at names in [P] (inductive types and variables are
      free);
    - [interp_genv_ind]: two genvs equal on all inductives and agreeing on
      [P] interpret [wfmi P] terms alike;
    - [sfields_corr_genv], [sctors_corr_genv]: the correspondence moves
      between such source genvs;
    - [sctors_corr_np_of_np_md_genv]: the np correspondence at [md] from the
      uniform one at [md′] read with another source genv.

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)

Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauSourceNp.
Import TauSctorsNp.
Set Default Goal Selector "!".

Module TauCorrNp.

Fixpoint wfmi (P : kername -> bool) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort _ => true
  | tProd _ _ _ A B => wfmi P A && wfmi P B
  | tLambda _ _ _ A B t => wfmi P A && wfmi P B && wfmi P t
  | tLetIn _ _ b B t T => wfmi P b && wfmi P B && wfmi P t && wfmi P T
  | tApp _ _ _ A B u w => wfmi P A && wfmi P B && wfmi P u && wfmi P w
  | tConst _ _ => true
  | tInd ind _ args => forallb (wfmi P) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (wfmi P) args
  | tNat ind _ => P ind.(inductive_mind)
  | tStr _ _ e => wfmi P e
  | tCase ci p c brs =>
    P ci.(ci_ind).(inductive_mind) && forallb (wfmi P) p.(pparams) && wfmi P c &&
    forallb (fun br => wfmi P br.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && wfmi P c
  | tFix mfix _ => forallb (fun d => wfmi P d.(dtype) && wfmi P d.(dbody)) mfix
  | tUp _ _ A => wfmi P A
  | tUpA T _ f => wfmi P T && wfmi P f
  | _ => true
  end.

Lemma interp_genv_ind_box g g' v t (P : kername -> bool) :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ->
  genv_agree P g g' ->
  Box (forall γ, wfmi P t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hc hi hg.
  induction t using term_forall_list_ind; constructor; intros γ ht;
    destruct hg as [_ [_ [hk hb]]]; cbn in *;
    rtoProp; try reflexivity; try discriminate.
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
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _)).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h γ ltac:(assumption)).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. exact (h _ ltac:(assumption)).
  - destruct IHt as [IHt]. exact (IHt γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ ltac:(assumption)).
  - apply interp_native_ext. intros k args. apply hk. assumption.
  - (* string literal *) destruct IHt as [IHt]. first [exact (IHt γ) | exact (IHt γ ltac:(assumption)) | exact (IHt γ ht) | (rtoProp; exact (IHt γ ltac:(assumption))) | (cbn in *; rtoProp; exact (IHt γ ltac:(assumption))) | eapply IHt; eassumption].
Qed.

Lemma interp_genv_ind g g' v t γ γ' (P : kername -> bool) :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ->
  genv_agree P g g' -> wfmi P t -> (forall n, γ n ≡ γ' n) -> interp g v γ t ≡ interp g' v γ' t.
Proof.
  intros hc hi hg ht he. destruct (interp_genv_ind_box g g' v t P hc hi hg) as [h].
  refine (trans (h γ ht) _). now apply interp_ext.
Qed.

Lemma wfmi_decompose P t s Δ ind u args s' :
  wfmi P t -> PCUICInductiveRenaming.decompose_prods t s = (Δ, tInd ind u args, s') -> forallb (wfmi P) args.
Proof.
  induction t in s, Δ |- *; intros ht hd; cbn in hd, ht;
    try (inversion hd; subst; exact ht); try (inversion hd; fail).
  all: first
    [ destruct (andb_prop _ _ ht) as [_ hB];
      destruct (PCUICInductiveRenaming.decompose_prods t2 _) as [[Δ' T] s0] eqn:e;
      injection hd as <- -> <-; exact (IHt2 _ _ hB e)
    | exact (IHt _ _ ht hd)
    | destruct (andb_prop _ _ ht) as [_ hf]; exact (IHt2 _ _ hf hd) ].
Qed.

Lemma genv_agree_sym P g g' : genv_agree P g g' -> genv_agree P g' g.
Proof.
  intros [hc [hi [hk hb]]]. split; [|split; [|split]]; intros; apply sym; auto.
Qed.

Section Transfer.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (gs1 gs2 : genv) (us : Instance.t)
  (ks : kername) (P : kername -> bool)
  (hC : forall c u v, gs1.(g_const) c u v ≡ gs2.(g_const) c u v)
  (hI : forall ind u v args, gs1.(g_ind) ind u v args ≡ gs2.(g_ind) ind u v args)
  (hA : genv_agree P gs1 gs2).
Let ws := subst_instance_valuation us v.

Lemma interp_gs12 t γ γ' : wfmi P t -> (forall n, γ n ≡ γ' n) -> interp gs1 ws γ t ≡ interp gs2 ws γ' t.
Proof. intros ht he. exact (interp_genv_ind gs1 gs2 ws t γ γ' P hC hI hA ht he). Qed.

Lemma map_interp_gs12 l γ γ' : forallb (wfmi P) l -> (forall n, γ n ≡ γ' n) ->
  map (interp gs1 ws γ) l ≡ map (interp gs2 ws γ') l.
Proof.
  intros hl he. apply map_eqS. apply forallb_All in hl. eapply All_impl; [exact hl|].
  intros a ha. constructor. exact (interp_gs12 a γ γ' ha he).
Qed.

Lemma sfield_sem_genv q Es1 Es2 Et ts tt : wfmi P ts -> (forall n, Es1 n ≡ Es2 n) ->
  sfield_sem g kt mt selt v ut caps Bs gs1 us q Es1 Et ts tt -> sfield_sem g kt mt selt v ut caps Bs gs2 us q Es2 Et ts tt.
Proof.
  intros ht he. unfold sfield_sem. destruct classify_ifield; intros h; try exact h;
    exact (trans (sym (interp_gs12 ts Es1 Es2 ht he)) h).
Qed.

Lemma sfield_rec_genv q Es1 Es2 Et ts tt : wfmi P ts -> (forall n, Es1 n ≡ Es2 n) ->
  sfield_rec g kt mt selt v ut Bs gs1 us ks q Es1 Et ts tt -> sfield_rec g kt mt selt v ut Bs gs2 us ks q Es2 Et ts tt.
Proof.
  intros ht he h Δ ind' u' args' s' hd hk. have h' := h Δ ind' u' args' s' hd hk.
  have ha := wfmi_decompose P ts Sort.sProp Δ ind' u' args' s' ht hd.
  revert h'. destruct classify_ifield; intros h'; try exact h'.
  destruct h' as [h1 [h2 h3]]. split; [exact h1|split; [exact h2|]].
  exact (trans (sym (map_interp_gs12 args' Es1 Es2 ha he)) h3).
Qed.

Lemma sfields_corr_genv (Ts : context) : forall q Tt ixs ixt Es1 Es2 Et,
  Forall (fun d => wfmi P d.(decl_type)) Ts -> forallb (wfmi P) ixs -> (forall n, Es1 n ≡ Es2 n) ->
  sfields_corr g kt mt selt v ut caps Bs gs1 us ks q Ts Tt ixs ixt Es1 Et ->
  sfields_corr g kt mt selt v ut caps Bs gs2 us ks q Ts Tt ixs ixt Es2 Et.
Proof.
  induction Ts as [|s Ts IH]; intros q [|t Tt] ixs ixt Es1 Es2 Et hT hix he; cbn; intros h; try exact h.
  - exact (trans (sym (map_interp_gs12 ixs Es1 Es2 hix he)) h).
  - have hs := Forall_inv hT. have hT' := Forall_inv_tail hT.
    destruct h as [[hc1 hc2] hr]. split; [split|].
    + exact (sfield_sem_genv q Es1 Es2 Et _ _ hs he hc1).
    + exact (sfield_rec_genv q Es1 Es2 Et _ _ hs he hc2).
    + intros a a' hl. refine (IH (S q) Tt ixs ixt (scons a' Es1) (scons a' Es2) (scons a Et) hT' hix _ (hr a a' hl)).
      apply scons_ext; [reflexivity|exact he].
Qed.

Lemma sctors_corr_genv (md : mutual_inductive_body) (As : list ZFSet) (Cs Ct : list constructor_body) :
  forallb is_assumption (ptel md) ->
  Forall (fun c => Forall (fun d => wfmi P d.(decl_type)) (List.rev c.(cstr_args)) /\ forallb (wfmi P) c.(cstr_indices)) Cs ->
  sctors_corr g kt mt selt v ut caps Bs gs1 md us As ks Cs Ct ->
  sctors_corr g kt mt selt v ut caps Bs gs2 md us As ks Cs Ct.
Proof.
  intros hp. revert Ct. induction Cs as [|c Cs IH]; intros [|t Ct] hCs; cbn; intros h; try exact h.
  destruct (Forall_inv hCs) as [ha hi]. destruct h as [h1 h2]. split; [|exact (IH Ct (Forall_inv_tail hCs) h2)].
  refine (sfields_corr_genv _ 0 _ _ _ _ _ _ ha hi _ h1).
  intros n. exact (tenv_assumptions_env gs1 ws gs2 ws (ptel md) (ptel md) junk junk As hp hp eq_refl (fun _ => ltac:(reflexivity)) n).
Qed.

End Transfer.

Lemma genv_agree_trans P g1 g2 g3 : genv_agree P g1 g2 -> genv_agree P g2 g3 -> genv_agree P g1 g3.
Proof.
  intros [hc [hi [hk hb]]] [hc' [hi' [hk' hb']]].
  split; [|split; [|split]]; intros; eapply trans; [now apply hc|now apply hc'| now apply hi|now apply hi'
    |now apply hk|now apply hk'|now apply hb|now apply hb'].
Qed.

Lemma tau_step_at_agree g gt kn tg mt caps nb :
  genv_agree (fun c => negb (kn == c)) (nested_tau_step_at g gt kn tg mt caps nb) g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [intros; reflexivity|split; [|split]]; cbn.
  - intros ind u v args h. now rw (fr _ h).
  - intros ind k u v args h. now rw (fr _ h).
  - intros ind k u v pv cv h. now rw (fr _ h).
Qed.

(** The uniform step genv and the np step genv interpret the [kn]-constructor-free
    terms alike. *)
Lemma tau_step_np_agree g gt kn tg mt md caps :
  genv_agree (fun c => negb (kn == c)) (nested_tau_step_at g gt kn tg mt caps #|md.(ind_bodies)|)
    (TauGenvNp.nested_tau_step_at_np g gt kn tg mt md caps).
Proof.
  apply (genv_agree_trans _ _ g); [apply tau_step_at_agree|].
  apply genv_agree_sym. exact (TauGenvNp.np_step_agree g gt kn tg mt md caps).
Qed.

(** The np correspondence of a body of [md], read with the np step genv, from the
    uniform correspondence of the body of [md′ = mvp_np_md md], read with the
    uniform step genv. *)
Lemma sctors_corr_np_of_uniform {cf : checker_flags} (g0 gt : genv) (kn tg : kername) (mt : mutual_inductive_body)
  (selt : nat -> bool) (v : valuation) (ut : Instance.t) (caps : nat -> nat) (us : Instance.t)
  (md : mutual_inductive_body) (As0 Gs : list ZFSet) (Cap : context) (i : nat) (b : one_inductive_body)
  (Ct : list constructor_body) :
  mvp_np_okbw md = true ->
  nth_error md.(ind_bodies) i = Some b ->
  #|As0| = #|(mvp_np_md md).(ind_params)| -> #|Gs| = mvp_np_k md ->
  Forall (fun d => d.(decl_body) = None) Cap -> #|Cap| = mvp_np_k md ->
  (forall q d, nth_error Cap q = Some d ->
    classify_ifield tg selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed) ->
  tsat gt (subst_instance_valuation ut v) Cap (penv gt (subst_instance_valuation ut v) mt As0) Gs ->
  Forall (fun t => firstn (mvp_np_k md) (List.rev t.(cstr_args)) = Cap /\ mvp_np_k md <= #|t.(cstr_indices)|) Ct ->
  forallb is_assumption (ptel (mvp_np_md md)) ->
  (forall b', nth_error (mvp_np_md md).(ind_bodies) i = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors)) ->
  (forall b', nth_error (mvp_np_md md).(ind_bodies) i = Some b' ->
     sctors_corr gt tg mt selt v ut caps As0 (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
       (mvp_np_md md) us As0 kn b'.(ind_ctors) Ct) ->
  sctors_corr_np gt tg mt selt v ut caps As0 (TauGenvNp.nested_tau_step_at_np g0 gt kn tg mt md caps) md us
    (mvp_np_k md) As0 Gs kn Cap b.(ind_ctors) Ct.
Proof.
  intros hok hb hA hG cn cl cf' gsat hCt hpa hw0 hu.
  apply (sctors_corr_np_of_np_md gt _ tg mt selt v ut caps As0 us kn md As0 Gs Cap i b Ct hok hb hA hG cn cl cf' gsat hCt).
  intros b' hb'. have hw := hw0 b' hb'. have hc := hu b' hb'.
  refine (sctors_corr_genv gt tg mt selt v ut caps As0 (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
    (TauGenvNp.nested_tau_step_at_np g0 gt kn tg mt md caps) us kn (fun c => negb (kn == c))
    (fun _ _ _ => ltac:(reflexivity)) (fun _ _ _ _ => ltac:(reflexivity)) (tau_step_np_agree g0 gt kn tg mt md caps) (mvp_np_md md) As0 _ _ hpa hw hc).
Qed.

End TauCorrNp.

(* ======== part: former ModelNestedTauParNp.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the parameter transfer hypotheses [fit_tr], [fit_bwd],
    [gs_tr], [gs_bwd] of [ModelNestedTauNiBlockNp] from syntax: the uniform
    parameters [md'] and the moved parameters [gsrc] mention neither the
    source [kn] nor the target [tg]; the captured context [Cap] is [gsrc]
    renamed. *)

Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp.
Set Default Goal Selector "!".

Module TauParNp.

(** The renaming relation of [ModelGenericBlockRealization] (outside of that
    functor, which this chain does not include). *)
Definition np_genv_rename_on (p : inductive -> bool) (f : kername -> kername) (g g' : genv) : SProp :=
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, p ind ->
     g.(g_ind) ind u v args ≡ g'.(g_ind) (nested_map_inductive f ind) u v args) ∧
  (forall ind k u v args, p ind ->
     g.(g_ctor) ind k u v args ≡ g'.(g_ctor) (nested_map_inductive f ind) k u v args) ∧
  (forall ind k u v pv cv, p ind ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) (nested_map_inductive f ind) k u v pv cv).

Lemma np_interp_rename_on_box p f g g' v t : np_genv_rename_on p f g g' ->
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
  - apply interp_native_ext. intros k args. apply hk. assumption.
  - (* string literal *) destruct IHt as [IHt]. first [exact (IHt γ) | exact (IHt γ ltac:(assumption)) | exact (IHt γ ht) | (rtoProp; exact (IHt γ ltac:(assumption))) | (cbn in *; rtoProp; exact (IHt γ ltac:(assumption))) | eapply IHt; eassumption].
Qed.

Lemma np_interp_rename_on p f g g' v γ t : np_genv_rename_on p f g g' -> ind_occ_ok p t ->
  interp g v γ t ≡ interp g' v γ (nested_map_names f t).
Proof. intros hg hno. destruct (np_interp_rename_on_box p f g g' v t hg) as [h]. exact (h γ hno). Qed.

(** Telescopes over an assumption context, read through a type map. *)
Definition np_map_types (F : term -> term) (T : context) : context :=
  map (fun d => vass d.(decl_name) d.(decl_sort) (F d.(decl_type))) T.

Lemma tsat_map_types g1 v1 g2 v2 F T γ γ' bs :
  Forall (fun d => d.(decl_body) = None) T ->
  (forall d, In d T -> forall δ, interp g1 v1 δ d.(decl_type) ≡ interp g2 v2 δ (F d.(decl_type))) ->
  (forall i, γ i ≡ γ' i) ->
  tsat g1 v1 T γ bs -> tsat g2 v2 (np_map_types F T) γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ _ h; exact h|].
  intros hn hF e. inversion hn as [|? ? hd hT]; subst. rw hd.
  intros [h1 h2]. split.
  - exact (transpS (fun X => _ ∈ X) (trans (hF d (or_introl eq_refl) γ) (interp_ext _ _ _ _ _ e)) h1).
  - exact (IH _ _ _ hT (fun d' hd' => hF d' (or_intror hd')) (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

Lemma tsat_map_types_bwd g1 v1 g2 v2 F T γ γ' bs :
  Forall (fun d => d.(decl_body) = None) T ->
  (forall d, In d T -> forall δ, interp g1 v1 δ d.(decl_type) ≡ interp g2 v2 δ (F d.(decl_type))) ->
  (forall i, γ i ≡ γ' i) ->
  tsat g2 v2 (np_map_types F T) γ' bs -> tsat g1 v1 T γ bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ _ h; exact h|].
  intros hn hF e. inversion hn as [|? ? hd hT]; subst. rw hd.
  intros [h1 h2]. split.
  - exact (transpS (fun X => _ ∈ X) (sym (trans (hF d (or_introl eq_refl) γ) (interp_ext _ _ _ _ _ e))) h1).
  - exact (IH _ _ _ hT (fun d' hd' => hF d' (or_intror hd')) (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

(** The captured context of the np compile is the moved parameters renamed. *)
Lemma np_cap_ren kn tgt md gs u o :
  (forall d, In d gs -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tgt d.(decl_type)) ->
  mvp_np_cap kn tgt md gs tgt u o = np_map_types (nested_map_names (mvp_rename kn tgt)) (List.rev gs).
Proof.
  intros h. rw /mvp_np_cap /mvp_lead_fields /np_map_types. apply map_ext_in. intros d hd.
  destruct (h d (proj2 (in_rev _ _) hd)) as [h1 h2].
  rw (mvp_view_of_term_constant _ _ _ (no_ind_occ_mvp_rename_target kn tgt _ h1 h2)). reflexivity.
Qed.

Section ParNp.
Context (kn tg : kername) (md md' mt : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat)
  (gsrc Cap : context) (tgof : genv_target_of tg g0 gt)
  (hptel : mt.(ind_params) = md'.(ind_params))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars))
  (pa' : Forall (fun d => d.(decl_body) = None) md'.(ind_params))
  (pnoc : forall d, In d md'.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (ga : Forall (fun d => d.(decl_body) = None) gsrc)
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hcap : Cap = np_map_types (nested_map_names (mvp_rename kn tg)) (List.rev gsrc)).
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.

Let pk (ind : inductive) : bool := negb (kn == ind.(inductive_mind)) && negb (tg == ind.(inductive_mind)).

Lemma np_map_ind_off ind : pk ind -> nested_map_inductive (mvp_rename kn tg) ind = ind.
Proof.
  rw /pk /nested_map_inductive /mvp_rename. move=> /andP [h _]. destruct ind as [m i]; cbn in *.
  destruct (eqb_spec m kn) as [->|]; [now rw eqb_refl in h|reflexivity].
Qed.

Lemma np_gn_rename : np_genv_rename_on pk (mvp_rename kn tg) gn gt.
Proof.
  destruct (np_step_agree g0 gt kn tg mt md caps) as [_ [ai [ac ab]]].
  destruct tgof as [tc [_ [ti [tk tb]]]].
  split; [|split; [|split]].
  - intros c u v. exact (tc c u v).
  - intros ind u v args hp. rw (np_map_ind_off ind hp).
    pose proof (proj1 (andb_prop _ _ hp)) as h1; pose proof (proj2 (andb_prop _ _ hp)) as h2. exact (trans (ai ind u v args h1) (ti ind u v args h2)).
  - intros ind k u v args hp. rw (np_map_ind_off ind hp).
    pose proof (proj1 (andb_prop _ _ hp)) as h1; pose proof (proj2 (andb_prop _ _ hp)) as h2. exact (trans (ac ind k u v args h1) (tk ind k u v args h2)).
  - intros ind k u v pv cv hp. rw (np_map_ind_off ind hp).
    pose proof (proj1 (andb_prop _ _ hp)) as h1; pose proof (proj2 (andb_prop _ _ hp)) as h2. exact (trans (ab ind k u v pv cv h1) (tb ind k u v pv cv h2)).
Qed.

Lemma np_interp_ren w γ t : no_ind_occ kn t -> no_ind_occ tg t ->
  interp gn w γ t ≡ interp gt w γ (nested_map_names (mvp_rename kn tg) t).
Proof.
  intros h1 h2. apply (np_interp_rename_on pk _ gn gt w γ t np_gn_rename).
  exact (ind_occ_ok_and _ _ t (no_ind_occ_ok kn t h1) (no_ind_occ_ok tg t h2)).
Qed.

Lemma np_tagree_gn_gt w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  (forall d, In d T -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type)) ->
  tagree gn w gt w T.
Proof.
  intros hn hno.
  have hF : forall x, (forall d, In d T -> no_ind_occ x d.(decl_type)) ->
    Forall (fun d => no_ind_occ x d.(decl_type) /\ option_default (no_ind_occ x) d.(decl_body) true) T.
  { intros x h. apply Forall_forall. intros d hd. split; [exact (h d hd)|].
    rw (proj1 (Forall_forall _ _) hn d hd). reflexivity. }
  destruct tgof as [tc ta].
  refine (tagree_trans _ _ _ _ _ _ _
    (tagree_noocc gn g0 w kn _ (fun _ _ _ => eqS_refl _) (np_step_agree g0 gt kn tg mt md caps)
       (hF kn (fun d hd => proj1 (hno d hd))))
    (tagree_noocc g0 gt w tg _ tc ta (hF tg (fun d hd => proj2 (hno d hd))))).
Qed.

Lemma np_ptel_eq : ptel mt = ptel md'.
Proof. rw /ptel hptel. reflexivity. Qed.

Lemma np_ptel_agree w : tagree gn w gt w (ptel md').
Proof.
  apply np_tagree_gn_gt.
  - rw /ptel. apply Forall_rev. exact pa'.
  - intros d hd. exact (pnoc d (proj2 (in_rev _ _) hd)).
Qed.

Lemma np_penv_eq w As0 i : penv gn w md' As0 i ≡ penv gt w mt As0 i.
Proof.
  rw /penv np_ptel_eq. exact (tenv_agree _ _ _ _ _ _ _ _ (np_ptel_agree w) (fun _ => eqS_refl _) i).
Qed.

Lemma np_fit_tr w As0 : #|As0| = mt.(ind_npars) -> tsat gn w (ptel md') junk As0 -> pars_fit gt mt w As0.
Proof.
  intros hl h. rw -(app_nil_r As0). apply pars_fit_intro; [exact hl|].
  rw np_ptel_eq. exact (tsat_agree _ _ _ _ _ _ _ _ (np_ptel_agree w) (fun _ => eqS_refl _) h).
Qed.

Lemma np_fit_bwd w As0 : #|As0| = mt.(ind_npars) -> pars_fit gt mt w As0 -> tsat gn w (ptel md') junk As0.
Proof.
  intros hl [_ h]. rw firstn_all2 in h; [lia|].
  rw np_ptel_eq in h.
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (np_ptel_agree w)) (fun _ => eqS_refl _) h).
Qed.

Lemma np_gs_types w : forall d, In d (List.rev gsrc) -> forall δ,
  interp gn w δ d.(decl_type) ≡ interp gt w δ (nested_map_names (mvp_rename kn tg) d.(decl_type)).
Proof.
  intros d hd δ. destruct (gnoc d (proj2 (in_rev _ _) hd)) as [h1 h2]. exact (np_interp_ren w δ _ h1 h2).
Qed.

Lemma np_gs_tr w As0 Gs : tsat gn w (List.rev gsrc) (penv gn w md' As0) Gs -> tsat gt w Cap (penv gt w mt As0) Gs.
Proof.
  intros h. rw hcap. refine (tsat_map_types _ _ _ _ _ _ _ _ _ _ (np_gs_types w) (np_penv_eq w As0) h).
  apply Forall_rev. exact ga.
Qed.

Lemma np_gs_bwd w As0 Gs : tsat gt w Cap (penv gt w mt As0) Gs -> tsat gn w (List.rev gsrc) (penv gn w md' As0) Gs.
Proof.
  rw hcap. intros h. refine (tsat_map_types_bwd _ _ _ _ _ _ _ _ _ _ (np_gs_types w) (np_penv_eq w As0) h).
  apply Forall_rev. exact ga.
Qed.

End ParNp.
End TauParNp.

(* ======== part: former ModelNestedTauIdxNp.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the index transfer hypothesis [idx_tr] of
    [ModelNestedTauNiBlockNp] from syntax: the target indices are the source
    indices followed by the moved parameters, renamed. *)

Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp. Import TauParNp.
Set Default Goal Selector "!".

Module TauIdxNp.

Lemma np_map_types_none F T : Forall (fun d => d.(decl_body) = None) (np_map_types F T).
Proof. rw /np_map_types. apply Forall_map, Forall_forall. intros; reflexivity. Qed.

Lemma np_map_types_length F T : #|np_map_types F T| = #|T|.
Proof. exact (length_map _ _). Qed.

Lemma np_map_types_rev F T : List.rev (np_map_types F T) = np_map_types F (List.rev T).
Proof. exact (eq_sym (map_rev _ _)). Qed.

Lemma np_map_types_app F T T' : np_map_types F (T ++ T') = np_map_types F T ++ np_map_types F T'.
Proof. exact (map_app _ _ _). Qed.

(** On assumption contexts, environments ignore the types. *)
Lemma tenv_map_types g1 v1 g2 v2 F T γ γ' bs :
  Forall (fun d => d.(decl_body) = None) T -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g1 v1 T γ bs i ≡ tenv g2 v2 (np_map_types F T) γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ e; exact e|].
  intros hn e. inversion hn as [|? ? hd hT]; subst. rw hd.
  exact (IH _ _ _ hT (scons_ext _ _ _ _ (eqS_refl _) e)).
Qed.

(** The indices of an np-compiled original body: the source indices followed
    by the moved parameters, renamed. *)
Lemma np_body_indices {hxf : mvp_hxf} Σ kn target md gs tg u o params j b :
  (nested_declaration_body tg u o params j (mvp_original_body Σ kn target md (mvp_np_body gs b))).(ind_indices) =
  np_map_types (nested_map_names (mvp_rename kn target)) (b.(ind_indices) ++ gs).
Proof.
  cbn [nested_declaration_body ind_indices]. rw /nested_body_indices /nested_binders_context /mvp_original_indices.
  cbn [mvp_original_body nbv_captures nbv_indices mvp_np_body ind_indices app].
  rw map_rev List.rev_involutive map_map /np_map_types. reflexivity.
Qed.

Section IdxNp.
Context (kn tg : kername) (md md' mt : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat)
  (gsrc Cap : context) (tgof : genv_target_of tg g0 gt)
  (hptel : mt.(ind_params) = md'.(ind_params))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars))
  (pa' : Forall (fun d => d.(decl_body) = None) md'.(ind_params))
  (pnoc : forall d, In d md'.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (ga : Forall (fun d => d.(decl_body) = None) gsrc)
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hcap : Cap = np_map_types (nested_map_names (mvp_rename kn tg)) (List.rev gsrc))
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params)).
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let F := nested_map_names (mvp_rename kn tg).

Lemma np_penv_md w As0 Gs : #|As0| = mt.(ind_npars) ->
  forall i, penv gn w md (As0 ++ Gs) i ≡ tenv gt w Cap (penv gt w mt As0) Gs i.
Proof.
  intros hl i. rw /penv /ptel hparams List.rev_app_distr.
  refine (trans (tenv_app _ _ _ _ _ _ i) _).
  have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
  { rw (TauSctorsNp.ca_none _ (Forall_rev pa')) List.length_rev. lia. }
  rw hca skipn_all_app hcap.
  apply tenv_map_types; [exact (Forall_rev ga)|]. intros j.
  refine (trans (tenv_args_app _ _ (List.rev md'.(ind_params)) _ As0 Gs ltac:(lia) j) _).
  exact (np_penv_eq kn tg md md' mt g0 gt caps tgof hptel pa' pnoc w As0 j).
Qed.

Lemma np_idx_tr w (bidx : context) As0 Gs Is :
  Forall (fun d => d.(decl_body) = None) bidx ->
  (forall d, In d bidx -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type)) ->
  #|As0| = mt.(ind_npars) -> #|Gs| = #|gsrc| ->
  tsat gt w (List.rev (np_map_types F (bidx ++ gsrc))) (penv gt w mt As0) (Gs ++ Is) ->
  tsat gn w (List.rev bidx) (penv gn w md (As0 ++ Gs)) Is.
Proof.
  intros bn bno hl hG h.
  rw np_map_types_rev List.rev_app_distr np_map_types_app -hcap in h.
  have hcaC : context_assumptions Cap = #|Gs|.
  { rw hcap (TauSctorsNp.ca_none _ (np_map_types_none _ _)) np_map_types_length List.length_rev. lia. }
  have h2 := sndS (fstS (tsat_app _ _ _ _ _ _) h).
  rw hcaC skipn_all_app in h2.
  refine (tsat_map_types_bwd _ _ _ _ F _ _ _ _ (Forall_rev bn) _ _ h2).
  - intros d hd δ. destruct (bno d (proj2 (in_rev _ _) hd)) as [h1 h3]. exact (np_interp_ren kn tg md mt g0 gt caps tgof w δ _ h1 h3).
  - intros i. refine (trans (np_penv_md w As0 Gs hl i) _).
    exact (sym (tenv_args_app _ _ Cap _ Gs Is ltac:(lia) i)).
Qed.

End IdxNp.
End TauIdxNp.

(* ======== part: former ModelNestedTauCorrNpU.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the constructor correspondence premise [corr] of the np
    block record ([ModelNestedTauNpSyn]) from the uniform correspondence of
    [md' = mvp_np_md md] read with the uniform step genv (the conclusion of
    [TauSourceG.tau_sctors_corr] at [mvp_np_md md]), plus the decidable
    side condition [wfmi] on the field types and indices of [mvp_np_md md]
    (no constructor, match or projection of [kn]). *)

Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp. Import TauSourceNp. Import TauCorrNp.
Set Default Goal Selector "!".

Module TauCorrNpU.

Lemma np_k_gs (md : mutual_inductive_body) : mvp_np_okbw md = true -> #|mvp_np_gs md| = mvp_np_k md.
Proof.
  rw /mvp_np_okbw /mvp_np_gs /mvp_np_k => /andP [/andP [_ /Nat.eqb_eq hn] _].
  rw length_firstn. lia.
Qed.

Lemma np_md_params (md : mutual_inductive_body) : mvp_np_okbw md = true ->
  (mvp_np_md md).(ind_params) = skipn (mvp_np_k md) md.(ind_params).
Proof. intros h. by rw (mvp_np_md_raw_eqw md h). Qed.

Lemma np_md_bodies_length (md : mutual_inductive_body) : #|(mvp_np_md md).(ind_bodies)| = #|md.(ind_bodies)|.
Proof. rw /mvp_np_md. destruct mvp_np_okb; [cbn; by rw length_map|reflexivity]. Qed.

Lemma np_md_ptel_asm (md : mutual_inductive_body) : mvp_np_okbw md = true -> forallb is_assumption (ptel (mvp_np_md md)).
Proof.
  intros hok. rw /ptel forallb_rev (np_md_params md hok).
  move: hok; rw /mvp_np_okbw => /andP [_ ha].
  apply forallb_forall. intros x hx. apply (proj1 (forallb_forall _ _) ha x).
  rw -(firstn_skipn (mvp_np_k md) md.(ind_params)). apply in_or_app. right. exact hx.
Qed.

Section CorrNpU.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body) (g0 gt : genv)
  (caps : nat -> nat) (gsrc : context) (btof : nat -> one_inductive_body).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let gu := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Let md0 := mvp_np_md md.
Let wv v := subst_instance_valuation [] v.
Context (Cap : context)
  (hok : mvp_np_okbw md = true) (hgsrc : gsrc = mvp_np_gs md)
  (hA0 : mt.(ind_npars) = #|md0.(ind_params)|)
  (cn : Forall (fun d => d.(decl_body) = None) Cap) (cl : #|Cap| = #|gsrc|)
  (cfix : forall q d, nth_error Cap q = Some d ->
    classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
  (hCt : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    Forall (fun t => firstn #|gsrc| (List.rev t.(cstr_args)) = Cap /\ #|gsrc| <= #|t.(cstr_indices)|) (btof j).(ind_ctors))
  (hw0 : forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (hu : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
     forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     forall Bs, #|Bs| = #|md0.(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     sctors_corr gt tg mt xpredT v [] caps Bs gu md0 [] Bs kn b'.(ind_ctors) (btof j).(ind_ctors)).

Lemma np_k_gsrc : mvp_np_k md = #|gsrc|.
Proof. rw hgsrc. exact (eq_sym (np_k_gs md hok)). Qed.

Theorem np_corr_of_uniform : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = #|gsrc| ->
    pars_fit gt mt (wv v) As0 -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs ->
    sctors_corr_np gt tg mt xpredT v [] caps As0 gn md [] #|gsrc| As0 Gs kn Cap bj.(ind_ctors) (btof j).(ind_ctors).
Proof.
  intros φ v hv j bj hj As0 Gs hl hG fit gsat.
  rw -np_k_gsrc.
  refine (sctors_corr_np_of_uniform g0 gt kn tg mt xpredT v [] caps [] md As0 Gs Cap j bj _
    hok hj _ _ cn _ cfix gsat _ (np_md_ptel_asm md hok) (hw0 j) _).
  - rw -hA0. exact hl.
  - rw np_k_gsrc. exact hG.
  - rw np_k_gsrc. exact cl.
  - rw np_k_gsrc. exact (hCt j bj hj).
  - intros b' hb'. exact (hu φ v hv j b' hb' As0 (eq_trans hl hA0) fit).
Qed.

End CorrNpU.
End TauCorrNpU.

(* ======== part: former ModelNestedTauNpSyn.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the np block record and environment step
    [np_env_model_cons] with its syntactic premises discharged from the shape
    of the np-compiled original bodies (captured context, constructor shapes,
    sorts, relevance, parameter and index transfers).  What remains open is
    the model of the target, the uniform constructor correspondence of
    [mvp_np_md md] ([hu], [ModelNestedTauCorrNpU]), the decidable side
    condition [hw0] and the
    generic block facts (the recursive-argument facts come from the field
    check [mvp_fields_okb], [ModelNestedTauRecArgNp]). *)

Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp. Import TauParNp. Import TauIdxNp.
Import TauCapNp. Import TauCapNpC. Import TauNiBlockNp. Import TauSourceNp. Import TauCorrNp. Import TauCorrNpU.
Set Default Goal Selector "!".

Module TauNpSyn.

Lemma forall_asm_none (T : context) : forallb is_assumption T -> Forall (fun d => d.(decl_body) = None) T.
Proof.
  intros h. apply Forall_forall. intros [na [b|] ty] hd; [|reflexivity].
  move: h => /forallb_forall /(_ _ hd). discriminate.
Qed.

Lemma reln_len_asm l p (Γ : context) : forallb is_assumption Γ -> #|reln l p Γ| = #|l| + #|Γ|.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH] in l, p |- *; cbn; try discriminate; intros h; [lia|].
  rw IH; cbn; [exact h|lia].
Qed.

Section NpSyn.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md md' mt mdr : mutual_inductive_body) (g0 gt : genv)
  (caps : nat -> nat) (gsrc : context) (btof : nat -> one_inductive_body)
  (Σx : global_declarations) (u : Instance.t) (o : nat) (params : list nested_binder).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let wv v := subst_instance_valuation [] v.
Let F := nested_map_names (mvp_rename kn tg).
Let Cap := np_map_types F (List.rev gsrc).
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT) (declared_t : declared_minductive Σt tg mt)
  (nopi : tau_nopib tg mt xpredT = true) (tgof : genv_target_of tg g0 gt)
  (mono : md.(ind_universes) = Monomorphic_ctx) (mt_mono : mt.(ind_universes) = Monomorphic_ctx)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (hnov : md.(ind_variance) = None) (udecl : on_udecl univs md.(ind_universes))
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (hptel : mt.(ind_params) = md'.(ind_params))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars))
  (hnp : md.(ind_npars) = mt.(ind_npars) + #|gsrc|)
  (hmtp : context_assumptions mt.(ind_params) = mt.(ind_npars))
  (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
  (hbtof : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
     btof j = nested_declaration_body tg u o params j (mvp_original_body Σx kn tg mdr (mvp_np_body gsrc bj)))
  (hp : #|params| = mvp_npars mdr)
  (ci : forall j, j < #|md.(ind_bodies)| -> caps j = #|gsrc|)
  (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
  (hpa : forallb is_assumption (ptel md))
  (clo : mvp_closedb (declared_name Σc) md)
  (fok : mvp_fields_okb rest kn tg md)
  (pnoc : forall d, In d md'.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hgs : forallb is_assumption gsrc)
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (bnone : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices))
  (bnoc : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hok : mvp_np_okbw md = true) (hgsrc : gsrc = mvp_np_gs md)
  (hw0 : forall j b', nth_error (mvp_np_md md).(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (hu : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
     forall j b', nth_error (mvp_np_md md).(ind_bodies) j = Some b' ->
     forall Bs, #|Bs| = #|(mvp_np_md md).(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     sctors_corr gt tg mt xpredT v [] caps Bs (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
       (mvp_np_md md) [] Bs kn b'.(ind_ctors) (btof j).(ind_ctors)).

Lemma syn_pa' : Forall (fun d => d.(decl_body) = None) md'.(ind_params).
Proof. have h := Forall_rev hpn. rw List.rev_involutive in h. exact h. Qed.

Lemma syn_ga : Forall (fun d => d.(decl_body) = None) gsrc.
Proof. exact (forall_asm_none gsrc hgs). Qed.

Lemma syn_gnoc_kn : forall d, In d gsrc -> no_ind_occ kn d.(decl_type).
Proof. intros d hd. exact (proj1 (gnoc d hd)). Qed.

Lemma syn_hcap : mvp_np_cap kn tg mdr gsrc tg u o = Cap.
Proof. exact (np_cap_ren kn tg mdr gsrc u o gnoc). Qed.

Lemma syn_hct j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t ->
  exists c, t = mvp_np_tctor Σx kn tg mdr gsrc tg u o params j (btof j).(ind_sort) c /\
    #|gsrc| <= mvp_first_occ Σx kn (List.rev (c.(cstr_args) ++ gsrc)).
Proof.
  intros hj. rw (hbtof j bj hj).
  exact (@mvp_np_body_ctors hxf Σx kn tg mdr gsrc tg u o params j bj syn_gnoc_kn).
Qed.

Lemma syn_bt_sort j bj : nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_sort) = bj.(ind_sort).
Proof. intros hj. rw (hbtof j bj hj). reflexivity. Qed.

Lemma syn_hrel j bj : nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_relevance) = bj.(ind_relevance).
Proof. intros hj. rw (hbtof j bj hj). reflexivity. Qed.

Lemma syn_bt_inf j bj : nth_error md.(ind_bodies) j = Some bj -> ind_informative (btof j).
Proof. intros hj. rw (hbtof j bj hj). right. cbn. discriminate. Qed.

Lemma syn_bt_ctors j bj : nth_error md.(ind_bodies) j = Some bj -> #|(btof j).(ind_ctors)| = #|bj.(ind_ctors)|.
Proof.
  intros hj. rw (hbtof j bj hj). cbn [nested_declaration_body ind_ctors mvp_original_body nbv_constructors mvp_np_body].
  rw !length_map. reflexivity.
Qed.

Lemma syn_cap_none : Forall (fun d => d.(decl_body) = None) Cap.
Proof. rw -syn_hcap. exact (np_cap_none kn tg mdr gsrc u o). Qed.

Lemma syn_cap_length : #|Cap| = #|gsrc|.
Proof. rw -syn_hcap. exact (np_cap_length kn tg mdr gsrc u o). Qed.

Lemma syn_Cap_fixed : forall q d, nth_error Cap q = Some d ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed.
Proof.
  rw -syn_hcap. apply (np_Cap_fixed kn tg mdr gsrc u o).
  intros d hd. destruct (gnoc d hd) as [h1 h2]. exact (no_ind_occ_mvp_rename_target kn tg _ h1 h2).
Qed.

Lemma syn_cap_shape j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn #|gsrc| (List.rev t.(cstr_args)) = Cap.
Proof.
  intros hj k t ht. rw -syn_hcap.
  exact (@np_cap_shape hxf Σx kn tg mdr gsrc u o params j (btof j).(ind_sort) (btof j) (syn_hct j bj hj) k t ht).
Qed.

Lemma syn_bt_le j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gsrc| <= #|t.(cstr_args)|.
Proof.
  intros hj k t ht.
  exact (@np_bt_le hxf Σx kn tg mdr gsrc u o params j (btof j).(ind_sort) hp (btof j) (syn_hct j bj hj) k t ht).
Qed.

Lemma syn_bt_shape j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
  context_assumptions t.(cstr_args) = #|t.(cstr_args)|.
Proof.
  intros hj k t ht. rw -syn_hcap.
  exact (@np_bt_shape hxf Σx kn tg mdr gsrc u o params j (btof j).(ind_sort) (btof j) (syn_hct j bj hj) k t ht).
Qed.

Lemma syn_capix_val v j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t -> forall gv rv, #|gv| = #|gsrc| ->
  map (interp gt (wv v) (tenv gt (wv v) (skipn #|gsrc| (List.rev t.(cstr_args))) (tenv gt (wv v) Cap (penv gt (wv v) mt Bs) gv) rv))
    (firstn #|gsrc| t.(cstr_indices)) ≡ gv.
Proof.
  intros hj Bs k t ht gv rv hl. rw -syn_hcap.
  exact (@np_capix_val hxf Σx kn tg mdr gsrc hgs u o params j (btof j).(ind_sort) hp (btof j) (syn_hct j bj hj)
           gt (wv v) (penv gt (wv v) mt Bs) k t ht gv rv hl).
Qed.

Lemma syn_hA0 : mt.(ind_npars) = #|(mvp_np_md md).(ind_params)|.
Proof.
  rw (np_md_params md hok) length_skipn.
  have hk := np_k_gsrc md gsrc hok hgsrc. rw hk hparams length_app. lia.
Qed.

Lemma syn_idx_len j bj : nth_error md.(ind_bodies) j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gsrc| <= #|t.(cstr_indices)|.
Proof.
  intros hj k t ht. destruct (syn_hct j bj hj k t ht) as [c [-> hocc]].
  have h := @mvp_np_capix hxf Σx kn tg mdr gsrc hgs tg u o params j (btof j).(ind_sort) hp c hocc.
  have hl := f_equal (@List.length _) h. rw length_firstn /to_extended_list_k reln_len_asm in hl.
  - rw forallb_rev. rw /mvp_np_cap /mvp_lead_fields forallb_map. apply forallb_forall. intros; reflexivity.
  - rw /= List.length_rev mvp_np_cap_length in hl. rw -{1}hl. apply Nat.le_min_r.
Qed.

Lemma syn_hCt j bj : nth_error md.(ind_bodies) j = Some bj ->
  Forall (fun t => firstn #|gsrc| (List.rev t.(cstr_args)) = Cap /\ #|gsrc| <= #|t.(cstr_indices)|) (btof j).(ind_ctors).
Proof.
  intros hj. apply Forall_forall. intros t ht. destruct (In_nth_error _ _ ht) as [k hk].
  split; [exact (syn_cap_shape j bj hj k t hk)|exact (syn_idx_len j bj hj k t hk)].
Qed.

Definition syn_corr := np_corr_of_uniform univs retro rest kn tg md mt g0 gt caps gsrc btof Cap hok hgsrc syn_hA0
  syn_cap_none syn_cap_length syn_Cap_fixed syn_hCt hw0 hu.

Theorem np_env_model_cons_syn : realized_env_model Σc gn.
Proof.
  refine (@np_env_model_cons cf univs retro rest kn tg md md' mt g0 gt caps #|gsrc| gsrc btof
    modeled hg0 hgt wfr modeled0 fkn sht declared_t nopi mono mt_mono cls clt nop hnov udecl
    hparams hpn hnpt eq_refl hnp hmtp hbt ci hsort syn_bt_sort syn_bt_inf syn_bt_ctors sshape hpa clo
    (np_hrecarg rest kn tg md fok) (np_hrec_lt rest kn tg md fok) syn_hrel Cap syn_cap_none syn_cap_length syn_Cap_fixed syn_cap_shape syn_bt_le syn_bt_shape
    syn_capix_val _ _ syn_corr _ _ _).
  - intros φ v _ As0 hl h.
    exact (np_fit_tr kn tg md md' mt g0 gt caps tgof hptel syn_pa' pnoc (wv v) As0 hl h).
  - intros φ v _ As0 Gs _ _ h.
    exact (np_gs_tr kn tg md md' mt g0 gt caps gsrc Cap tgof hptel syn_pa' pnoc syn_ga gnoc eq_refl (wv v) As0 Gs h).
  - intros φ v _ As0 hl h.
    exact (np_fit_bwd kn tg md md' mt g0 gt caps tgof hptel hnpt syn_pa' pnoc (wv v) As0 hl h).
  - intros φ v _ As0 Gs _ _ h.
    exact (np_gs_bwd kn tg md md' mt g0 gt caps gsrc Cap tgof hptel syn_pa' pnoc syn_ga gnoc eq_refl (wv v) As0 Gs h).
  - intros φ v _ j bj hj As0 Gs Is hl hG _ _ h.
    rw (hbtof j bj hj) np_body_indices in h.
    exact (np_idx_tr kn tg md md' mt g0 gt caps gsrc Cap tgof hptel hnpt syn_pa' pnoc syn_ga eq_refl hparams
             (wv v) bj.(ind_indices) As0 Gs Is (bnone j bj hj) (bnoc j bj hj) hl hG h).
Qed.

End NpSyn.
End TauNpSyn.

(* ======== part: former ModelNestedTauHuNp.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the uniform constructor correspondence premise [hu] of
    [np_env_model_cons_syn] from [TauSourceG.tau_sctors_corr] applied to the
    reduced block [md0 = mvp_np_md md] (whose bodies are the
    [mvp_np_body gsrc bj]); the generic block [mt] has the np-compiled
    original bodies at the source positions.  Additive. *)

Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauCorr. Import TauSource. Import TauSourceG. Import TauCorrNpU.
Set Default Goal Selector "!".

Module TauHuNp.

Lemma np_md0_nth (md : mutual_inductive_body) j b' : mvp_np_okbw md = true ->
  nth_error (mvp_np_md md).(ind_bodies) j = Some b' ->
  exists bj, nth_error md.(ind_bodies) j = Some bj /\ b' = mvp_np_body (mvp_np_gs md) bj.
Proof.
  intros hok. rw (mvp_np_md_raw_eqw md hok) /= nth_error_map.
  destruct nth_error as [bj|]; cbn; [|discriminate]. intros [= <-]. now exists bj.
Qed.

Section HuNp.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body) (g0 gt : genv)
  (hgt : genv_ok gt) (caps : nat -> nat) (btof : nat -> one_inductive_body).
Context {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}.
Let md0 := mvp_np_md md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let wv v := subst_instance_valuation [] v.
Let g' := tau_target_genv_at gt tg mt caps.
Context (hok : mvp_np_okbw md = true)
  (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
  (hbtof : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
     btof j = nested_declaration_body tg (mvp_instance md0) #|mvp_originals rest kn tg md0| (mvp_params md0) j
       (mvp_original_body rest kn tg md0 (mvp_np_body (mvp_np_gs md) bj)))
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md0))
  (mt_npars : mt.(ind_npars) = #|md0.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md0.(ind_universes))
  (mt_copy : forall k cmd b bc, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     nth_error cmd.(ind_bodies) b = Some bc -> bc.(ind_indices) = [] ->
     ∑ B, nth_error mt.(ind_bodies) (#|md0.(ind_bodies)| + (mvp_base rest kn tg md0 k + b)) = Some B ×
       List.rev B.(ind_indices) = map nested_binder_decl (mvp_key_caps rest kn tg md0 k))
  (tgof : genv_target_of tg g0 gt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT) (mono : md0.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (orig_okb : forall i b', i < #|md0.(ind_bodies)| -> nth_error mt.(ind_bodies) i = Some b' ->
     forallb (fun cd => tau_fields_okb tg mt 0 [] (List.rev cd.(cstr_args)) cd.(cstr_indices)) b'.(ind_ctors) = true)
  (kx_cu : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     closedu_instance 0 k.1.2 = true)
  (kx_args : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     sigT (fun ue : option LevelSet.t => mvp_ue_ok ue (global_levels univs) /\
       mvp_args_capb_mt ue rest tg md0 mt (mvp_key_caps rest kn tg md0 k) k cmd = true))
  (kx_ccl : mvp_caps_closedb rest kn tg md0 = true)
  (kx_real : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) -> forall k cmd b J Bs cs Is, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     mvp_icontainer cmd = true -> #|k.2| = ind_npars cmd ->
     nth_error (mvp_copy_indices rest kn tg md0 k cmd) b = Some J -> #|Bs| = #|md0.(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     #|cs| = #|mvp_key_caps rest kn tg md0 k| ->
     (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md0 k)) p = Some B -> nth p cs ∅ ∈ interp gt (wv v) junk B) ->
     tau_img gt tg mt xpredT caps [] v Bs J (cs ++ Is) ≡
     iblock_original gt k.1.1 b k.1.2 v (map (interp g' (wv v) (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md0 k| Bs cs)) k.2) Is)
  (deps : mvp_deps_capb rest kn tg md0) (fok0 : mvp_fields_okb rest kn tg md0) (bnd : mvp_bounded_okb kn md0)
  (capsok : mvp_caps_okb rest kn tg md0) (idx : mvp_indices_okb kn tg md0)
  (hpa0 : forallb is_assumption md0.(ind_params)) (hnp0 : md0.(ind_npars) = #|md0.(ind_params)|).

Lemma np_mt_orig j b : nth_error md0.(ind_bodies) j = Some b ->
  nth_error mt.(ind_bodies) j = Some (nested_declaration_body tg (mvp_instance md0) #|mvp_originals rest kn tg md0|
    (mvp_params md0) j (mvp_original_body rest kn tg md0 b)).
Proof.
  intros hb. destruct (np_md0_nth md j b hok hb) as [bj [hj ->]].
  rw (hbt j bj hj) (hbtof j bj hj). reflexivity.
Qed.

Theorem np_hu : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
     forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     forall Bs, #|Bs| = #|md0.(ind_params)| -> pars_fit gt mt (wv v) Bs ->
     sctors_corr gt tg mt xpredT v [] caps Bs (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
       md0 [] Bs kn b'.(ind_ctors) (btof j).(ind_ctors).
Proof.
  intros φ v hv j b' hb' Bs hl fit.
  destruct (np_md0_nth md j b' hok hb') as [bj [hj eb]].
  rw (hbtof j bj hj) -eb -(np_md_bodies_length md).
  exact (@tau_sctors_corr orc hxf cf univs retro rest kn tg md0 g0 gt hgt caps hup hpxs mt mt_params mt_npars mt_univ
    np_mt_orig mt_copy tgof modeled wfr modeled0 ftg sht mono φ v nopi orig_okb kx_cu kx_args kx_ccl
    (kx_real φ v hv) deps fok0 bnd capsok idx hpa0 hnp0 j b' hb' Bs hl fit).
Qed.

End HuNp.
End TauHuNp.

(* ======== part: former ModelNestedTauNpCompile.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the np environment step [np_env_model_cons_syn] on the
    compiled block of the reduced source, [mt := mvp_compile rest kn tg md0]
    with [md0 := mvp_np_md md]: the block equations, the parameter split and
    the per-key facts ([TauSourceG.tau_compile_*]) are discharged; what
    remains are the compile-level checks, the side conditions and the model
    of the target.  Additive. *)

Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauCorr. Import TauSource. Import TauSourceG.
Import TauGenvNp. Import TauCorrNp. Import TauCorrNpU. Import TauNpSyn. Import TauHuNp.
Set Default Goal Selector "!".

Module TauNpCompile.

Lemma np_okb_parts md : mvp_np_okb md = true ->
  0 < mvp_np_k md /\ md.(ind_npars) = #|md.(ind_params)| /\ forallb is_assumption md.(ind_params).
Proof.
  rw /mvp_np_okb => /andP [/andP [/Nat.ltb_lt h1 /Nat.eqb_eq h2] h3]. now repeat split.
Qed.

(** Run 150: the same under the widened shape [mvp_np_okbw]. *)
Lemma np_okbw_parts md : mvp_np_okbw md = true ->
  md.(ind_npars_rec) <= md.(ind_npars) /\ md.(ind_npars) = #|md.(ind_params)| /\ forallb is_assumption md.(ind_params).
Proof. exact (proj1 (mvp_np_okbw_spec md)). Qed.

Lemma np_md0_raw md : mvp_np_okbw md = true -> mvp_np_md md = mvp_np_md_raw md.
Proof. intros h. by rw (mvp_np_md_raw_eqw md h). Qed.

Lemma np_md0_univ md : (mvp_np_md md).(ind_universes) = md.(ind_universes).
Proof. rw /mvp_np_md. destruct mvp_np_okb; reflexivity. Qed.

Lemma np_params_split md : mvp_np_okbw md = true -> md.(ind_params) = mvp_np_gs md ++ (mvp_np_md md).(ind_params).
Proof. intros h. rw np_md0_raw //=. rw /mvp_np_gs /mvp_np_params. now rw firstn_skipn. Qed.

Lemma forallb_app_inv {A} (p : A -> bool) l1 l2 : forallb p (l1 ++ l2) = true -> forallb p l1 = true /\ forallb p l2 = true.
Proof. rw forallb_app => /andP [h1 h2]. now split. Qed.

Lemma np_gs_asm md : mvp_np_okbw md = true -> forallb is_assumption (mvp_np_gs md).
Proof. intros h. have [_ [_ ha]] := np_okbw_parts md h. rw (np_params_split md h) in ha. exact (proj1 (forallb_app_inv _ _ _ ha)). Qed.

Lemma np_md0_asm md : mvp_np_okbw md = true -> forallb is_assumption (mvp_np_md md).(ind_params).
Proof. intros h. have [_ [_ ha]] := np_okbw_parts md h. rw (np_params_split md h) in ha. exact (proj2 (forallb_app_inv _ _ _ ha)). Qed.

Lemma np_md0_npars md : mvp_np_okbw md = true -> (mvp_np_md md).(ind_npars) = #|(mvp_np_md md).(ind_params)|.
Proof.
  intros h. have [hk [hn _]] := np_okbw_parts md h. rw np_md0_raw //= /mvp_np_params length_skipn.
  move: hk. rw /mvp_np_k. lia.
Qed.

Lemma np_npars_split md : mvp_np_okbw md = true -> md.(ind_npars) = #|(mvp_np_md md).(ind_params)| + #|mvp_np_gs md|.
Proof. intros h. have [_ [hn _]] := np_okbw_parts md h. rw hn {1}(np_params_split md h) length_app. lia. Qed.

Lemma np_binders_context (Γ : context) : forallb is_assumption Γ ->
  nested_binders_context (List.rev (map mvp_param_binder Γ)) = Γ.
Proof.
  rw /nested_binders_context map_rev List.rev_involutive map_map.
  induction Γ as [|[na [b|] T] Δ IH]; cbn; [reflexivity|discriminate|].
  intros h. now rw IH.
Qed.

Lemma np_ca_asm (Γ : context) : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof. induction Γ as [|[na [b|] T] Δ IH]; cbn; [reflexivity|discriminate|]. intros h. now rw IH. Qed.

Lemma np_forall_none_rev (Γ : context) : forallb is_assumption Γ -> Forall (fun d => d.(decl_body) = None) (List.rev Γ).
Proof. intros h. apply forall_asm_none. now rw forallb_rev. Qed.

Section NpCompile.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}.
Let md0 := mvp_np_md md.
Let gs := mvp_np_gs md.
Let mt := mvp_compile rest kn tg md0.
Let o := #|mvp_originals rest kn tg md0|.
Let u := mvp_instance md0.
Let params := mvp_params md0.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Context (btof : nat -> one_inductive_body)
  (hbtof0 : forall j b, nth_error md0.(ind_bodies) j = Some b ->
     btof j = nested_declaration_body tg u o params j (mvp_original_body rest kn tg md0 b)).
Context (hok : mvp_np_okbw md = true)
  (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (fkn : fresh_global kn rest) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT) (nopi : tau_nopib tg mt xpredT = true) (tgof : genv_target_of tg g0 gt)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (hnov : md.(ind_variance) = None) (udecl : on_udecl univs md.(ind_universes))
  (ci : forall j, j < #|md.(ind_bodies)| -> caps j = #|gs|)
  (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
  (clo : mvp_closedb (declared_name Σc) md)
  (fok : mvp_fields_okb rest kn tg md)
  (pnoc : forall d, In d md0.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (gnoc : forall d, In d gs -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (bnone : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Forall (fun d => d.(decl_body) = None) bj.(ind_indices))
  (bnoc : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall d, In d bj.(ind_indices) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hw0 : forall j b', nth_error md0.(ind_bodies) j = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors))
  (copy : mvp_copy_capb rest kn tg md0 = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md0.(ind_universes)) cmd.(ind_universes) k.1.2)
  (keys_levels : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
     LevelSet.Subset (mvp_levels md0 cmd) (global_levels univs))
  (blk : tau_block_okb tg mt = true)
  (certs : forall k cmd, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
    tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md0 k cmd)
      #|mvp_key_caps rest kn tg md0 k| k.2 (map nb_type (mvp_key_caps rest kn tg md0 k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md0) rest) (mvp_nokdb rest tg md0) = true)
  (caps_copies : forall k cmd b j, In k (mvp_keys rest kn tg md0) -> mvp_container rest k = Some cmd ->
    nth_error (mvp_copy_indices rest kn tg md0 k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md0 k|)
  (deps : mvp_deps_capb rest kn tg md0) (fok0 : mvp_fields_okb rest kn tg md0) (bnd : mvp_bounded_okb kn md0)
  (capsok : mvp_caps_okb rest kn tg md0) (idx : mvp_indices_okb kn tg md0).

Lemma nc_hpa0 : forallb is_assumption md0.(ind_params).
Proof. exact (np_md0_asm md hok). Qed.

Lemma nc_mt_params : mt.(ind_params) = nested_binders_context (mvp_params md0).
Proof. reflexivity. Qed.

Lemma nc_hptel : mt.(ind_params) = md0.(ind_params).
Proof. rw nc_mt_params /mvp_params. exact (np_binders_context _ nc_hpa0). Qed.

Lemma nc_mt_npars : mt.(ind_npars) = #|md0.(ind_params)|.
Proof. cbn. by rw /mvp_params List.length_rev length_map. Qed.

Lemma nc_mt_univ : mt.(ind_universes) = md0.(ind_universes).
Proof. reflexivity. Qed.

Lemma nc_mono0 : md0.(ind_universes) = Monomorphic_ctx.
Proof. rw /md0 np_md0_univ. exact mono. Qed.

Lemma nc_mt_mono : mt.(ind_universes) = Monomorphic_ctx.
Proof. rw nc_mt_univ. exact nc_mono0. Qed.

Lemma nc_md0_nth j bj : nth_error md.(ind_bodies) j = Some bj -> nth_error md0.(ind_bodies) j = Some (mvp_np_body gs bj).
Proof. intros hj. rw /md0 np_md0_raw //= nth_error_map hj. reflexivity. Qed.

Lemma nc_hbtof j bj : nth_error md.(ind_bodies) j = Some bj ->
  btof j = nested_declaration_body tg u o params j (mvp_original_body rest kn tg md0 (mvp_np_body gs bj)).
Proof. intros hj. exact (hbtof0 j _ (nc_md0_nth j bj hj)). Qed.

Lemma nc_hbt j bj : nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j).
Proof.
  intros hj. rw (nc_hbtof j bj hj).
  exact (mvp_compile_original_body (ft:=ft) (hxf:=hxf) rest kn tg md0 j _ (nc_md0_nth j bj hj)).
Qed.

Lemma nc_declared_t : declared_minductive Σt tg mt.
Proof. rw /declared_minductive /lookup_env /=. now left. Qed.

Lemma nc_hp : #|params| = mvp_npars md0.
Proof. by rw /params /mvp_params /mvp_npars List.length_rev length_map. Qed.

Lemma nc_hmtp : context_assumptions mt.(ind_params) = mt.(ind_npars).
Proof. rw nc_hptel nc_mt_npars. exact (np_ca_asm _ nc_hpa0). Qed.

Lemma nc_hnp : md.(ind_npars) = mt.(ind_npars) + #|gs|.
Proof. rw nc_mt_npars. exact (np_npars_split md hok). Qed.

Lemma nc_hpa : forallb is_assumption (ptel md).
Proof. rw /ptel forallb_rev. exact (proj2 (proj2 (np_okbw_parts md hok))). Qed.

Definition nc_hu := @np_hu orc hxf cf univs retro rest kn tg md mt g0 gt hgt caps btof hup hpxs hok nc_hbt nc_hbtof
  nc_mt_params nc_mt_npars nc_mt_univ
  (fun k cmd b bc => tau_compile_mt_copy (ft:=ft) (hxf:=hxf) rest kn tg md0 k cmd b bc)
  tgof modeled wfr modeled0 ftg sht nc_mono0 nopi
  (tau_compile_orig_okb (ft:=ft) (hxf:=hxf) rest kn tg md0 blk)
  (tau_compile_kx_cu (ft:=ft) (hxf:=hxf) rest kn tg md0 copy)
  (tau_compile_kx_args (ft:=ft) (hxf:=hxf) univs rest kn tg md0 copy keys_levels)
  (tau_compile_kx_ccl (ft:=ft) (hxf:=hxf) rest kn tg md0 copy)
  (fun φ v hv => @tau_compile_kx_real orc ft hxf cf univs retro rest kn tg md0 g0 hg0 gt hgt caps hup hpxs
     tgof modeled wfr modeled0 ftg sht nc_mono0 copy keys_consistent keys_levels φ v hv blk certs caps_copies)
  deps fok0 bnd capsok idx nc_hpa0 (np_md0_npars md hok).

Theorem np_env_model_cons_compile : realized_env_model Σc gn.
Proof.
  exact (@np_env_model_cons_syn hxf cf univs retro rest kn tg md md0 mt md0 g0 gt caps gs btof rest u o params
    modeled hg0 hgt wfr modeled0 fkn sht nc_declared_t nopi tgof mono nc_mt_mono cls clt nop hnov udecl
    (np_params_split md hok) (np_forall_none_rev _ nc_hpa0) nc_hptel (eq_sym nc_mt_npars) nc_hnp nc_hmtp nc_hbt nc_hbtof
    nc_hp ci hsort sshape nc_hpa clo fok pnoc (np_gs_asm md hok) gnoc bnone bnoc hok eq_refl hw0 nc_hu).
Qed.

End NpCompile.
End TauNpCompile.

(* ======== part: former ModelNestedTauNpCompileB.v ======== *)
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the no-occurrence side conditions of
    [np_env_model_cons_compile] ([pnoc], [gnoc], [bnone], [bnoc]) from one
    decidable check [mvp_np_noocb] on the source block.  Additive. *)

Import TauNpCompile.

Module TauNpCompileB.
Definition np_env_model_cons_compile_b {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}
  univs retro rest kn tg md g0 gt caps {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}
  btof hbtof0 hok (hnoc : mvp_np_noocb kn tg md = true) modeled hg0 hgt wfr modeled0 fkn ftg sht nopi tgof mono cls clt nop hnov udecl
  ci hsort sshape clo fok :=
  @np_env_model_cons_compile orc ft hxf cf univs retro rest kn tg md g0 gt caps hup hpxs btof hbtof0 hok
    modeled hg0 hgt wfr modeled0 fkn ftg sht nopi tgof mono cls clt nop hnov udecl ci hsort sshape clo fok
    (np_noocb_md0 kn tg md hok hnoc) (np_noocb_gs kn tg md hnoc) (np_noocb_bnone kn tg md hnoc) (np_noocb_bnoc kn tg md hnoc).
End TauNpCompileB.

End ModelNestedTauNp.

(* ---- run 212: merged from ModelNestedTauCapNpB.v ---- *)
Module ModelNestedTauCapNpB.
(** * Option (A′), layer A4 (run 135): the capture premises of the np block
    record in block form

    Lifts the per-body capture facts of ModelNestedTauCapNpC.v to the
    block-indexed shape taken by the section of ModelNestedTauNiBlockNp.v
    ([cap_shape], [bt_le], [bt_shape], [capix_val], [Cap_fixed], and the
    [Cap] facts): for a target block [btof] each of whose bodies has only
    constructors [mvp_np_tctor c] (result index and sort may depend on the
    body) with the moved parameters [gs] before the first occurrence.
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic MetaRocq.SetModel.ModelSets MetaRocq.SetModel.ModelInterp MetaRocq.SetModel.ModelTelescope MetaRocq.SetModel.ModelInductive.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpNonUniform MetaRocq.SetModel.Nested.NestedMvpNpCapSyn.
Import MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Nested.ModelNestedIndexedRealization.

Set Default Goal Selector "!".

Module ModelNestedTauCapNpB (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNp.ModelNestedTauNp Z C.
Import L.
Import TauCapNpC.

Module TauCapNpB.

Section CapNpB.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (gs : context) (hgs : forallb is_assumption gs).
Context (u : Instance.t) (o : nat) (params : list nested_binder) (resf : nat -> nat) (sf : nat -> sort).
Context (hp : #|params| = mvp_npars md).
Context (bodies : list one_inductive_body) (btof : nat -> one_inductive_body)
  (hctb : forall j bj, nth_error bodies j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t ->
    exists c, t = mvp_np_tctor Σ kn target md gs target u o params (resf j) (sf j) c /\
     #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs))).

Let Cap := mvp_np_cap kn target md gs target u o.

Lemma np_cap_none_b : Forall (fun d => d.(decl_body) = None) Cap.
Proof. exact (np_cap_none kn target md gs u o). Qed.

Lemma np_cap_length_b : #|Cap| = #|gs|.
Proof. exact (np_cap_length kn target md gs u o). Qed.

Lemma np_cap_shape_b : forall j bj, nth_error bodies j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn #|gs| (List.rev t.(cstr_args)) = Cap.
Proof.
  intros j bj hj. exact (@np_cap_shape hxf Σ kn target md gs u o params (resf j) (sf j) (btof j) (hctb j bj hj)).
Qed.

Lemma np_bt_le_b : forall j bj, nth_error bodies j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gs| <= #|t.(cstr_args)|.
Proof.
  intros j bj hj. exact (@np_bt_le hxf Σ kn target md gs u o params (resf j) (sf j) hp (btof j) (hctb j bj hj)).
Qed.

Lemma np_bt_shape_b : forall j bj, nth_error bodies j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
  context_assumptions t.(cstr_args) = #|t.(cstr_args)|.
Proof.
  intros j bj hj. exact (@np_bt_shape hxf Σ kn target md gs u o params (resf j) (sf j) (btof j) (hctb j bj hj)).
Qed.

Lemma np_capix_val_b (g : genv) (w : valuation) (γof : list ZFSet -> nat -> ZFSet) :
  forall j bj, nth_error bodies j = Some bj ->
  forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t -> forall gv rv, #|gv| = #|gs| ->
  map (interp g w (tenv g w (skipn #|gs| (List.rev t.(cstr_args))) (tenv g w Cap (γof Bs) gv) rv))
    (firstn #|gs| t.(cstr_indices)) ≡ gv.
Proof.
  intros j bj hj Bs.
  exact (@np_capix_val hxf Σ kn target md gs hgs u o params (resf j) (sf j) hp (btof j) (hctb j bj hj) g w (γof Bs)).
Qed.

Lemma np_Cap_fixed_b sel uv n :
  (forall d, In d gs -> no_ind_occ target (nested_map_names (mvp_rename kn target) d.(decl_type))) ->
  forall q d, nth_error Cap q = Some d -> classify_ifield target sel uv n (q + 0) d.(decl_type) = ik_fixed.
Proof. exact (np_Cap_fixed kn target md gs u o sel uv n). Qed.

End CapNpB.
End TauCapNpB.
End ModelNestedTauCapNpB.
End ModelNestedTauCapNpB.
