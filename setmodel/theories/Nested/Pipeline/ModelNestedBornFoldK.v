(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNorm2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC.

Module NestedMvpNormGenS.
(** * Run 202: UNTRUSTED entries for the second-level copy fields (gate 25)

    The copy generators of [NestedMvpBornKb.v] / [NestedMvpNormGenRu.v]
    iterate over the born table [mvp_btab_bixk_n3]; the gate's shared block
    is built over [mvp_btab_bixk_n3_ix] (run 198), whose extra keys (the
    second-level copies, e.g. under the nested [convSpec0]) get no entries,
    so their fields stay unreduced and fail [tau_field_okb] (gate 25).
    [mvp_ngens_ents ok] proposes, for each field of a key of the ix table
    that mentions the target and has no [mvp_beta] reduct, the current
    certificate extended by the upA-β walk ([mvp_ngenk]) and the β walk
    ([mvp_ngen2]) and, for a given list of constants, the δ/ι/β walk
    ([mvp_ngen_full]) while the replay makes progress (at most [n] steps);
    the entry is kept when the final reduct passes the shape filter [ok]
    ([mvp_gens_okb]: the target occurs only as the head of the field,
    i.e. a plain recursive field).  [mvp_ft2_s] prepends these entries to
    a copy table.  Nothing here is trusted: every entry is replayed by the
    certified [mvp_nred2] and every theorem over a copy table is generic in
    it. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpNorm2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC.
Set Default Goal Selector "!".

(** The field is a plain recursive one: under products whose domains do not
    mention [tg] (and lifts), the target applied to arguments that do not
    mention it, or no occurrence at all. *)
Fixpoint mvp_gens_rec (tg : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => if mvp_nmentions tg A then false else mvp_gens_rec tg B
  | tUp _ _ A => mvp_gens_rec tg A
  | _ =>
    match head t with
    | tInd i _ args =>
      if eqb i.(inductive_mind) tg then forallb (fun a => negb (mvp_nmentions tg a)) args
      else negb (mvp_nmentions tg t)
    | _ => negb (mvp_nmentions tg t)
    end
  end.

Definition mvp_gens_okb (tg : kername) (r : term) : bool :=
  mvp_gens_rec tg (if mvp_up_occ tg r then mvp_strip_up r else r).

Fixpoint mvp_gens_unup (t : term) : term :=
  match t with tUp _ _ a => mvp_gens_unup a | _ => t end.

(** Run 202 (class B): also accept a field whose reduct is, under lifts, an
    application of one of the inductives named in [hs] (e.g. [sigT]): the
    container then gets its own born key and copy. *)
Definition mvp_gens_okh (hs : list ident) (tg : kername) (r : term) : bool :=
  if mvp_gens_okb tg r then true else
  match head (mvp_gens_unup r) with
  | tInd i _ _ => existsb (fun h => eqb h i.(inductive_mind).2) hs
  | _ => false
  end.

Section GenS.
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (Σ : global_declarations) (target : kername) (ok : term -> bool) (ks : list kername).

Definition mvp_ngens_step (t : term) (c : mvp_nc2) (r : term) : option (mvp_nc2 × term) :=
  let lk := lookup_global Σ in
  let try1 (d : mvp_nc2) (k : unit -> option (mvp_nc2 × term)) :=
    let c' := mvp_n2seq c d in
    match mvp_nred2 lk (nfl := mvp_ft_nfl) c' t with
    | Some r' => if r' == r then k tt else Some (c', r')
    | None => k tt
    end in
  try1 (nc2_old (mvp_ngenk lk (nfl := mvp_ft_nfl) target None false r)) (fun _ =>
  try1 (mvp_ngen2 lk (nfl := mvp_ft_nfl) r) (fun _ =>
  match ks with
  | [] => None
  | _ => try1 (nc2_old (mvp_ngen_full lk (nfl := mvp_ft_nfl) target ks r)) (fun _ => None)
  end)).

Fixpoint mvp_ngens_loop (n : nat) (t : term) (c : mvp_nc2) (r : term) : mvp_nc2 × term :=
  match n with
  | 0 => (c, r)
  | S n => match mvp_ngens_step t c r with
           | Some (c', r') => mvp_ngens_loop n t c' r'
           | None => (c, r)
           end
  end.

Definition mvp_ngens_ents (n : nat) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if negb (mvp_nmentions target t) then [] else
           if (match mvp_beta target t with Some _ => true | None => false end) then [] else
           let cb := match mvp_ft2cert t with Some c => c | None =>
                       nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) end in
           match mvp_nred2 lk (nfl := mvp_ft_nfl) cb t with
           | Some r0 =>
             if ok r0 then [] else
             let '(c1, r1) := mvp_ngens_loop n t cb r0 in
             if r1 == r0 then [] else if ok r1 then [(t, c1)] else []
           | None => []
           end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

End GenS.

(** The copy table [ft2] with the entries over the ix born table in front.
    [ksn]: names of the environment constants the δ/ι/β walk
    [mvp_ngen_full] may unfold (empty: the walk is not tried; with all the
    environment constants it costs about 18 s on the typing-top env). *)
Definition mvp_ft2_s {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc} (sb : bool) (n : nat)
  (ok : kername -> term -> bool) (ksn : list ident) (Σ : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : mvp_ftab2 :=
  let ks := filter (fun k => existsb (fun h => eqb h k.2) ksn) (mvp_env_consts Σ) in
  mvp_ft2_of_list_k (@mvp_ftk ft2)
    (mvp_ngens_ents Σ target (ok target) ks n (mvp_btab_bixk_n3_ix sb Σ kn target md) ++ @mvp_ftl2 ft2).
End NestedMvpNormGenS.

(* ---- run 212: host file ModelNestedBornFoldK.v ---- *)
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpShareIx NestedMvpBornNoInner.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedTauNewIndG ModelNestedNewInd ModelNestedIndexedRealization.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTauNewIndG.ModelNestedFieldOkG.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpBornBeta2 ModelNestedBornBlock NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKbxNp.ModelNestedBornKbx MetaRocq.SetModel.Nested.Pipeline.ModelNestedKKBornFoldIx.NestedMvpNormGenUpA MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornBlock.NestedMvpBornInstIx.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornKargs ModelNestedBornCert ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornKargs.ModelNestedBornCaps MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornCert.ModelNestedBornArgs.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require NestedMvpNorm.
From MetaRocq.SetModel Require Import ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpBornRank NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpMutualizeKKEnv.
From MetaRocq.SetModel Require Import NestedMvpMutualizeKKeptP NestedMvpMutualizePos ModelNestedGenv ModelNestedKKBorn ModelNestedBornEnv.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornEnv.ModelNestedBornWf.
From MetaRocq.SetModel Require Import NestedMvpNormGen4 NestedMvpBornFix NestedMvpBornBodiesFinal NestedMvpShareIx ModelNestedBornEnv.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpNormGen4.NestedMvpBornKb MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornNuU.
From MetaRocq.SetModel Require Import NestedMvpNormGenRu.
Import ModelNestedBornFoldK.NestedMvpNormGenS.
From MetaRocq.SetModel Require Import ModelNestedBornFold.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornFold.ModelNestedBornGate.
From MetaRocq.SetModel Require Import ModelNestedBornFold.
Set Default Goal Selector "!".

(** * Run 169: the born fold keeping the translated tops

    design/R169-keep-translated.md §2.1.  [mvp_env_okb_nbk] is a third,
    additive arm after the run 151 wrapper [mvp_env_okb_nb] (unchanged):
    [mvp_env_okb_nbx Σ := if mvp_env_okb_nb Σ then true else mvp_env_okb_nbk Σ],
    and [checked_consistency_gen_nbx] keeps the shape of
    [checked_consistency_gen_nb].  New content only. *)
Module ModelNestedBornFoldK (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornFold.ModelNestedBornFold Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L.

Section FoldK.
Context {cf : checker_flags} {orc : mvp_orc}.

(** * Run 169: the fold keeping the translated tops (design/R169-keep-translated.md §2.1)
    [mvp_env_okb_nbk_d] walks the declarations as [mvp_env_okb_nbf_d],
    but over the extended list [e]: after a born step at [(kn, md)] on
    [e] the list becomes [(kn, md) :: (tg, mt) :: e], so later blocks are
    checked against the translated blocks.  Each declaration name is
    checked fresh in [e] and in scope of the original declarations up to
    it ([born_const_scopeb], [born_scopeb]).  The model of [e] is built by
    induction ([mvp_env_okb_nbk_inv]) and restricted once to the original
    declarations ([mvp_env_okb_nbk_model]). *)
Definition born_fold_topk_r201 univs retro (base : global_declarations) kn md : option global_declarations :=
  if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2f born_Lff born_tu univs retro base kn md
  then Some ((kn, InductiveDecl md) :: (mvp_target_name base kn,
         InductiveDecl (mvp_kkbx_block (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true born_ftf born_ft2f base kn md)) :: base)
  else if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
       born_ftf born_ft2r born_Lff born_tur univs retro base kn md
  then Some ((kn, InductiveDecl md) :: (mvp_target_name base kn,
         InductiveDecl (mvp_kkbx_block (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true born_ftf born_ft2r base kn md)) :: base)
  else None.

(** * Run 202: a third table choice, lazily after the run 169 two
    ([born_fold_topk_r201], frozen): the copy table [born_ft2s] =
    [born_ft2r] with the untrusted entries of [NestedMvpNormGenS.v] in
    front (second-level copy fields of the ix born table reduced to plain
    recursive fields (class D) or to [sigT] containers through
    [is_relevant]/[is_irrelevant]/[lift_typing] (class B), gate 25). *)
Definition born_ft2s (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ft2_s (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (ft := born_ftf d' kn tg md2) (ft2 := born_ft2r (orc := orc) d' kn tg md2)
    (orc := orc) true 12 (mvp_gens_okh ["sigT"])
    ["is_relevant"; "is_irrelevant"; "lift_typing0"; "lift_typing"; "lift_typing1"] d' kn tg md2.
Definition born_tus (d : global_declarations) (kn : kername) (md : mutual_inductive_body) : mvp_btab :=
  let tg := mvp_target_name d kn in
  mvp_btabu (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true d kn tg md
    (ft := born_ftf d kn tg md) (ft2 := born_ft2s d kn tg md) (orc := orc).

Definition born_fold_topk univs retro (base : global_declarations) kn md : option global_declarations :=
  match born_fold_topk_r201 univs retro base kn md with
  | Some e => Some e
  | None =>
    if born_step_b (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) (cf := cf) true true
         born_ftf born_ft2s born_Lff born_tus univs retro base kn md
    then Some ((kn, InductiveDecl md) :: (mvp_target_name base kn,
           InductiveDecl (mvp_kkbx_block (orc := orc) (hxf := mvp_hkcusxwnoplcitbdergyaf_on) true born_ftf born_ft2s base kn md)) :: base)
    else None
  end.

Definition born_const_scopeb univs retro (rest : global_declarations) kn cb : bool :=
  let P := declared_name (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro) in
  if wfm P 0 cb.(cst_type) then
    match cb.(cst_body) with Some b => wfm P 0 b | None => true end
  else false.

Fixpoint mvp_env_okb_nbk_d (ncs : list (term × NestedMvpNorm.mvp_nc)) univs retro (decls : global_declarations) :
  option global_declarations :=
  match decls with
  | [] => Some []
  | (kn, d) :: rest =>
    match mvp_env_okb_nbk_d ncs univs retro rest with
    | None => None
    | Some e =>
      if declared_name (mk_global_env univs e retro) kn then None else
      match d with
      | ConstantDecl cb =>
        if born_const_scopeb univs retro rest kn cb then Some ((kn, ConstantDecl cb) :: e) else None
      | InductiveDecl md =>
        if born_scopeb univs retro rest kn md then
          if mvp_block_okb_nx ncs e kn md then Some ((kn, InductiveDecl md) :: e)
          else born_fold_topk univs retro e kn md
        else None
      end
    end
  end.

Definition mvp_env_okb_nbk (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  match mvp_env_okb_nbk_d ncs Σ.(universes) Σ.(retroknowledge) Σ.(declarations) with
  | Some _ => true
  | None => false
  end.

(** The scope premises of [realized_env_model_restr] for [ds]. *)
Definition born_restr_ok univs retro (ds : global_declarations) : Type :=
  (forall c cb, declared_constant (mk_global_env univs ds retro) c cb ->
    wfm (declared_name (mk_global_env univs ds retro)) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name (mk_global_env univs ds retro)) 0 b) ×
  (forall ind mdecl idecl, declared_inductive (mk_global_env univs ds retro) ind mdecl idecl ->
    ind_closed (declared_name (mk_global_env univs ds retro)) mdecl idecl ×
    tclosed (declared_name (mk_global_env univs ds retro)) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices))).

Lemma born_fresh_of_declared_name univs retro e kn :
  declared_name (mk_global_env univs e retro) kn = false -> fresh_global kn e.
Proof.
  intros h. apply Forall_forall. intros [c d] hin ec. cbn in ec. subst c.
  have h' := declared_name_In (mk_global_env univs e retro) kn d hin. by rw h in h'.
Qed.

Lemma born_wf_cons_ext univs retro rest e kn d :
  fresh_global kn e ->
  extends (mk_global_env univs rest retro) (mk_global_env univs e retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, d) :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs e retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, d) :: e) retro).
Proof.
  intros fe ext [hu hd] wfe. depelim hd. destruct o as [f ud hud on].
  have wfd : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro) := (hu, hd).
  pose proof (@weakening_on_global_decl pcuic_positivity_criterion PCUICWeakeningEnvTyp.comparison_positivity_stable _ _
    (lift_typing typing) _ _ _ kn d
    (weaken_env_prop_typing (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
    (weaken_arities_prop_typing (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) wfd wfe ext on) as on'.
  destruct wfe as [hu' hd']. split; [exact hu'|]. constructor; [exact hd'|].
  constructor; [exact fe|exact hud|exact on'].
Qed.

Lemma born_restr_ok_cons univs retro rest kn d :
  born_restr_ok univs retro rest ->
  match d with
  | ConstantDecl cb => born_const_scopeb univs retro rest kn cb = true
  | InductiveDecl md => born_scopeb univs retro rest kn md = true
  end ->
  born_restr_ok univs retro ((kn, d) :: rest).
Proof.
  intros [hc hi] hs. set (S := mk_global_env univs ((kn, d) :: rest) retro).
  have himp : forall c, declared_name (mk_global_env univs rest retro) c -> declared_name S c.
  { intros c h. rw /declared_name /=. rw /declared_name in h. by rw h orb_true_r. }
  split.
  - intros c cb [e|h].
    + injection e as e1 e2. subst c d. move: hs. rw /born_const_scopeb. cbv zeta.
      case ht: (wfm _ 0 _); [|discriminate]. intros hb.
      split; [done|intros b eb; rw eb in hb; exact hb].
    + have [h1 h2] := hc c cb h.
      split; [exact (wfm_impl _ _ _ _ himp h1)|intros b hb; exact (wfm_impl _ _ _ _ himp (h2 b hb))].
  - intros ind mdecl idecl [hm hn]. destruct hm as [e|hm].
    + injection e as e1 e2. subst d. subst kn.
      split; [exact (mvp_closedb_spec _ _ _ _ hs hn)|exact (mvp_closedb_indices _ _ _ _ hs hn)].
    + have hdi : declared_inductive (mk_global_env univs rest retro) ind mdecl idecl by split.
      have [h1 h2] := hi _ _ _ hdi.
      split; [exact (ind_closed_impl _ _ _ _ himp h1)|exact (tclosed_impl _ _ _ _ himp h2)].
Qed.

Lemma born_fresh_top kn tg dt e :
  kn <> tg -> fresh_global kn e -> fresh_global kn ((tg, dt) :: e).
Proof. intros ne fe. constructor; [cbn; intros e'; exact (ne (eq_sym e'))|exact fe]. Qed.

(** Run 236: with the joint component (the born groups of the replaced
    steps, over the names of the extended environment). *)
Theorem mvp_env_okb_nbk_invg ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  forall e, mvp_env_okb_nbk_d ncs univs retro decls = Some e ->
  extends (mk_global_env univs decls retro) (mk_global_env univs e retro) ×
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs e retro) ×
  (forall x, In x decls -> In x e) ×
  born_restr_ok univs retro decls ×
  ∑ g : genv, realized_env_model (mk_global_env univs e retro) g ×
    born_groups (declared_name (mk_global_env univs e retro)) g.
Proof.
  intros hretro. induction decls as [|[kn d] rest IH]; intros wfs haf e hok.
  - cbn in hok. injection hok as <-. split; [apply extends_refl|]. split; [exact wfs|].
    split; [intros x []|]. split.
    + split; [intros c cb []|intros ind mdecl idecl [[] _]].
    + exists (genv_checked_n ncs []). split; [|exact []]. destruct wfs as [[hu] hd].
      exact (nested_env_model_n ncs univs retro [] (hup := hup) hretro hu hd haf eq_refl).
  - have wfr := mvp_kk_wf_tail univs retro _ _ wfs.
    have [hafr hax] := mvp_kk_axf_tail univs retro _ _ haf.
    cbn [mvp_env_okb_nbk_d] in hok.
    destruct (mvp_env_okb_nbk_d ncs univs retro rest) as [e0|] eqn:he0; [|discriminate].
    have [ext0 [wfe0 [sub0 [ro0 [g [R Gs]]]]]] := IH wfr hafr e0 eq_refl.
    case hdn: (declared_name (mk_global_env univs e0 retro) kn) in hok; [discriminate|].
    have fe := born_fresh_of_declared_name univs retro e0 kn hdn.
    have subd : forall d' c, declared_name (mk_global_env univs e0 retro) c = true ->
      declared_name (mk_global_env univs ((kn, d') :: e0) retro) c = true
      := fun d' c h => declared_name_cons univs retro kn d' e0 c h.
    have nec : forall c, declared_name (mk_global_env univs e0 retro) c = true -> (kn == c) = false.
    { intros c h. have e1 := declared_name_fresh univs retro kn e0 c fe h.
      destruct (eqb_spec kn c) as [->|]; [by elim e1|reflexivity]. }
    have subtg : forall md0 dt c, declared_name (mk_global_env univs e0 retro) c = true ->
      declared_name (mk_global_env univs ((kn, InductiveDecl md0) :: (mvp_target_name e0 kn, dt) :: e0) retro) c = true.
    { intros md0 dt c h. rw /declared_name /=. rw /declared_name in h. by rw h !orb_true_r. }
    have wfc := born_wf_cons_ext univs retro rest e0 kn d fe ext0 wfs wfe0.
    have extc := mvp_kk_ext_cons_same univs retro rest e0 kn d fe ext0.
    have subc : forall x, In x ((kn, d) :: rest) -> In x ((kn, d) :: e0).
    { intros x [<-|h]; [left; reflexivity|right; exact (sub0 x h)]. }
    destruct d as [cb|md].
    + case hs: (born_const_scopeb univs retro rest kn cb) in hok; [|discriminate].
      injection hok as <-.
      split; [exact extc|]. split; [exact wfc|]. split; [exact subc|].
      split; [exact (born_restr_ok_cons univs retro rest kn (ConstantDecl cb) ro0 hs)|].
      exists (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
      split; [exact (mvp_kkbx_model_const univs retro e0 kn cb g wfc hax R)|].
      exact (born_groups_offk _ _ kn g (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)) (subd _) nec
        (fun ind u v a _ => eq_refl) Gs).
    + case hs: (born_scopeb univs retro rest kn md) in hok; [|discriminate].
      have ro := born_restr_ok_cons univs retro rest kn (InductiveDecl md) ro0 hs.
      case hn: (mvp_block_okb_nx ncs e0 kn md) in hok.
      * injection hok as <-.
        split; [exact extc|]. split; [exact wfc|]. split; [exact subc|]. split; [exact ro|].
        have wfc' := wfc. subst retro. destruct wfc' as [[hu] hd]. cbn in hd. depelim hd.
        exists (genv_step_nx ncs g e0 kn md).
        split; [exact (nested_env_step_n ncs univs e0 kn md g (hup := hup) hu hd o R hn)|].
        exact (born_groups_offk _ _ kn g _ (subd _) nec (born_offk_step_nx ncs g e0 kn md) Gs).
      * have ne : kn <> mvp_target_name e0 kn by (intros e'; exact (mvp_target_name_neq e0 kn (eq_sym e'))).
        have subt : forall dt, forall x, In x ((kn, InductiveDecl md) :: rest) ->
          In x ((kn, InductiveDecl md) :: (mvp_target_name e0 kn, dt) :: e0).
        { intros dt x [<-|h]; [left; reflexivity|right; right; exact (sub0 x h)]. }
        have extt : forall dt, extends (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
          (mk_global_env univs ((kn, InductiveDecl md) :: (mvp_target_name e0 kn, dt) :: e0) retro).
        { intros dt. apply mvp_kk_ext_cons_same; [exact (born_fresh_top _ _ _ _ ne fe)|].
          exact (mvp_kk_ext_cons_fresh univs retro rest e0 _ ext0). }
        rw /born_fold_topk in hok.
        case h201: (born_fold_topk_r201 univs retro e0 kn md) in hok; last first.
        { case hb'': (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hok; [|discriminate].
          injection hok as <-.
          have [wt [g' [R' a]]] := born_step_modelg (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2s born_Lff born_tus univs retro (hup := hup) kn md e0 g wfc R hb''.
          split; [exact (extt _)|]. split; [exact wt|]. split; [exact (subt _)|]. split; [exact ro|].
          exists g'. split; [exact R'|]. refine (born_groups_born univs retro e0 _ kn _ _ _ g g' fe (mvp_target_name_fresh e0 kn) (subtg md _ ) _ a Gs).
          rw /declared_name /= eqb_refl. reflexivity. }
        injection hok as ->. move: h201. rw /born_fold_topk_r201 => hok.
        case hb: (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hok.
        { injection hok as <-.
          have [wt [g' [R' a]]] := born_step_modelg (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
            true true born_ftf born_ft2f born_Lff born_tu univs retro (hup := hup) kn md e0 g wfc R hb.
          split; [exact (extt _)|]. split; [exact wt|]. split; [exact (subt _)|]. split; [exact ro|].
          exists g'. split; [exact R'|]. refine (born_groups_born univs retro e0 _ kn _ _ _ g g' fe (mvp_target_name_fresh e0 kn) (subtg md _ ) _ a Gs).
          rw /declared_name /= eqb_refl. reflexivity. }
        case hb': (born_step_b _ _ _ _ _ _ _ _ _ _ _) in hok; [|discriminate].
        injection hok as <-.
        have [wt [g' [R' a]]] := born_step_modelg (hpxs := mvp_px_sound_hkcusxwnoplcitbdergyaf) (ft := mvp_ft_nil)
          true true born_ftf born_ft2r born_Lff born_tur univs retro (hup := hup) kn md e0 g wfc R hb'.
        split; [exact (extt _)|]. split; [exact wt|]. split; [exact (subt _)|]. split; [exact ro|].
        exists g'. split; [exact R'|]. refine (born_groups_born univs retro e0 _ kn _ _ _ g g' fe (mvp_target_name_fresh e0 kn) (subtg md _ ) _ a Gs).
        rw /declared_name /= eqb_refl. reflexivity.
Qed.

Theorem mvp_env_okb_nbk_inv ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  forall e, mvp_env_okb_nbk_d ncs univs retro decls = Some e ->
  extends (mk_global_env univs decls retro) (mk_global_env univs e retro) ×
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs e retro) ×
  (forall x, In x decls -> In x e) ×
  born_restr_ok univs retro decls ×
  ∑ g : genv, realized_env_model (mk_global_env univs e retro) g.
Proof.
  intros hretro wfs haf e hok.
  have [x1 [x2 [x3 [x4 [g [R _]]]]]] := mvp_env_okb_nbk_invg ncs univs retro decls (hup := hup) hretro wfs haf e hok.
  exact (x1, (x2, (x3, (x4, existT _ g R)))).
Qed.

Theorem mvp_env_okb_nbk_model ncs univs retro decls {hup : mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_nbk ncs (mk_global_env univs decls retro) = true ->
  ∑ g : genv, realized_env_model (mk_global_env univs decls retro) g.
Proof.
  intros hretro wfs haf. rw /mvp_env_okb_nbk /=.
  case he: (mvp_env_okb_nbk_d ncs univs retro decls) => [e|]; [|discriminate]. intros _.
  have [_ [_ [sub [[hc hi] [g R]]]]] := mvp_env_okb_nbk_inv ncs univs retro decls (hup := hup) hretro wfs haf e he.
  exists g. exact (realized_env_model_restr univs retro decls e g sub hc hi R).
Qed.

(** The run 151 wrapper, frozen; the wrapper tries the kept fold lazily after it. *)

Definition mvp_env_okb_nbx (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env) : bool :=
  if mvp_env_okb_nb ncs Σ then true else mvp_env_okb_nbk ncs Σ.

Lemma mvp_env_okb_nbx_of_nb ncs Σ : mvp_env_okb_nb ncs Σ = true -> mvp_env_okb_nbx ncs Σ = true.
Proof. by rw /mvp_env_okb_nbx => ->. Qed.

Lemma mvp_env_okb_nbx_of_k ncs Σ : mvp_env_okb_nbk ncs Σ = true -> mvp_env_okb_nbx ncs Σ = true.
Proof. rw /mvp_env_okb_nbx => ->. by case: mvp_env_okb_nb. Qed.

Theorem checked_consistency_gen_nbx (ncs : list (term × NestedMvpNorm.mvp_nc)) (Σ : global_env_ext) na s t
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_nbx ncs Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf haf hok hs ht. move: hok. rw /mvp_env_okb_nbx.
  case hnb: mvp_env_okb_nb => /= hk.
  - exact (checked_consistency_gen_nb ncs Σ na s t (hup := hup) hretro hwf haf hnb hs ht).
  - destruct Σ as [[univs decls retro] φ]; cbn in *.
    have [g R] := mvp_env_okb_nbk_model ncs univs retro decls (hup := hup) hretro (fst hwf) haf hk.
    exact (realized_consistency (mk_global_env univs decls retro, φ) _ R na s t hwf hs ht).
Qed.

End FoldK.

Definition checked_prop_consistency_nbx {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nbx (cf := prop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_sprop_consistency_nbx {orc : mvp_orc} ncs Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_nbx (cf := sprop_checker_flags) (orc := orc) ncs Σ (hup := hup) na sSProp t hretro hwf haf hok eq_refl ht.

End ModelNestedBornFoldK.
