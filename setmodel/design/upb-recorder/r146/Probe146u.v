From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.SetModel Require Import SetTheory NestedMvpElab NestedMvpElabTests NestedMvpInfer NestedMvpTarget NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeKK NestedMvpMutualizeKLast NestedMvpIContainer NestedMvpCompile SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations ModelNestedGenv ModelNestedEnv NestedMvpMutualizeKKEnv NestedMvpBornChecks NestedMvpBorn NestedMvpZeta NestedMvpShare NestedMvpShareChecks NestedMvpBornIx NestedMvpBornIxK NestedMvpBornIxC NestedMvpBornIxW NestedMvpConvD NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpZeta NestedMvpNormGen NestedMvpBornChecks NestedMvpBornStrip NestedMvpBornStripC NestedMvpNormGenCopy NestedMvpNormGenWl NestedMvpBornFix NestedMvpBetaChain NestedMvpNorm2 NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpNormGen3 NestedMvpCvLead NestedMvpBornChecksN3 NestedMvpBornLevels NestedMvpBornIxAll NestedMvpArgUp NestedMvpBornSortEq NestedMvpBornLevelsSrc NestedMvpBornUp.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11 NestedMvpOrcTab.
From Stdlib Require Import ssrbool.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[local] Instance r83_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergyaf_on config.prop_checker_flags.
#[local] Instance r83_ft : mvp_ftab := mvp_ft_nil.
Time Definition orc_all : mvp_orc := {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
Definition orc_f : mvp_orc := mvp_orc_fas orc_all.
(* recorder only (r129, A'): APR=1 replaces convSpec0 in the environment by its form where the
   non-uniform parameters (the last npars - npars_rec ones) are leading indices: they become the
   first constructor arguments and the first index of every constructor conclusion; ind_type,
   cstr_type and every occurrence [tInd convSpec0 args] are unchanged. *)
Definition aflag := false.
From MetaRocq.SetModel Require NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNormGenUpA NestedMvpIContainerIx NestedMvpCompileIx NestedMvpShareIx.
Definition uflag := true.
Definition xflag := true.
(* r130: the real transformation of the theory replaces the r129 emulation *)
Definition apr_md (m : mutual_inductive_body) : mutual_inductive_body := NestedMvpNonUniform.mvp_np_md m.
Definition apr_env (l : global_declarations) : global_declarations :=
  map (fun x : kername × global_decl => match x.2 with
    | InductiveDecl m => if x.1.2 == "convSpec0" then (x.1, InductiveDecl (apr_md m)) else x
    | _ => x end) l.
Definition el_rest_a := if aflag then apr_env el_rest_b else el_rest_b.
Time Definition md_t := mvp_elab_block (lookup_global el_rest_a) el_kn typing_block.
(* recorder only (r121): ZETA=1 replaces every replaced container by its zeta block before the KK translation *)
From MetaRocq.SetModel Require NestedMvpZeta.
Definition zflag := false.
(* recorder only (r122, T3): TOPC=1 runs the whole born route on the first replaced container of
   [typing] (convSpec0) as a TOP block, over the declarations that precede it *)
Definition cflag := true.
Time Definition cs_t0 := mvp_k_conts ((el_kn, InductiveDecl md_t) :: el_rest_a).
Fixpoint findrepl0 (l : global_declarations) : option ((kername × mutual_inductive_body) × global_declarations) :=
  match l with
  | [] => None
  | (k, InductiveDecl m) :: l' => if mvp_k_replb cs_t0 k m then Some (k, m, l') else findrepl0 l'
  | _ :: l' => findrepl0 l'
  end.
Time Definition topc0 := if cflag then findrepl0 el_rest_a else None.
Time Definition kn := match topc0 with Some (k, _, _) => k | None => el_kn end.
Time Definition md := match topc0 with Some (_, m, _) => m | None => md_t end.
Time Definition rest0 := match topc0 with Some (_, _, l) => l | None => el_rest_a end.
Time Definition cs0 := mvp_k_conts ((kn, InductiveDecl md) :: rest0).
Definition zrest (l : global_declarations) : global_declarations :=
  map (fun x : kername × global_decl => match x.2 with
    | InductiveDecl m => if mvp_k_replb cs0 x.1 m then match NestedMvpZeta.mvp_zeta_block x.1 m with Some mz => (x.1, InductiveDecl mz) | None => x end else x
    | _ => x end) l.
Time Definition rest := if zflag then zrest rest0 else rest0.
Time Definition cs := mvp_k_conts ((kn, InductiveDecl md) :: rest).
Definition idx {A} (l : list A) := combine (seq 0 #|l|) l.
From MetaRocq.SetModel Require Import NestedMvpArgUp NestedMvpArgSOpen NestedMvpInferZ NestedMvpArgSOpenZ NestedMvpBornN5.
From MetaRocq.SetModel Require Import NestedMvpConvZ NestedMvpArgSOpenZ7 NestedMvpRechain NestedMvpRechainD.
From MetaRocq.SetModel Require Import NestedMvpInferS NestedMvpArgSOpenZ8.
From MetaRocq.SetModel Require Import NestedMvpConvZT NestedMvpArgSOpenZ9 NestedMvpConvTmpl NestedMvpArgSOpenZ10.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.SetModel Require Import NestedMvpRechain.
From MetaRocq.SetModel Require Import NestedInductiveRenaming NestedMvpTyping NestedMutualSyntax.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
Local Open Scope list_scope.
Definition envlv (D : global_declarations) : LevelSet.t :=
  fold_right (fun d acc => match d.2 with
    | ConstantDecl cb => mvp_lv cb.(cst_type) (match cb.(cst_body) with Some b => mvp_lv b acc | None => acc end)
    | InductiveDecl m => mvp_lv_block m acc end) (LevelSet.singleton Level.lzero) D.
From MetaRocq.Common Require Import UniversesDec.
From MetaRocq.SetModel Require Import NestedMvpOrcTab.
Definition mem2 (F : list (sort * sort)) s s' := existsb (fun p => (p.1 == s) && (p.2 == s')) F.
Definition mk (l : list (Level.t * nat)) : sort :=
  sType (match l with
  | e :: r => fold_left (fun u e => Universe.sup u (Universe.make e)) r (Universe.make e)
  | [] => Universe.of_level Level.lzero end).
From MetaRocq.SetModel Require Import NestedMvpEnvLevels NestedMvpCopyArity NestedMvpSrcArity NestedMvpArgSOpenZ12 NestedMvpBornN12.
Definition orcu (u : sort -> sort -> bool) : mvp_orc :=
  mvp_orc_fas {| mvp_upb := u; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
From MetaRocq.SetModel Require Import NestedMvpNormGen4 NestedMvpConvCert NestedMvpArgSOpenZ13.
Definition acb13 {orc : mvp_orc} {ft : mvp_ftab} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_capb_n13 ue Σ kn tg md mt caps k cmd.
From MetaRocq.SetModel Require Import NestedMvpConvRup NestedMvpArgSOpenZ14 NestedMvpBornN14 NestedMvpArgSOpenD15 NestedMvpBornN15.
Definition acb15 {orc : mvp_orc} {ft : mvp_ftab} (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd.
From MetaRocq.SetModel Require Import NestedMvpBornKb NestedMvpConvRup2.
(* run 115 recorder body: n12 raw args + every conjunct of mvp_born_okb_gue at Le := mvp_tab_levels_e (acb := mvp_acb_n12). *)
Definition fk {A} (f : A -> bool) (l : list (nat * A)) := flat_map (fun p => if f p.2 then [] else [p.1]) l.
Definition bl (b : bool) : list nat := if b then [] else [0].
Section Ck.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition acb11 ue mt caps k cmd : bool := mvp_args_capb_n11 ue Σ kn tg md mt caps k cmd.
Definition acbt (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool := true.
Definition ctk keys T k : bool * bool := match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    (forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_n3 true Σ tg md T k.1.1 cmd k kc Tc b c) b.(ind_ctors)) cmd.(ind_bodies),
     forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
        existsb (fun k0 => k == k0) keys || alli (mvp_born_redcb_n3 true Σ tg md T k.1.1 cmd k kc Tc) 0 Tc) b.(ind_ctors)) cmd.(ind_bodies))
  | None => (true, true) end.
Definition keyk (b : mvp_bshared) k : list nat := match mvp_container Σ k with
  | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_n3 true Σ tg md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer_nu cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_copy_orderb Σ k.1.1 cmd then
      if mvp_s2_key_okb Σ tg mvp_ssw k cmd then
        if mvp_beta_key_okb_wyl ue Σ tg md true (mvp_beta_alt ue Σ tg md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then [] else [5]
      else [4] else [3] else [2] else [1]
    | None => [] end.
Definition consk (L : LevelSet.t) keys k : bool := if existsb (fun k0 => k == k0) keys then true else
    match mvp_container Σ k with
    | Some cmd => if mvp_poly_inst cmd.(ind_universes) k.1.2 then forallb (mvp_univ_okb L) k.1.2 else false
    | None => true end.
Fixpoint wu12 Le mt caps ui (i : nat) prev (args : list term) (ps : context) : list nat :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    (if mvp_arg_capb_n14 (Some Le) Σ kn tg md mt caps ui a p' then [] else [i])
    ++ wu12 Le mt caps ui (S i) (a :: prev) args ps
  | _, _ => [] end.
Definition argsf Le (b : mvp_bshared) : list nat :=
  flat_map (fun e : nat * (mvp_key * list nested_binder) => let e1 := e.2 in
     match mvp_container Σ e1.1 with
     | Some cmd => map (fun i => e.1 * 100 + i) (wu12 Le b.(bsh_mt) e1.2 e1.1.1.2 0 [] e1.1.2 (List.rev cmd.(ind_params)))
     | None => [] end) (idx b.(bsh_T)).
Definition capf L (b : mvp_bshared) : list nat :=
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_g_l true Σ tg md (acb15 Σ kn tg md) L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) (idx b.(bsh_T)).
Definition chk (md0 : mutual_inductive_body) (b : mvp_bshared) (j : nat) : list nat :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  let lk := lookup_global Σ in let cv := mvp_copy_cvy Σ in let oki := mvp_poly_inst in
  let ik := b.(bsh_sh).(msh_ik) in let keys := b.(bsh_sh).(msh_keys) in let no := #|b.(bsh_sh).(msh_origs)| in
  let ks := idx (mvp_bkeys T) in
  match j with
  | 0 => bl (mvp_bixk_closedb_n2 true Σ tg md T)
  | 1 => fk (mvp_born_allb_n3u_k true Σ tg md ik keys b.(bsh_mt) no lk oki cv (Some Le) T) ks
  | 2 => fk (fun k => (ctk keys T k).1) ks
  | 3 => fk (fun k => (ctk keys T k).2) ks
  | 4 => fk (consk (mvp_tab_levels Σ md T) keys) ks
  | 5 => flat_map (fun p => map (fun c => p.1 * 10 + c) (keyk b p.2)) ks
  | 6 => bl (mvp_copies_validb_bsh Σ kn tg md b)
  | 7 => capf Le b
  | 8 => bl (mvp_copies_recb_sh tg md no b.(bsh_cps) && mvp_caps_closedb_k Σ kn tg md ik)
  | 9 => bl (mvp_origs_validb_bsh kn tg md b)
  | 10 => bl (mvp_born_okb_gue true Σ kn tg md (fun _ => Le) (acb15 Σ kn tg md) lk oki cv b)
  | 11 => argsf Le b
  | 12 => bl (mvp_born_allb_n3u true Σ tg md lk oki cv (Some Le) b)
  | 13 => bl (mvp_born_ctorsb_n3 true Σ tg md keys T)
  | 14 => bl (mvp_born_keyb_n3 true Σ kn tg md b)
  | 15 => bl (mvp_born_consb_t Σ md keys T)
  | _ => [] end.
End Ck.
Time Definition md0 := mvp_kk_ren (mvp_mutualize_kk cs rest).2 kn md.
Time Definition prep {orc : mvp_orc} (kb : bool) (_ : unit) :=
  let mk := mvp_mutualize_kk cs rest in
  let d' := mk.1 in
  let md' := mvp_kk_ren mk.2 kn md in
  let tg := mvp_target_name d' kn in
  match (if uflag then mvp_born_pre_env_upa else mvp_born_pre_env) d' kn md' with
  | Some md2 =>
    let ks := mvp_env_consts d' in
    let ft := mvp_ngen_copy_ft_wln_ks_k kb true mvp_wl_default ks d' kn tg md2 in
    let ft2 := mvp_ngen_copy_ft2nfr4_ks_k (ft := ft) kb 8 true mvp_wl_default ks d' kn tg md2 in
    let b := (if xflag then mvp_bshare_bixk_n3_ix (ft := ft) (ft2 := ft2) true d' kn tg md2 else mvp_bshare_bixk_n3 (ft := ft) (ft2 := ft2) true d' kn tg md2) in
    Some (d', tg, md2, ft, ft2, b, md')
  | None => None end.
Time Definition PT := (global_declarations * kername * mutual_inductive_body * mvp_ftab * mvp_ftab2 * mvp_bshared * mutual_inductive_body)%type.
Definition prepu (kb : bool) (u : sort -> sort -> bool) := @prep (orcu u) kb tt.
Definition chku (P : PT) (j : nat) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @chk (orcu u) ft ft2 d' kn tg md2 md' b j.
Definition ntab (P : PT) : nat := #|bsh_T P.1.2|.
Definition srt (s : sort) : nat * list (Level.t * nat) :=
  match s with sProp => (0, []) | sSProp => (1, []) | sType u => (2, LevelExprSet.elements u) end.
Definition seqb (s s' : sort) : bool := s == s'.
(* run 133 Rocq vm probe: convSpec0 as TOP block under A' (APR), born route with the G1 table
   (mvp_born_pre_env_upa) and the G2 share twin (mvp_bshare_bixk_n3_ix); oracle orc_f. *)
From MetaRocq.SetModel Require Import NestedMvpBornLp NestedMvpBornL11 NestedMvpEnvLevels NestedMvpBornUp NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpXOracleS NestedMvpBornL15 NestedMvpArgSOpenD15.
From MetaRocq.SetModel Require Import NestedMvpBornFinal NestedMvpBornFinalStepU3 NestedMvpBornOrigCv NestedMvpBornLevels NestedMvpBornBodiesFinal NestedMvpBornBodiesFinalU2 NestedMvpBornTyckAll.
Definition NEW419 : list (sort * sort) := [
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 1); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 1); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.820", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.1012", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.1012", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Corelib.Init.Datatypes.86", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Init.Datatypes.87", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.210", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.440", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.439", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Corelib.Init.Datatypes.86", 0); (Level.level "Corelib.Init.Datatypes.87", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 1)], mk [(Level.level "MetaRocq.Utils.MROption.137", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.812", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.811", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.532", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.811", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.812", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2336", 0)]);
  (mk [(Level.level "MetaRocq.Common.Universes.2336", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.439", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.440", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.210", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.536", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.536", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.201", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.1009", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.1009", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.643", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.345", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.117", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.117", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.345", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.117", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.532", 0); (Level.level "MetaRocq.Common.BasicAst.533", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.530", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1231", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1249", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1257", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.478", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.470", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.513", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.806", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.631", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.631", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.843", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.843", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 1)], mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 1)], mk [(Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1473", 1)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 1)]);
  (mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)], mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 1); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1246", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Common.Universes.3008", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.530", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICFixObligation.77", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.746", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.746", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.755", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.759", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.763", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.766", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.632", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.632", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.470", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.470", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.441", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 1)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)], mk [(Level.lzero, 0); (Level.lzero, 1); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 1); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 1); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 1); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.MROption.136", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.643", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.230", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.230", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.lzero, 0)], mk [(Level.level "MetaRocq.Common.BasicAst.229", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.229", 0)], mk [(Level.level "MetaRocq.Common.BasicAst.191", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.647", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.649", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.478", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 1)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.478", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.616", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.534", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.535", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.536", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.537", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 1); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 1); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 1); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 1); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 1)]);
  (mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.517", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.524", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.911", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.918", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.920", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.927", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICAst.136", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Init.Datatypes.197", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.level "Corelib.Lists.ListDef.21", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Corelib.Lists.ListDef.22", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Lists.ListDef.21", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Corelib.Lists.ListDef.22", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICAst.89", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.347", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.347", 0)], mk [(Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.345", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.643", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.223", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.level "MetaRocq.Common.BasicAst.643", 0)], mk [(Level.level "MetaRocq.Utils.All_Forall.222", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.level "MetaRocq.Common.Environment.8941", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.554", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.564", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.505", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)]);
  (mk [(Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.82", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.118", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.126", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.137", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.utils.PCUICPrimitive.76", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.227", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.233", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.244", 0); (Level.level "MetaRocq.PCUIC.PCUICTyping.250", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Utils.All_Forall.82", 0); (Level.level "MetaRocq.Utils.All_Forall.83", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.1931", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.PCUIC.PCUICCumulativitySpec.1227", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.84", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.439", 0); (Level.level "MetaRocq.Utils.All_Forall.440", 0); (Level.level "MetaRocq.Utils.All_Forall.441", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)]);
  (mk [(Level.level "MetaRocq.Common.EnvironmentTyping.505", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Common.Environment.8941", 0); (Level.level "MetaRocq.Common.EnvironmentTyping.505", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.222", 0); (Level.level "MetaRocq.Utils.All_Forall.223", 0); (Level.level "MetaRocq.Utils.All_Forall.224", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.820", 0); (Level.level "MetaRocq.Common.BasicAst.821", 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0); (Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Utils.All_Forall.534", 0); (Level.level "MetaRocq.Utils.All_Forall.535", 0); (Level.level "MetaRocq.Utils.All_Forall.536", 0); (Level.level "MetaRocq.Utils.All_Forall.537", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)])
].
Definition uo419 (s s' : sort) : bool := (s == s') || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW419.
Definition orc_c : mvp_orc := orcu uo419.
From MetaRocq.SetModel Require Import NestedMvpBornOrigCv NestedMvpCompileIx NestedMvpShareIx NestedMvpILead NestedMvpOrigIxChecks.
From MetaRocq.SetModel Require Import NestedMvpCapT NestedMvpBornBodiesFinal NestedMvpBornBodiesFinalU2 NestedMvpBornTyckAll NestedMvpBornCopiesIx NestedMvpIndexed3 NestedMvpBornFinalStepIx NestedMvpBornTwinsIx NestedMvpBornFinal.
From MetaRocq.SetModel Require Import NestedMvpNpOnInd NestedMvpNpIndSortsB NestedMvpMutualizeKLast NestedMvpMutualizeKKeptP ModelNestedKKBornFoldIx.
(* run 137 Rocq vm probe of the decidable part of the A6 born fold
   (ModelNestedKKBornFoldIx): real environment of [typing] (no APR emulation:
   the fold applies [mvp_np_md] itself), certified oracle NEW419, the
   table choices of probes 136b/136c. *)
Section F.
Context {orc : mvp_orc}.
Definition ftf0 (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) : mvp_ftab :=
  mvp_ngen_copy_ft_wln_ks_k true true mvp_wl_default (mvp_env_consts d') d' kn tg md2.
Definition ft2f0 (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ngen_copy_ft2nfr4_ks_k (ft := ftf0 d' kn tg md2) true 8 true mvp_wl_default (mvp_env_consts d') d' kn tg md2.
End F.
Definition Lff0 (d' : global_declarations) (kn : kername) (md' md2 : mutual_inductive_body) := mvp_tab_levels_e d' md' md2.
Definition mkb0 := mvp_mutualize_kkbx (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) cs_t0.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen ModelNestedBetaInst.
From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L TauCorr BornCorrR BornTau BornDen.
Definition kcode x : nat := match x with ik_rec _ _ => 0 | ik_fixed => 1 | _ => 2 end.
Definition idxd (tg : kername) (npc m : nat) (uc : Instance.t) (kl : list term) (q : nat) (ic it : list term) : bool :=
  forallb (tau_free tg (q + npc)) ic && (it == mvp_cap_args m q ++ map (tau_spec uc kl q) ic).
Definition fldd (tg kc : kername) (cmd mt : mutual_inductive_body) (copies : list nat) (capTs : list term)
  (uc : Instance.t) (kl : list term) (xo1 : list term -> term -> term -> term -> bool)
  (nk1 : list term -> term -> term -> bool) (lok : list term -> nat -> term -> term -> bool)
  (ex : list term -> nat -> term -> term -> list nat) (fd : list term) (q : nat) (tc tt : term) : nat * nat * bool * bool * list nat :=
  let m := #|capTs| in let D := fd ++ List.rev capTs in
  let c1 := classify_ifield kc xpredT (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc in
  let c2 := classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt in
  let ts := tau_spec uc kl q tc in
  let okf := match c1, c2 with
    | ik_rec b0 ic, ik_rec j it => (nth_error copies b0 == Some j) && idxd tg cmd.(ind_npars) m uc kl q ic it
    | ik_fixed, _ => tau_free tg (q + cmd.(ind_npars)) tc &&
       ((tt == ts) || (mvp_beta_okb (mvp_wfu 0) (xo1 D ts) D ts && (Some tt == mvp_beta tg ts))
        || nk1 D ts tt || (tt == NestedMvpIContainer.mvp_strip_up ts))
    | _, _ => false end in
  let bl := match c1, c2 with ik_fixed, ik_rec _ _ => tau_free tg (q + cmd.(ind_npars)) tc && lok fd q tc tt | _, _ => false end in
  (kcode c1, kcode c2, okf, bl, match c1, c2 with ik_fixed, ik_rec _ _ => (if tau_free tg (q + cmd.(ind_npars)) tc then 1 else 0) :: ex fd q tc tt | _, _ => [] end).
Fixpoint fldsd (tg kc : kername) (cmd mt : mutual_inductive_body) (copies : list nat) (capTs : list term)
  (uc : Instance.t) (kl : list term) (xo1 : list term -> term -> term -> term -> bool)
  (nk1 : list term -> term -> term -> bool) (lok : list term -> nat -> term -> term -> bool)
  (ex : list term -> nat -> term -> term -> list nat) (fd : list term) (q : nat) (Tc Tt : context) {struct Tc} : list (nat * nat * bool * bool * list nat) :=
  match Tc, Tt with
  | c :: Tc, t :: Tt => fldd tg kc cmd mt copies capTs uc kl xo1 nk1 lok ex fd q c.(decl_type) t.(decl_type) ::
      fldsd tg kc cmd mt copies capTs uc kl xo1 nk1 lok ex (mvp_fdom tg kc c.(decl_type) (tau_spec uc kl q c.(decl_type)) :: fd) (S q) Tc Tt
  | [], [] => []
  | _, _ => [(9,9,false,false,[])] end.
Definition ctord (tg kc : kername) (cmd mt : mutual_inductive_body) (copies : list nat) (capTs : list term)
  (uc : Instance.t) (kl : list term) (xo1 : list term -> term -> term -> term -> bool)
  (nk1 : list term -> term -> term -> bool) (lok : list term -> nat -> term -> term -> bool) (ex : list term -> nat -> term -> term -> list nat) (cc ct : constructor_body) :=
  let m := #|capTs| in
  (map decl_type (firstn m (List.rev ct.(cstr_args))) == capTs, #|ct.(cstr_args)| =? m + #|cc.(cstr_args)|,
   fldsd tg kc cmd mt copies capTs uc kl xo1 nk1 lok ex [] 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))),
   idxd tg cmd.(ind_npars) m uc kl #|cc.(cstr_args)| cc.(cstr_indices) ct.(cstr_indices)).
Definition copd (tg kc : kername) (cmd mt : mutual_inductive_body) (copies : list nat) (capTs : list term)
  (uc : Instance.t) (kl : list term) (xo1 : list term -> term -> term -> term -> bool)
  (nk1 : list term -> term -> term -> bool) (lok : list term -> nat -> term -> term -> bool) (ex : list term -> nat -> term -> term -> list nat) :=
  map (fun bb => match nth_error copies bb with
    | Some j => match nth_error cmd.(ind_bodies) bb, nth_error mt.(ind_bodies) j with
        | Some bc, Some bt => (bb, j, #|bc.(ind_ctors)| =? #|bt.(ind_ctors)|,
             map (fun p => ctord tg kc cmd mt copies capTs uc kl xo1 nk1 lok ex p.1 p.2) (combine bc.(ind_ctors) bt.(ind_ctors)))
        | _, _ => (bb, j, false, []) end
    | None => (bb, 999, true, []) end) (seq 0 #|copies|).
Definition fsum (l : list (nat * nat * bool * bool * list nat)) : list (nat * nat * nat * list nat) :=
  map (fun p => (p.1, p.2.1.1.1.1, p.2.1.1.1.2, p.2.2)) (filter (fun p => negb (p.2.1.1.2 || p.2.1.2)) (combine (seq 0 #|l|) l)).
Definition csum (l : list (bool * bool * list (nat * nat * bool * bool * list nat) * bool)) :=
  map (fun p => let '(b1, b2, fl, ix) := p.2 in (p.1, (b1, b2, ix), fsum fl, #|fl|)) (combine (seq 0 #|l|) l).
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in let no := #|md2.(ind_bodies)| in
    let ue := Some (Lff0 d' kn md' md2 T) in
    let R := mvp_brank d' tg no mt T in
    let ftx := ftf0 d' kn tg md2 in
    let ft2x := ft2f0 (orc := orc_c) d' kn tg md2 in
    let rdf := fun k q tc => mvp_born_red_b2 (orc := orc_c) (ft := ftx) (ft2 := ft2x) d' tg true k q tc in
    let xo := fun _ : mvp_key => born_xos (orc := orc_c) true ue d' in
    let nk := fun (_ : mvp_key) (D : list term) (t t' : term) => mvp_nokdb (ft := ftx) d' tg md2 D t t' in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let rkK (k : born_K T) := mvp_brk R (born_key_of T dk k) in
      let ra := born_rdalt tg T xo nk rdf in
      Some (map (fun i => match born_kopt T i with
        | Some kk =>
          let key := born_key_of T dk kk in
          let lok := born_lok tg mt (born_K T) (fun k => (born_key_of T dk k).1.1) (born_kcmd d' md2 T dk) (fun _ => xpredT)
             (born_kcopies d' md2 T dk) (fun k => #|born_kcapTs T dk k|) rkK (born_bky_k tg mt d' T xo rdf ra dk) (born_keqb T) kk in
          let ex := fun fd q tc tt =>
            (match classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + #|born_kcapTs T dk kk|) tt with
             | ik_rec j it => match born_bky_k tg mt d' T xo rdf ra dk kk fd q tc with
                | Some (k', b', itx) => [1; rkK k'; rkK kk; b'; j; (fun b : bool => if b then 1 else 0) (nth_error (born_kcopies d' md2 T dk k') b' == Some j); (fun b : bool => if b then 1 else 0) (it == itx); (fun b : bool => if b then 1 else 0) (born_keqb T k' kk)]
                | None => [0; j] end
             | _ => [7] end) ++ [(fun b : bool => if b then 1 else 0) (ra key fd q tc); (fun b : bool => if b then 1 else 0) (rdf key q tc == tt)] in
          let cd := copd tg key.1.1 (born_kcmd d' md2 T dk kk) mt (born_kcopies d' md2 T dk kk) (born_kcapTs T dk kk)
             key.1.2 (born_kkey T dk kk) (xo key) (nk key) lok ex in
          (i, map (fun e => let '(bb, j, lo, cs) := e in (bb, j, lo, csum cs)) cd)
        | None => (i, []) end) [39;40])
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 el_rest_b in ck r.1 el_kn (mvp_kk_ren r.2 el_kn md_t)).
End P.
