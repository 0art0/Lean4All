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
From MetaRocq.SetModel Require Import NestedMvpNpOnInd NestedMvpNpIndSortsB NestedMvpMutualizeKLast ModelNestedKKBornFoldIx.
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
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen.
From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen ModelNestedBornWf ModelTelescope ModelNestedBetaInst.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornArgs ModelNestedBornArgsAr ModelNestedBornCertAr ModelNestedBetaInst.
(* r147 T1: compiler-side alternative of R146: table keys are computed from the
   UNFOLDED (raw) arguments, the emitted references keep the normalised ones. *)
Section U.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Fixpoint normu (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := normu T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match mvp_bixn_key Σ target d cty (tInd ind u args) with
    | Some (ind', k', cs, bs, mvs) =>
      let T' := mvp_badd_key k' bs r.1 in
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => (T', mvp_born_ref Σ target md T' d ind' k' (mvp_bix_idx cs mvs c r.2))
      | None => (T, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (T, t)
  end.
Fixpoint normsu (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := normu T d cty a in let r' := normsu r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.
Definition fieldu (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := normsu T d cty args in
    match mvp_bixn_key Σ target d cty (tInd ind u args) with
    | Some (ind', k', cs, bs, mvs) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => Some (mvp_badd_key k' bs r.1, ind', k', mvp_bix_idx cs mvs c r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Definition atu (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => fieldu T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q)
                  (mvp_born_red_b2 Σ target sb k q tc)
  | _ => None
  end.
Fixpoint fieldsu (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match atu T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    fieldsu T' C cmd k kc Tc (S q) F
  end.
Definition stepu (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in fieldsu T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.
Fixpoint passu (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab * list mvp_key :=
  match Σr with
  | [] => (T, todo)
  | (c, _) :: Σr' =>
    let T' := fold_left stepu (filter (fun k => k.1.1 == c) todo) T in
    passu Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.
Fixpoint iteru (Σc : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σc, todo with
  | [], _ => T
  | _, [] => T
  | _ :: Σc', _ =>
    let r := passu Σ T todo in
    if #|r.1| =? #|T| then r.1 else iteru Σc' r.1 r.2
  end.
Definition btabu : mvp_btab :=
  let T0 := mvp_btab_init_ix Σ kn target md in
  let r := passu Σ T0 (mvp_bkeys T0) in
  iteru Σ r.1 r.2.
Context (ik keys : list mvp_key).
Definition cfieldu (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : nested_field_view :=
  match atu T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) keys then mvp_copy_field_m_sh_n2 sb Σ target md ik keys C cmd k kc #|kc| q tc
    else mvp_copy_field_K_n2 sb Σ target md T C cmd k kc #|kc| q tc
  end.
Definition cctoru (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (cfieldu T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).
Definition cbodyu (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (cctoru T C cmd k kc) b.(ind_ctors) |}.
Definition copiesofu (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (cbodyu T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.
Definition copiesu (T : mvp_btab) : list nested_body_view := concat (map (copiesofu T) (mvp_bkeys T)).
End U.
Definition mtu {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_btab * mutual_inductive_body :=
  let sh := mvp_share_ix Σ kn target md in
  let T := btabu sb Σ kn target md in
  let cps := copiesu sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  (T, nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps).
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornWf.ModelNestedBornWf Z C.
Import FX FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.L FX.BX.BF.KE.KM.E.TauSource.
Import FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.TauCorr FX.BX.BF.KE.KM.E.BornTau FX.BX.BF.KE.KM.E.BornHcorr FX.BX.BF.KE.KM.E.BornNp.
Import FX.BX.BF.KE.KM.E.TauGenvNp FX.BX.BF.KE.KM.E.TauCorrNp FX.BX.BF.KE.KM.E.BornCorrR FX.BX.BF.KE.KM.E.BornBlock.
Import BornDen.
#[local] Existing Instance orc_c.
Definition bb (b : bool) : nat := if b then 1 else 0.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_born_pre_env_upa d' kn md' with
  | Some X =>
    let md := mvp_np_md X in
    let tg := mvp_target_name d' kn in
    let B := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md in
    let T0 := bsh_T B in let mt := bsh_mt B in
    let ftx := ftf0 d' kn tg md in
    let ft2x := ft2f0 (orc := orc_c) d' kn tg md in
    let U := mtu (orc := orc_c) (ft := ftx) (ft2 := ft2x) true d' kn tg md in
    let T := U.1 in let mt' := U.2 in
    let Lv := Lff0 d' kn md' md T0 in
    let ue := Some Lv in
    let univs : ContextSet.t := (Lv, UnivConstraintSet.empty) in
    let R := mvp_brank d' tg #|md.(ind_bodies)| mt T in
    let rdf := fun k q tc => mvp_born_red_b2 (orc := orc_c) (ft := ftx) (ft2 := ft2x) d' tg true k q tc in
    let xo := fun _ : mvp_key => born_xos (orc := orc_c) true ue d' in
    let no := fun _ : mvp_key => mvp_nokdb (ft := ftx) d' tg md in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      let rk (n : nat) := mvp_brk R (nth n (mvp_bkeys T) dk) in
      let ra := born_rdalt tg T xo no rdf in
      Some ([#|T0|; #|T|; bb (mt' == mt);
             bb (forallb2 (fun k k' : mvp_key => (k.1.1 == k'.1.1) && (k.1.2 == k'.1.2)) (mvp_bkeys T0) (mvp_bkeys T));
             bb (forallb2 (fun k k' : mvp_key => k == k') (mvp_bkeys T0) (mvp_bkeys T));
             bb (born_kfactsb univs d' kn T);
             bb (born_kargsb_ar (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn X Lv T);
             bb (mvp_brank_okb d' tg #|md.(ind_bodies)| mt T R)],
       map (fun p : mvp_key * mvp_key => bb (p.1 == p.2)) (combine (mvp_bkeys T0) (mvp_bkeys T)),
       map (fun i => match born_kopt T i with Some k => bb (born_key_okb tg mt d' md T xo no rdf ra dk (fun k => rk (proj1_sig k)) k) | None => 9 end) (seq 0 #|mvp_bkeys T|))
    end
  | _ => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
