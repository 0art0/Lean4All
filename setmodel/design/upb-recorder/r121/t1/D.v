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
Definition orc_all : mvp_orc := {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
Definition orc_f : mvp_orc := mvp_orc_fas orc_all.
Definition kn := el_kn.
Definition rest := el_rest_b.
Definition md := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.
Definition cs := mvp_k_conts ((kn, InductiveDecl md) :: rest).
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
Definition lets (md : mutual_inductive_body) (nm : string) :=
  flat_map (fun b => flat_map (fun c => if c.(cstr_name) == nm then
     [(b.(ind_name), #|c.(cstr_args)|, map (fun d => d.1) (filter (fun d => isSome d.2.(decl_body)) (combine (seq 0 #|c.(cstr_args)|) (List.rev c.(cstr_args)))))] else []) b.(ind_ctors)) md.(ind_bodies).
Definition blocks (d : global_declarations) := flat_map (fun d => match d.2 with InductiveDecl m => [(d.1, m)] | _ => [] end) d.
Definition allets d nm := flat_map (fun m => map (fun x => (m.1, x)) (lets m.2 nm)) (blocks d).
Definition mk0 := mvp_mutualize_kk cs rest.
Time Eval vm_compute in (allets rest "conv_iota_irrel", allets mk0.1 "conv_iota_irrel", lets (mvp_kk_ren mk0.2 kn md) "conv_iota_irrel",
  match mvp_born_pre_env mk0.1 kn (mvp_kk_ren mk0.2 kn md) with Some md2 => lets md2 "conv_iota_irrel" | None => [] end).
