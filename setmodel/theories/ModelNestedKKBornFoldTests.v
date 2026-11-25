(* Distributed under the terms of the MIT license. *)
(** * Run 123 tests: the born fold and the check of its replaced steps on
    the toy environments.

    [mvp_kkb_born_okb] (ModelNestedKKBornFold.v) is the decidable part of a
    replaced step of the born fold: the pre-environment pass succeeds, the
    parameters are assumptions, the originals pass the recursive-argument
    test and the final born acceptance [mvp_born_okb_final] holds on the
    emitted block.  Here it is evaluated with ONE oracle (the block is built
    and checked under [mvp_orc_none]) and with the per-step table functions
    of the acceptance test of [typing] (tests-long/TypingAcceptance.v):

    - on the top block of the nine born test environments of runs 56 .. 85
      it holds on seven; it refuses the non-uniform test with two distinct
      keys ([r84_E2]) and [r57_w3_name], as the earlier acceptances do;
    - on the toys with a replaced container (Rose over Box under Tree, Rose
      over list under a tree) the fold [mvp_mutualize_kkb] has the names and
      the renaming of the plain fold [mvp_mutualize_kk], the replaced step
      is accepted, the emitted block is the old compile there, and the top
      block is accepted over the folded environment.

    These are evaluations of the decidable checks only: the two certificate
    fields of [mvp_kkb_cert] (the body check and the model of the replaced
    block) are not tested here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn ModelNestedBornTests NestedMvpBornIx
  ModelNestedBornIxTests NestedMvpBornIxK ModelNestedBornIxKTests NestedMvpMutualizeTests NestedMvpMutualizeKTests.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeKK
  NestedMvpNormGen NestedMvpNormGen4 NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornChecks NestedMvpEnvLevels
  SupportedNestedSpec ModelNestedGenv NestedMvpBornKb NestedMvpNormGenWl NestedMvpNormGenCopy NestedMvpBornLp NestedMvpBornFinal NestedMvpBornFinalStep ModelNestedKKBornFold.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[local] Instance t123_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergyaf_on config.prop_checker_flags.
#[local] Instance t123_ft : mvp_ftab := mvp_ft_nil.
Definition t123_ftf (d' : global_declarations) (kn0 tg : kername) (md2 : mutual_inductive_body) : mvp_ftab :=
  mvp_ngen_copy_ft_wln_ks_k true true mvp_wl_default (mvp_env_consts d') d' kn0 tg md2.
Definition t123_ft2f (o0 : mvp_orc) (d' : global_declarations) (kn0 tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ngen_copy_ft2nfr4_ks_k (orc := o0) (ft := t123_ftf d' kn0 tg md2) true 8 true mvp_wl_default (mvp_env_consts d') d' kn0 tg md2.
Definition t123_Lff (d' : global_declarations) (kn0 : kername) (md' md2 : mutual_inductive_body) (T : mvp_btab) : LevelSet.t :=
  mvp_tab_levels_e d' md' md2 T.
Definition t123_envs : list (global_declarations * mutual_inductive_body) :=
  [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block);
   (nmc_list_env, nmc_listtree_block); (r84_E, r84_tree); (r84_E2, r84_tree2)]
  ++ map (fun W => (r57_E, r57_tree W)) [r57_w2_name; r57_w4_name; r57_w3_name].

Definition t123_top (o : mvp_orc) (x : global_declarations * mutual_inductive_body) : bool :=
  mvp_kkb_born_okb o (orc := o) true t123_ftf (t123_ft2f o) t123_Lff x.1 nm_source x.2.

Example t123_born_okb_small :
  map (t123_top NestedMvpInfer.mvp_orc_none) t123_envs = [true; true; true; true; true; false; true; true; false].
Proof. vm_compute. reflexivity. Qed.

Section Fold.
Context (o : mvp_orc).
Definition t123_mkb cs decls := mvp_mutualize_kkb (orc := o) true t123_ftf (t123_ft2f o) cs decls.
Definition t123_sz (d : kername * global_decl) := match d.2 with InductiveDecl m => #|m.(ind_bodies)| | _ => 0 end.
Fixpoint t123_steps (cs : list kername) (decls : global_declarations) : list (ident * bool * bool) :=
  match decls with
  | [] => []
  | (kn, InductiveDecl md) :: rest =>
    let r := t123_mkb cs rest in
    let md' := mvp_kk_ren r.2 kn md in
    (if mvp_k_replb cs kn md then
       [(kn.2, mvp_kkb_born_okb o (orc := o) true t123_ftf (t123_ft2f o) t123_Lff r.1 kn md',
         mvp_kkb_block (orc := o) true t123_ftf (t123_ft2f o) r.1 kn md' == mvp_compile r.1 kn (mvp_target_name r.1 kn) md')]
     else []) ++ t123_steps cs rest
  | _ :: rest => t123_steps cs rest
  end.
Definition t123_fold (decls : global_declarations) :=
  let cs := mvp_k_conts decls in
  let rest := tl decls in
  let r := t123_mkb cs rest in
  let r0 := mvp_mutualize_kk cs rest in
  (#|rest|, map t123_sz r.1, map fst r.1 == map fst r0.1, r.2 == r0.2,
   t123_steps cs rest,
   match decls with
   | (kn, InductiveDecl md) :: _ =>
     let md' := mvp_kk_ren r.2 kn md in
     (mvp_k_replb cs kn md, mvp_kkb_born_okb o (orc := o) true t123_ftf (t123_ft2f o) t123_Lff r.1 kn md')
   | _ => (false, false) end).
End Fold.

(** [(declarations below the top, sizes of the folded blocks, same names as
    the plain fold, same renaming, replaced steps (name, accepted, block =
    old compile), (top replaced, top accepted))]. *)
Example t123_fold_rb :
  t123_fold NestedMvpInfer.mvp_orc_none r74_rb_env = (2, [1; 2; 1], true, true, [("SourceRose", true, true)], (false, true)).
Proof. vm_compute. reflexivity. Qed.
Example t123_fold_rl :
  t123_fold NestedMvpInfer.mvp_orc_none r74_rl_env = (2, [1; 2; 1], true, true, [("RoseL", true, true)], (false, true)).
Proof. vm_compute. reflexivity. Qed.
Example t123_fold_lt :
  t123_fold NestedMvpInfer.mvp_orc_none r74_lt_env = (1, [1], true, true, [], (false, true)).
Proof. vm_compute. reflexivity. Qed.
