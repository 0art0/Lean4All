From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpCompile NestedMvpTarget NestedMvpIContainer
  NestedMvpBornNu NestedMvpBornChecksN3 NestedMvpBornLp NestedMvpBornL11 NestedMvpLateG NestedMvpCvLead
  NestedMvpBornLeadN2 NestedMvpFixN2 NestedMvpFixLeq NestedMvpBornN2Bridge NestedMvpBornCtorAsm
  NestedMvpBornOrigBx NestedMvpBornTyckAll NestedMvpBornBodiesFinal NestedMvpBornFinalStepU NestedMvpShare NestedMvpBornBeta2 NestedMvpBornIxW NestedMvpBornLeadGx2 NestedMvpBornChecks NestedMvpBornFinal NestedMvpBornL12.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpConv NestedMvpConvD NestedMvpInferP ModelNestedGenv NestedMvpNormGen NestedMvpConvRup3 NestedMvpBornGxS.
Require Import TypingAcceptanceDefs Cert417.
#[local] Existing Instance config.prop_checker_flags.



Definition EX : list (sort * sort) := [
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.643", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)])
].
Definition uo5 s s' := if uo4 s s' then true else mem2 EX s s'.
Definition b2n (x : bool) : nat := if x then 1 else 0.
Section D.
Context {orc : mvp_orc}.
Variables (D : global_declarations) (tg : kername) (md : mutual_inductive_body).
Let cv := mvp_late_cve mvp_ex D kn md.
Let cv3 := mvp_cv_or cv (mvp_cv_d11 (mvp_ext_lookup D kn md) mvp_poly_inst D).
Fixpoint lf (Γg : context) g q (T : context) : list (nat * list nat) :=
  match T with
  | [] => []
  | d :: T =>
    (if (q <? g) || isSome (mvp_occurrence D kn tg md g q d.(decl_type)) || mvp_late_fieldb_d mvp_dx cv D kn md Γg g q d then []
     else [(q, [b2n (mvp_late_fieldb_d mvp_dx cv3 D kn md Γg g q d);
                b2n (mvp_late_field1_cvb cv3 D kn md Γg g q d);
                b2n (match mvp_infer_cvp (mvp_ext_lookup D kn md) mvp_poly_inst cv3 Γg (mvp_lower (q - g) d.(decl_type)) with Some TS => TS == tSort d.(decl_sort) | None => false end)])])
    ++ lf Γg g (S q) T
  end.
Definition f1 :=
  concat (mapi (fun bi b => concat (mapi (fun ci c =>
    let T := List.rev c.(cstr_args) in let g := mvp_first_occ D kn T in
    let Γg := md.(ind_params) ,,, List.rev (firstn g T) in
    map (fun p => (bi, ci, p)) (lf Γg g 0 T)) b.(ind_ctors))) md.(ind_bodies)).
Definition f2 := [b2n (mvp_late_okb_d mvp_dx cv D kn tg md); b2n (mvp_late_okb_d mvp_dx cv3 D kn tg md);
  b2n (mvp_orig_lead_dvb mvp_dx cv (mvp_gate_cv D kn md) D kn tg md)].
End D.

Definition f1_of :=
  let tg := mvp_target_name typing_d' kn in
  match mvp_born_pre_env typing_d' kn typing_md' with
  | Some md2 => Some (@f1 (orcu uo5) typing_d' tg md2, @f2 (orcu uo5) typing_d' tg md2)
  | None => None end.

Time Eval vm_compute in f1_of.
