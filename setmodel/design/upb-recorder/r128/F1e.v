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
From MetaRocq.SetModel Require Import NestedMvpConv NestedMvpInferP ModelNestedGenv NestedMvpNormGen.
Require Import TypingAcceptanceDefs Cert417.
#[local] Existing Instance config.prop_checker_flags.

Definition b2n (x : bool) : nat := if x then 1 else 0.

Section D.


Section D.
Context {orc : mvp_orc}.
Variables (D : global_declarations) (tg : kername) (md : mutual_inductive_body).
Let cv := mvp_late_cve mvp_ex D kn md.

(* per failing late field: (body, ctor, g, q, flags) where flags =
   [lit; low0; low1; cv0; cv1] *)
Fixpoint lf (Γg : context) g q (T : context) : list (nat * list nat) :=
  match T with
  | [] => []
  | d :: T =>
    (if (q <? g) || isSome (mvp_occurrence D kn tg md g q d.(decl_type)) || mvp_late_fieldb_d mvp_dx cv D kn md Γg g q d then []
     else [(q, [b2n (lift0 q (mvp_lower q d.(decl_type)) == d.(decl_type));
                b2n (lift0 (q - g) (mvp_lower (q - g) d.(decl_type)) == d.(decl_type));
                b2n (mvp_late_field0_cvb cv D kn md q d); b2n (mvp_late_field1_cvb cv D kn md Γg g q d)])])
    ++ lf Γg g (S q) T
  end.

Definition f1 :=
  concat (mapi (fun bi b => concat (mapi (fun ci c =>
    let T := List.rev c.(cstr_args) in let g := mvp_first_occ D kn T in
    let Γg := md.(ind_params) ,,, List.rev (firstn g T) in
    concat (mapi (fun q d =>
      if (q <? g) || isSome (mvp_occurrence D kn tg md g q d.(decl_type)) then [] else
      let T' := mvp_lower (q - g) d.(decl_type) in
      [(ci, q, [mvp_late_fieldb_d mvp_dx cv D kn md Γg g q d;
                mvp_lsc_p (mvp_copy_cvy10 D) D Γg T' d.(decl_sort);
                mvp_lsc0 D Γg T' d.(decl_sort);
                isSome (mvp_infer_cvp (lookup_global D) mvp_poly_inst (mvp_copy_cvy10 D) Γg T');
                isSome (mvp_infer_cv (mvp_ext_lookup D kn md) mvp_poly_inst cv Γg T')])]) T)) b.(ind_ctors))) md.(ind_bodies)).
End D.

Definition f1_of :=
  let tg := mvp_target_name typing_d' kn in
  match mvp_born_pre_env typing_d' kn typing_md' with
  | Some md2 => Some (@f1 (orcu uo4) typing_d' tg md2)
  | None => None end.

Time Eval vm_compute in f1_of.
