From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElabTests NestedMvpInfer NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNonUniformCheck2Sound NestedMvpNpOnInd NestedMvpNpIndSortsB ModelNestedGenv ModelNestedTauNpCompileB ModelNestedTauCorrNp.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
Fixpoint find_cs (l : global_declarations) : option ((kername × mutual_inductive_body) × global_declarations) :=
  match l with
  | [] => None
  | (k, InductiveDecl m) :: l' => if k.2 == "convSpec0" then Some (k, m, l') else find_cs l'
  | _ :: l' => find_cs l'
  end.
Definition cs := find_cs el_rest_b.
Definition env0 (D : global_declarations) : global_env :=
  {| universes := typing_environment.(universes); declarations := D; retroknowledge := typing_environment.(retroknowledge) |}.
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
  | tCase ci p c brs =>
    P ci.(ci_ind).(inductive_mind) && forallb (wfmi P) p.(pparams) && wfmi P c &&
    forallb (fun br => wfmi P br.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && wfmi P c
  | tFix mfix _ => forallb (fun d => wfmi P d.(dtype) && wfmi P d.(dbody)) mfix
  | tUp _ _ A => wfmi P A
  | tUpA T _ f => wfmi P T && wfmi P f
  | _ => true
  end.

Definition r_f := match cs with Some (k, m, D) =>
  let tg := mvp_target_name D k in
  let P := fun c => negb (k == c) in
  (mvp_np_okb m, mvp_np_noocb k tg m,
   forallb (fun b => forallb (fun c => forallb (fun d => wfmi P d.(decl_type)) (List.rev c.(cstr_args)) && forallb (wfmi P) c.(cstr_indices)) b.(ind_ctors)) (mvp_np_md m).(ind_bodies))
  | None => (false, false, false) end.
Time Eval vm_compute in r_f.
