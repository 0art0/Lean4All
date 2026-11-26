From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElabTests NestedMvpInfer NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNonUniformCheck2Sound NestedMvpNpOnInd NestedMvpNpIndSortsB.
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
Definition fam (s : sort) := match Sort.to_family s with Sort.fSProp => 0 | Sort.fProp => 1 | Sort.fType => 2 end.
Definition r_basic := match cs with Some (k, m, D) =>
  (mvp_np_okb m, forallb (fun b => match b.(ind_projs) with [] => true | _ => false end) m.(ind_bodies),
   match m.(ind_variance) with None => true | _ => false end, map (fun b => fam b.(ind_sort)) m.(ind_bodies),
   map (fun b => #|b.(ind_ctors)|) m.(ind_bodies), map (fun d => fam d.(decl_sort)) (mvp_np_gs m), #|mvp_np_gs m|)
  | None => (false, false, false, [], [], [], 0) end.
Definition r_wfub := match cs with Some (k, m, D) =>
  mvp_np_wfub (arities_env (env0 D, m.(ind_universes)) k (mvp_np_md m)) (mvp_np_md m) | None => false end.
Definition r_sorts := match cs with Some (k, m, D) => (map (fun d => d.(decl_sort)) (mvp_np_gs m), map (fun b => b.(ind_sort)) m.(ind_bodies)) | None => ([], []) end.
Definition r_leq := match cs with Some (k, m, D) =>
  let φ := global_ext_constraints (env0 D, m.(ind_universes)) in
  let chk := leq0_universe_check φ in
  map (fun s => map (fun b => (Sort.is_propositional s, mvp_sort_leqb chk s b.(ind_sort))) m.(ind_bodies)) (map (fun d => d.(decl_sort)) (mvp_np_gs m))
  | None => [] end.
Definition r_side := match cs with Some (k, m, D) =>
  mvp_np_sideb (global_ext_constraints (env0 D, m.(ind_universes))) m | None => false end.
Time Eval vm_compute in r_side.
