From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpElabTests NestedMvpInfer NestedMvpNonUniform NestedMvpNonUniformCheck NestedMvpNonUniformCheck2.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
Definition orc_all : mvp_orc := {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
Definition orc_f : mvp_orc := mvp_orc_fas orc_all.
Fixpoint find_cs (l : global_declarations) : option ((kername × mutual_inductive_body) × global_declarations) :=
  match l with
  | [] => None
  | (k, InductiveDecl m) :: l' => if k.2 == "convSpec0" then Some (k, m, l') else find_cs l'
  | _ :: l' => find_cs l'
  end.
Definition cs := find_cs el_rest_b.
Definition r_found := match cs with Some _ => true | None => false end.
Time Eval vm_compute in r_found.
Definition r_np_okb := match cs with Some (_, m, _) => mvp_np_okb m | None => false end.
Time Eval vm_compute in r_np_okb.
Definition r_checkb2 := match cs with Some (k, m, D) => @mvp_np_checkb2 orc_f D k m | None => false end.
Time Eval vm_compute in r_checkb2.
Definition r_checkb1 := match cs with Some (k, m, D) => @mvp_np_checkb orc_f D k m | None => false end.
Time Eval vm_compute in r_checkb1.
