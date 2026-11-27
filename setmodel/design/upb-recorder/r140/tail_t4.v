From MetaRocq.SetModel Require Import SetTheory ModelNestedBornHcorr NestedMvpBornNoInner NestedMvpOrigIxChecks NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedSourceTransfer NestedMvpTarget ModelNestedFieldOkG.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpCompile.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornHcorr.ModelNestedBornHcorr Z C.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let ik := mvp_inner_keys_ix d' kn tg md2 in
    Some (mvp_innerd1_ix d' kn tg md2 ik)
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 el_rest_b in ck r.1 el_kn (mvp_kk_ren r.2 el_kn md_t)).
End P.
