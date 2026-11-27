From MetaRocq.SetModel Require Import SetTheory ModelNestedBornHcorr NestedMvpBornNoInner NestedMvpOrigIxChecks NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedSourceTransfer NestedMvpTarget.
(* run 140 T1: the born hcorr side checks: no inner view in key arguments,
   source fields src_occb, and the table/caps checks of the step. *)
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornHcorr.ModelNestedBornHcorr Z C.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let ftx := ftf0 d' kn tg md2 in
    let b := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md2 in
    let ik := mvp_inner_keys_ix d' kn tg md2 in
    Some (mvp_noinner_ix d' kn tg md2 ik,
          forallb (fun bd => forallb (fun c => forallb (fun d => src_occb kn tg #|md2.(ind_bodies)| d.(decl_type)) c.(cstr_args)) bd.(ind_ctors)) md2.(ind_bodies),
          mvp_caps_ok_ix d' kn tg md2 ik,
          mvp_caps_closed_ix d' kn tg md2 ik,
          mvp_born_oldkeyb_ix (orc := orc_c) d' kn tg md2 b.(bsh_T),
          (mvp_fields_okb d' kn tg md2, mvp_bounded_okb kn md2, mvp_indices_okb kn tg md2, mvp_params_noocb kn tg md2, mvp_source_okb md2))
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 el_rest_b in ck r.1 el_kn (mvp_kk_ren r.2 el_kn md_t)).
End P.
