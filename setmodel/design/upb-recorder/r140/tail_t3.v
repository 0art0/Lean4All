From MetaRocq.SetModel Require Import SetTheory ModelNestedBornHcorr NestedMvpBornNoInner NestedMvpOrigIxChecks NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedSourceTransfer NestedMvpTarget ModelNestedFieldOkG.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpCompile.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornHcorr.ModelNestedBornHcorr Z C.
Definition diag_fields (d' : global_declarations) (kn tg : kername) (md2 : mutual_inductive_body) (ik : list mvp_key) (bi ci : nat) (T : list context_decl) : list (nat * nat * nat * nat * bool * bool * nat * nat * bool) :=
  let fo := mvp_first_occ_ix d' kn T in
  let fix go q T := match T with
    | [] => []
    | d :: T' =>
      let here := match mvp_occurrence_k_ix d' kn tg md2 ik fo q d.(decl_type), d.(decl_type) with
        | Some _, tInd ind _ args =>
          flat_map (fun a => match mvp_inner_view_ix d' kn q a with
             | Some (n, t) => [(bi, ci, q, n, mvp_inner_occ_ixn d' kn t, eqb t a,
                 (match t with tInd ind' _ args' => #|filter (fun a' => isSome (mvp_inner_view_ix d' kn (n+q) a')) (firstn (mvp_ind_npars d' ind' args') args')|
                   | _ => 100 end),
                 (match t with tInd ind' _ args' => #|skipn (mvp_ind_npars d' ind' args') args'| | _ => 100 end),
                 isSome (mvp_occ_k_ix d' kn tg md2 ik fo (n+q) t))]
             | None => [] end) (firstn (mvp_ind_npars d' ind args) args)
        | _, _ => [] end in
      here ++ go (S q) T' end in go 0 T.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let ik := mvp_inner_keys_ix d' kn tg md2 in
    Some (mvp_fields_okb_g (mvp_iocc_ix d' kn) kn tg md2,
          concat (mapi (fun bi bd => concat (mapi (fun ci c => diag_fields d' kn tg md2 ik bi ci (List.rev c.(cstr_args))) bd.(ind_ctors))) md2.(ind_bodies)))
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 el_rest_b in ck r.1 el_kn (mvp_kk_ren r.2 el_kn md_t)).
End P.
