From MetaRocq.SetModel Require Import SetTheory ModelNestedBornHcorr NestedMvpBornNoInner NestedMvpOrigIxChecks NestedMvpBornTwinsIx.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedSourceTransfer NestedMvpTarget ModelNestedFieldOkG.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpCompile.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornHcorr.ModelNestedBornHcorr Z C.
Definition dcode (Σ : global_declarations) kn target md ik (keys : list mvp_key) (g q : nat) (oc : list nat) (kc : list nested_binder) (a : term) : nat :=
  let CAP := mvp_occ_captures Σ in
        match mvp_inner_view_ix Σ kn q a with
        | None => 0
        | Some (n, t') =>
          if n =? 0 then if t' == a then
          match a with
          | tInd ind1 u1 args1 =>
            match mvp_occ_k_ix Σ kn target md ik g q a with
            | Some (ind', k') =>
              if ind' == ind1 then
              if k' == (ind1.(inductive_mind), u1, map (mvp_arg_k_ix Σ kn target md ik g q (CAP q a)) (firstn (mvp_ind_npars Σ ind1 args1) args1)) then
              if mvp_inner_occ_ixn Σ kn a || (#|skipn (mvp_ind_npars Σ ind1 args1) args1| =? 0) then
              if map (fun i => nth_error (map nb_type kc) (#|oc| - 1 - mvp_cap_index oc i)) (List.rev (CAP q a))
                 == map Some (map nb_type (mvp_key_caps_k_ix Σ kn target md ik k')) then
              if existsb (fun k => k == k') keys then
              if mvp_base_in Σ ik k' =? mvp_base_in Σ keys k' then
                if mvp_d1r Σ kn target md ik keys g q (CAP q a) (mvp_key_caps_k_ix Σ kn target md ik k') a then 0 else 11
              else 10 else 9 else 8 else 7 else 6 else 5
            | None => 4
            end
          | _ => 3
          end else 2 else
          if n =? 1 then
          match a with
          | tLambda _ _ _ A _ t0 =>
            if t' == t0 then if closedn 0 (nested_map_names (mvp_rename kn target) A) then
            match t0 with
            | tInd ind1 u1 args1 =>
              match mvp_occ_k_ix Σ kn target md ik g (S q) (tInd ind1 u1 args1) with
              | Some (ind', k') =>
                if ind' == ind1 then
                if k' == (ind1.(inductive_mind), u1, map (mvp_arg_k_ix Σ kn target md ik g (S q) (CAP (S q) (tInd ind1 u1 args1))) (firstn (mvp_ind_npars Σ ind1 args1) args1)) then
                if mvp_inner_occ_ixn Σ kn (tInd ind1 u1 args1) then 27 else
                if #|skipn (mvp_ind_npars Σ ind1 args1) args1| =? 0 then
                if map (fun i => if i =? 0 then Some (nested_map_names (mvp_rename kn target) A)
                                 else nth_error (map nb_type kc) (#|oc| - 1 - mvp_cap_index oc (i - 1))) (List.rev (CAP (S q) (tInd ind1 u1 args1)))
                   == map Some (map nb_type (mvp_key_caps_k_ix Σ kn target md ik k')) then
                if existsb (fun k => k == k') keys then
                if mvp_base_in Σ ik k' =? mvp_base_in Σ keys k' then
                  if mvp_d1r Σ kn target md ik keys g (S q) (CAP (S q) (tInd ind1 u1 args1)) (mvp_key_caps_k_ix Σ kn target md ik k') t0 then 0 else 31
                else 30 else 29 else 28 else 26 else 25 else 24
              | None => 23
              end
            | _ => 22
            end else 21 else 20
          | _ => 19
          end else 100 + n
        end.
Definition diag (d' : global_declarations) kn tg md2 ik (bi ci : nat) (T : list context_decl) : list (nat * nat * nat * nat * nat) :=
  let keys := mvp_keys_k_ix d' kn tg md2 ik in
  let fo := mvp_first_occ_ix d' kn T in
  let fix go q T := match T with
    | [] => []
    | d :: T' =>
      let here := match mvp_occurrence_k_ix d' kn tg md2 ik fo q d.(decl_type), d.(decl_type) with
        | Some (_, k), tInd ind _ args =>
          let oc := mvp_occ_captures d' q d.(decl_type) in
          let kc := mvp_key_caps_k_ix d' kn tg md2 ik k in
          flat_map (fun pa => let c := dcode d' kn tg md2 ik keys fo q oc kc pa.2 in if c =? 0 then [] else [(bi, ci, q, pa.1, c)])
            (combine (seq 0 #|args|) (firstn (mvp_ind_npars d' ind args) args))
        | _, _ => [] end in
      here ++ go (S q) T' end in go 0 T.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let ik := mvp_inner_keys_ix d' kn tg md2 in
    Some (concat (mapi (fun bi bd => concat (mapi (fun ci c => diag d' kn tg md2 ik bi ci (List.rev c.(cstr_args))) bd.(ind_ctors))) md2.(ind_bodies)))
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 el_rest_b in ck r.1 el_kn (mvp_kk_ren r.2 el_kn md_t)).
End P.
