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
From MetaRocq.SetModel Require Import NestedMvpConv.
Require Import TypingAcceptanceDefs.
#[local] Existing Instance config.prop_checker_flags.

Definition b2n (x : bool) : nat := if x then 1 else 0.

Section D.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Variables (D : global_declarations) (tg : kername) (md : mutual_inductive_body) (b : mvp_bshared).

Definition dglob : list bool :=
  [mvp_source_okb md; mvp_block_okb md; mvp_indexed_capb D kn tg md;
   mvp_orig_orderb D kn tg md; mvp_copy_sorts_okb D kn tg md;
   mvp_caps_closedb D kn tg md; mvp_caps_okb D kn tg md; mvp_deps_gokb true D kn tg md;
   mvp_born_oldkeyb D kn tg md b.(bsh_T); mvp_born_cps0b md b.(bsh_cps)].

Definition dctor k cmd bc c : list nat :=
  let sb := true in let T := b.(bsh_T) in
  let A := List.rev c.(cstr_args) in
  let kc := mvp_bcaps T k in
  let bat := mvp_bixk_at_n2 sb D tg md T k.1.1 cmd k kc A in
  let fb := mvp_born_fb_n3 sb D tg md T k.1.1 cmd k kc A in
  let fxt := mvp_red_sw_b2 D tg sb in
  let fxs := mvp_src_sw_b2 D tg sb in
  let lic := mvp_lic_p (mvp_copy_cvy10 D) D in
  let lsc := mvp_lsc_p (mvp_copy_cvy10 D) D in
  let gs := mvp_slead tg mvp_ssw k 0 A in
  let gn := mvp_born_first_n2 k bat fxt fxs 0 A in
  let g := Nat.min gs gn in
  map (fun x => 1 - b2n x)
  [mvp_pi_capb_n2_l mvp_cap_sort_okb_u k.1.1 cmd k kc 0
    (mvp_copy_sorts_sh_n2 sb D tg k.1.1 cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))));
   ((Nat.min gs gn =? Nat.min gs (mvp_born_first_g bat 0 A)) || mvp_born_leadb_n2 lic lsc tg k.1.1 cmd k A bat fxt fxs bc c);
   alli (fun i d => negb (no_ind_occ k.1.1 d.(decl_type)) || isSome (fb i d.(decl_type)) ||
     mvp_fix_n2b sb D tg g i (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2]) 0 A;
   mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g A)) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc);
   alli (fun i d => mvp_fix_leqb sb D tg (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2]) 0 A].

Fixpoint addl (l1 l2 : list nat) : list nat :=
  match l1, l2 with x :: r1, y :: r2 => (x + y) :: addl r1 r2 | [], l | l, [] => l end.

Definition dkey k cmd : list nat :=
  let T := b.(bsh_T) in
  map (fun x => 1 - b2n x)
  [mvp_icontainer cmd; (ind_npars cmd =? #|k.2|);
   (mvp_container_capb_atl_n3 true D tg md T None k cmd b.(bsh_mt) (mvp_bcaps T k) ||
    mvp_order_gb (mvp_lsc_p (mvp_copy_cvy10 D) D) None D tg k.1.1 k cmd);
   (negb (existsb (fun k0 => k == k0) b.(bsh_sh).(msh_keys)) ||
    (mvp_base_in D b.(bsh_sh).(msh_keys) k =? mvp_base_in D (mvp_bkeys T) k));
   mvp_copy_orderb D k.1.1 cmd] ++
  fold_left (fun acc bc => fold_left (fun acc c => addl acc (dctor k cmd bc c)) bc.(ind_ctors) acc) cmd.(ind_bodies) [0;0;0;0;0].

Definition dkeys : list (list nat) :=
  map (fun k => match mvp_container D k with Some cmd => dkey k cmd | None => [] end) (mvp_bkeys b.(bsh_T)).

Definition cfail (f : one_inductive_body -> constructor_body -> bool) (cmd : mutual_inductive_body) : list (nat * nat) :=
  concat (mapi (fun bi bc => concat (mapi (fun ci c => if f bc c then [] else [(bi, ci)]) bc.(ind_ctors))) cmd.(ind_bodies)).

Definition leqfail (k : (kername × Instance.t) × list term) (cmd : mutual_inductive_body) (c : constructor_body) : list nat :=
  let A := List.rev c.(cstr_args) in
  concat (mapi (fun i d => if mvp_fix_leqb true D tg (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2] then [] else [i]) A).

Definition dkey2 (n : nat) (k : (kername × Instance.t) × list term) (cmd : mutual_inductive_body) : list (nat * list nat) :=
  let l1 := if mvp_icontainer cmd then [] else [(1000, [])] in
  let l2 := map (fun p => (2000 + 10 * p.1 + p.2, [])) (cfail (fun bc c => NestedMvpTarget.mvp_copy_late_fieldsb D k.1.1 cmd false 0 (List.rev c.(cstr_args))) cmd) in
  let l3 := map (fun p => (3000 + 10 * p.1 + p.2, [])) (cfail (fun bc c => NestedMvpTarget.mvp_copy_pi_domsb D k.1.1 cmd 0 (List.rev c.(cstr_args))) cmd) in
  let l4 := concat (mapi (fun bi bc => concat (mapi (fun ci c => match leqfail k cmd c with [] => [] | l => [(4000 + 10 * bi + ci, l)] end) bc.(ind_ctors))) cmd.(ind_bodies)) in
  l1 ++ l2 ++ l3 ++ l4.

Definition dall : list bool * list (nat * list (nat * list nat)) :=
  ([mvp_late_okb_d mvp_dx (mvp_late_cve mvp_ex D kn md) D kn tg md;
    mvp_orig_lead_dvb mvp_dx (mvp_late_cve mvp_ex D kn md) (mvp_gate_cv D kn md) D kn tg md;
    mvp_containers_orderb D kn tg md],
   filter (fun p => match p.2 with [] => false | _ => true end)
     (mapi (fun n k => (n, match mvp_container D k with Some cmd => dkey2 n k cmd | None => [] end)) (mvp_bkeys b.(bsh_T)))).
End D.

Definition dall_of (P : option PT) :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') => Some (@dall (orcu uo) ft ft2 d' tg md2 b)
  | None => None
  end.

Time Eval vm_compute in dall_of (prep_at (orcu uo) typing_d' typing_md').
