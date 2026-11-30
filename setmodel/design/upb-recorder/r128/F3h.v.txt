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
From MetaRocq.SetModel Require Import NestedMvpConv NestedMvpBornStripC.
Require Import TypingAcceptanceDefs Cert417.
#[local] Existing Instance config.prop_checker_flags.

Definition b2n (x : bool) : nat := if x then 1 else 0.

Section D.

Section D.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Variables (D : global_declarations) (tg : kername) (md : mutual_inductive_body) (b : mvp_bshared).

Definition lv (s : sort) : list (Level.t * nat) := match s with sType u => LevelExprSet.elements (Universe.t_set u) | _ => [] end.
Fixpoint spine (t : term) : list (list (Level.t * nat) * list (Level.t * nat) * bool) :=
  match t with tUp a b A => (lv a, lv b, mvp_upb a b) :: spine A | _ => [] end.
Definition kind_n (k : mvp_field_kind) : nat := match k with mk_rec _ _ => 0 | mk_pi _ _ _ _ _ _ => 1 | mk_fixed => 2 end.

(* F3: per failing field: (i, kind, [occ; up_src some; chain; hit; eq; upb], σ, s, raw type) *)
Definition f3c (k : mvp_key) cmd (c : constructor_body) :=
  let A := List.rev c.(cstr_args) in
  concat (mapi (fun i d =>
    let t := subst (List.rev k.2) i d.(decl_type)@[k.1.2] in let s := d.(decl_sort)@[k.1.2] in
    if mvp_fix_leqb true D tg t s then [] else
    let r := mvp_ored_b2 D tg t in
    let σ := mvp_osrc_b2 D tg t s in
    [(i, kind_n (mvp_classify k.1.1 (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) i d.(decl_type)),
      [mvp_up_occ tg r; isSome (mvp_up_src r); (match mvp_up_src r with Some _ => mvp_up_chainb r s | None => true end);
       isSome (mvp_hit_b2 D tg t); σ == s; mvp_upb σ s],
      lv (mvp_src_sw_b2 D tg true t s), lv s, spine r, spine t)]) A).

(* F2: per failing late field: (q, [lowered; check]) *)
Fixpoint f2f C cmd (seen : bool) q (T : context) : list (nat * list bool) :=
  match T with
  | [] => []
  | d :: T =>
    (if negb (no_ind_occ C d.(decl_type)) || negb seen || mvp_copy_late_fieldb D cmd q d then []
     else [(q, [lift0 q (mvp_lower q d.(decl_type)) == d.(decl_type);
                mvp_check (lookup_global D) mvp_mono_inst cmd.(ind_params) (mvp_lower q d.(decl_type)) (tSort d.(decl_sort))])])
    ++ f2f C cmd (seen || negb (no_ind_occ C d.(decl_type))) (S q) T
  end.

Definition fkey (n : nat) (k : mvp_key) cmd :=
  concat (mapi (fun bi bc => concat (mapi (fun ci c =>
    let l2 : list (nat * list bool) := [] in
    let l3 := f3c k cmd c in
    match l2, l3 with [], [] => [] | _, _ => [(n, k.1.1, bi, ci, l2, l3)] end) bc.(ind_ctors))) cmd.(ind_bodies)).

Definition fall :=
  concat (mapi (fun n k => match mvp_container D k with Some cmd => fkey n k cmd | None => [] end) (mvp_bkeys b.(bsh_T))).
End D.

Definition fall_of (P : option PT) :=
  match P with
  | Some (d', tg, md2, ft, ft2, b, md') => Some (@fall (orcu uo4) ft ft2 d' tg b)
  | None => None
  end.

Set Printing Depth 400.
Time Eval vm_compute in fall_of (prep_at (orcu uo4) typing_d' typing_md').
