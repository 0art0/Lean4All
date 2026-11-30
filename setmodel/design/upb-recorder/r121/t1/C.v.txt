From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpElabTests NestedMvpReannot NestedMvpInfer NestedMvpConv NestedMvpConvD NestedMvpConvUpN NestedMvpConvCert NestedMvpConvRup NestedMvpConvRup2 NestedMvpNorm2 NestedMvpNormGen4.
From Stdlib Require Import ssrbool.
Import PCUICEnvironment.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
Definition mk (l : list (Level.t * nat)) : sort :=
  sType (match l with
  | e :: r => fold_left (fun u e => Universe.sup u (Universe.make e)) r (Universe.make e)
  | [] => Universe.of_level Level.lzero end).
Definition bad1 := mk [(Level.level "MetaRocq.Common.BasicAst.643", 0)].
Definition bad2 := mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.Universes.2081", 0)].
Definition orc_all : mvp_orc := {| mvp_upb := fun s s' => negb ((s == bad1) && (s' == bad2)); mvp_tbl := []; mvp_extb := true; NestedMvpInfer.mvp_fasb := false |}.
#[local] Instance o : mvp_orc := mvp_orc_fas orc_all.
Definition lk := lookup_global el_rest_b.
Definition get (nm : string) : option (term * term * Sort.t) :=
  match flat_map (fun d => match d.2 with
    | InductiveDecl md => flat_map (fun b => if b.(ind_name) == nm then
        match b.(ind_ctors) with
        | [_; c] => match List.rev c.(cstr_args), c.(cstr_indices) with
                    | _ :: _ :: m :: _, [tConstruct i _ u (A :: _)] =>
                      [(m.(decl_type), tInd i u [A], m.(decl_sort))]
                    | _, _ => [] end
        | _ => [] end else []) md.(ind_bodies)
    | _ => [] end) el_rest_b with
  | x :: _ => Some x | [] => None end.
Definition sot (o : option term) := match o with Some t => string_of_term t | None => "-" end.
Definition lets (md : mutual_inductive_body) (nm : string) :=
  flat_map (fun b => flat_map (fun c => if c.(cstr_name) == nm then
     [(#|c.(cstr_args)|, map (fun d => (isSome d.2.(decl_body), d.1)) (filter (fun d => isSome d.2.(decl_body) || (26 <=? d.1)) (combine (seq 0 #|c.(cstr_args)|) (List.rev c.(cstr_args)))),
       map (fun d => string_of_term d.(decl_type)) (firstn 2 c.(cstr_args)),
       map (fun d => match d.(decl_body) with Some b => string_of_term b | None => "-" end) (firstn 2 c.(cstr_args)))] else []) b.(ind_ctors)) md.(ind_bodies).
Definition md := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.
Definition allmd := typing_block :: flat_map (fun d => match d.2 with InductiveDecl m => [m] | _ => [] end) el_rest_b.
Time Eval vm_compute in (flat_map (fun m => lets m "conv_iota_irrel") allmd, lets md "conv_iota_irrel", map (fun b => (b.(ind_name), #|b.(ind_ctors)|)) typing_block.(ind_bodies)).
