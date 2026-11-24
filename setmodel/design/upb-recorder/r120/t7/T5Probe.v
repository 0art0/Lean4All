From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpElabTests NestedMvpReannot.
From Stdlib Require Import ssrbool.
Import PCUICEnvironment.
Local Open Scope bs_scope.
Definition nm_of (na : aname) : string := match na.(binder_name) with nNamed s => s | nAnon => "_" end.
Definition showc (md : mutual_inductive_body) (nm : string) : list string :=
  flat_map (fun b => flat_map (fun c => if c.(cstr_name) == nm then
     ("CTOR " ^ b.(ind_name) ^ "." ^ c.(cstr_name) ^ " nargs=" ^ string_of_nat #|c.(cstr_args)|)
     :: mapi (fun i d => "  ARG " ^ string_of_nat i ^ " " ^ nm_of d.(decl_name) ^ (match d.(decl_body) with Some _ => " LET" | None => "" end)) (List.rev c.(cstr_args))
     ++ map (fun t => "  IDX free<1=" ^ string_of_bool (negb (noccur_between 0 1 t)) ^ " free<2=" ^ string_of_bool (negb (noccur_between 0 2 t)) ^ " free<3=" ^ string_of_bool (negb (noccur_between 0 3 t)) ^ " free<4=" ^ string_of_bool (negb (noccur_between 0 4 t))) c.(cstr_indices)
     else []) b.(ind_ctors)) md.(ind_bodies).
Definition q := (showc typing_block "conv_iota_irrel",
  flat_map (fun d => match d.2 with InductiveDecl md => showc md "conv_iota_irrel" | _ => [] end) el_rest0).
Time Eval vm_compute in q.
