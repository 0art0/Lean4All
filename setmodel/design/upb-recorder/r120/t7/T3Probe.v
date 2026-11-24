From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpElabTests NestedMvpReannot.
From Stdlib Require Import ssrbool.
Import PCUICEnvironment.
Local Open Scope bs_scope.
Definition show (ds : global_declarations) (nm : string) : list string :=
  flat_map (fun d => match d.2 with
    | InductiveDecl md =>
      flat_map (fun b => if b.(ind_name) == nm then
        ("PARAMS " ^ String.concat " ;; " (map (fun d => string_of_term d.(decl_type)) md.(ind_params)))
        :: ("INDICES " ^ String.concat " ;; " (map (fun d => string_of_term d.(decl_type)) b.(ind_indices)))
        :: flat_map (fun c => ("CTOR " ^ c.(cstr_name))
             :: (map (fun d => "  ARG " ^ string_of_term d.(decl_type) ^ " @ " ^ string_of_sort d.(decl_sort)) (List.rev c.(cstr_args)))
             ++ map (fun t => "  IDX " ^ string_of_term t) c.(cstr_indices)) b.(ind_ctors)
        else []) md.(ind_bodies)
    | ConstantDecl cb => if string_of_kername d.1 == nm then
        ["CONST type " ^ string_of_term cb.(cst_type) ^ " body " ^ match cb.(cst_body) with Some b => string_of_term b | None => "-" end] else []
    end) ds.
Definition q := (show el_rest_b "All_def_type_c", show el_rest_b "All_def_body_c",
                 show el_rest_b "MetaRocq.Common.BasicAst.mfixpoint", show el_rest_b "MetaRocq.PCUIC.PCUICAst.mfixpoint").
Time Eval vm_compute in q.
