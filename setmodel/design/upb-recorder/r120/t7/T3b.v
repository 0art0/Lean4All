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
Definition test (nm : string) :=
  match get nm with
  | Some (T, B, sT) =>
    let sB := match mvp_infer_app lk mvp_poly_inst [] B with Some (tSort s) => s | _ => sT end in
    let r := mvp_c6red lk T B in
    (string_of_sort sT, string_of_sort sB,
     (mvp_cv_d9 lk mvp_poly_inst el_rest_b [] sB T B, mvp_cv_upnd lk mvp_poly_inst [] sB T B,
      mvp_cv_d6 lk mvp_poly_inst el_rest_b [] sB T B),
     sot r,
     match r with Some T' => (mvp_cv_upn lk mvp_poly_inst [] sB T' B, mvp_cv_d9 lk mvp_poly_inst el_rest_b [] sB T' B) | None => (false, false) end)
  | None => ("-", "-", (false, false, false), "-", (false, false))
  end.
Time Eval vm_compute in (test "All_def_type_c", test "All_def_body_c").
