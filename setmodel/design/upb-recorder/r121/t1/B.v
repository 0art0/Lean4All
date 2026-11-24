From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpElabTests NestedMvpReannot NestedMvpInfer NestedMvpConv NestedMvpConvD NestedMvpConvUpN NestedMvpConvCert NestedMvpConvRup NestedMvpConvRup2 NestedMvpNorm NestedMvpNorm2 NestedMvpNormGen4.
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
Section D10.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

(** The delta steps that align the inferred type [T] with the expected [B]. *)
Fixpoint mvp_dl_cert (T B : term) {struct T} : mvp_nc2 :=
  match T with
  | tInd _ _ args =>
    match B with
    | tInd _ _ args' =>
      (fix go (n : nat) (l l' : list term) {struct l} : mvp_nc2 :=
         match l, l' with
         | a :: l, a' :: l' => nc2_seq (nc2_ind n (mvp_dl_cert a a')) (go (S n) l l')
         | _, _ => nc2_old nc_id
         end) 0 args args'
    | _ => nc2_old nc_id
    end
  | tUp _ _ (tConst k u) =>
    if mvp_up_shapeb B T then nc2_old nc_id else
    match mvp_ndelta lk (tConst k u) with
    | Some _ => nc2_up (nc2_old nc_delta)
    | None => nc2_old nc_id
    end
  | tConst _ _ =>
    if T == B then nc2_old nc_id else
    match mvp_ndelta lk T with
    | Some _ => nc2_old nc_delta
    | None => nc2_old nc_id
    end
  | _ => nc2_old nc_id
  end.

(** The lowering after the replay of these steps. *)
Definition mvp_cv_dlu (Γ : context) (s : Sort.t) (T B : term) : bool :=
  match mvp_nred2 lk (mvp_dl_cert T B) T with
  | Some T' => mvp_cv_upn lk oki Γ s T' B
  | None => false
  end.

Definition mvp_cv_dl (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if match mvp_infer_app lk oki Γ T with
     | Some (tSort _) => mvp_cv_dlu Γ s T B
     | _ => false
     end then true else
  match mvp_dbn lk oki Γ T with
  | Some (T1, tSort _) => mvp_cv_dlu Γ s T1 B
  | _ => false
  end.

Definition mvp_cv_d10 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_d9 lk oki decls Γ s T B then true else mvp_cv_dl Γ s T B.

End D10.
Definition test (nm : string) :=
  match get nm with
  | Some (T, B, sT) =>
    let sB := match mvp_infer_app lk mvp_poly_inst [] B with Some (tSort s) => s | _ => sT end in
    (mvp_cv_d9 lk mvp_poly_inst el_rest_b [] sB T B, mvp_cv_d10 lk mvp_poly_inst el_rest_b [] sB T B, mvp_cv_dl lk mvp_poly_inst [] sB T B)
  | None => (false, false, false)
  end.
Time Eval vm_compute in (test "All_def_type_c", test "All_def_body_c").
