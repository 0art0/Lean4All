From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpElabTests NestedMvpReannot NestedMvpInfer NestedMvpInferP NestedMvpConv NestedMvpConvD NestedMvpConvUpN NestedMvpConvCert NestedMvpConvRup NestedMvpConvRup2 NestedMvpNorm2 NestedMvpNormGen4 NestedMvpConvD10 NestedMvpBornLp NestedMvpCvLead NestedMvpILead NestedMvpTarget NestedMvpCompile.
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
Definition findb (nm : string) : list (kername * mutual_inductive_body) :=
  flat_map (fun d => match d.2 with
    | InductiveDecl md => if existsb (fun b => b.(ind_name) == nm) md.(ind_bodies) then [(d.1, md)] else []
    | _ => [] end) el_rest_b.
Definition cv9 := mvp_cv_d9 lk mvp_poly_inst el_rest_b.
Definition cv10 := mvp_cv_d10 lk mvp_poly_inst el_rest_b.
(* instrumented conversion: records nothing, but we can test sub-calls *)
Definition lead cv (nm : string) :=
  match findb nm with
  | (C, cmd) :: _ => Some (mvp_copy_lead_gb (mvp_lic_p cv el_rest_b) C cmd)
  | [] => None end.
(* conclusion-only pieces for the cons constructor *)
Definition concl cv (nm : string) :=
  match findb nm with
  | (C, cmd) :: _ =>
    flat_map (fun bc => map (fun c =>
      let A := List.rev c.(cstr_args) in
      let g := mvp_lead C A in
      let Γ := mvp_lead_ctx C cmd c in
      let ts := map (mvp_lower (#|A| - g)) c.(cstr_indices) in
      (c.(cstr_name), g, #|A|, mvp_lead_fieldsb_g (mvp_lic_p cv el_rest_b) C cmd Γ g 0 A,
       forallb (mvp_lower_okb (#|A| - g)) c.(cstr_indices),
       mvp_lead_cvic cv el_rest_b Γ ts (mvp_index_tele g bc),
       mvp_inst_check_cvpi lk mvp_poly_inst cv Γ ts (mvp_index_tele g bc))) bc.(ind_ctors)) cmd.(ind_bodies)
  | [] => [] end.
Time Eval vm_compute in (lead cv9 "All_def_type_c", lead cv10 "All_def_type_c", lead cv9 "All_def_body_c", lead cv10 "All_def_body_c").
Time Eval vm_compute in (concl cv9 "All_def_type_c", concl cv10 "All_def_type_c").
