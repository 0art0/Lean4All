Fixpoint findn (l : global_declarations) : option (kername * mutual_inductive_body * global_declarations) :=
  match l with
  | [] => None
  | (k, InductiveDecl m) :: r => if k.2 == "term" then Some (k, m, r) else findn r
  | _ :: r => findn r
  end.
Time Definition TT := findn rest0.
Definition tkn := match TT with Some (k, _, _) => k | None => kn end.
Definition tmd := match TT with Some (_, m, _) => m | None => md end.
Definition trest := match TT with Some (_, _, r) => r | None => rest0 end.
Definition U : ContextSet.t := typing_environment.(PCUICEnvironment.universes).
Definition hf : mvp_hxf := mvp_hkcusxwnoplcitbdergyaf_on.
Time Eval vm_compute in (#|trest|, tkn).
Time Eval vm_compute in mvp_kkbx_born_okb (orc := orc_c) (hxf := hf) (cf := config.prop_checker_flags) true true born_ftf born_ft2f born_Lff U Retroknowledge.empty trest tkn tmd.
Time Eval vm_compute in born_arm_certb (orc := orc_c) (hxf := hf) (cf := config.prop_checker_flags) true born_ftf born_ft2f born_Lff born_tu U Retroknowledge.empty trest tkn tmd.
End P.
