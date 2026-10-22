(* The fueled checker, for comparison with the direct one. *)
module MC = Metalean_checker
let available=true
let resources fuel={MC.TemplateEnvCheck.res_guard=MC.PCUICUncheckedGuard.unchecked_guard_checker MC.PCUICCumulativitySpec.Build_GuardChecker;
  res_fuel=Template_util.nat fuel}
let check fuel env=
  MC.TemplateIndCheck.check_template_environment_bounded MC.Config.sprop_checker_flags MC.PCUICCumulativitySpec.Build_GuardChecker (resources fuel) env<>None
let diagnose fuel env name raw prefix=
  let res=resources fuel in
  match MC.TemplateIndCheck.check_template_environment_bounded MC.Config.sprop_checker_flags MC.PCUICCumulativitySpec.Build_GuardChecker res prefix with
  | Some(MC.Specif.Rocq_existT(g,_)) ->
    let u=MC.TemplateEnvWalk.raw_universes_decl raw in
    Printf.eprintf "Universe declaration valid: %b\n%!"
      (MC.TemplateEnvUniverses.on_udecl_dec env.MC.Ast.Env.universes u);
    (match raw with MC.Ast.Env.InductiveDecl m ->
      let sigma=g,u in
      (match MC.TemplateIndCheck.check_arities MC.Config.sprop_checker_flags MC.PCUICCumulativitySpec.Build_GuardChecker sigma
         (res.MC.TemplateEnvCheck.res_guard sigma) res.res_fuel name m with
       | None -> prerr_endline "Inductive arity reconstruction failed"
       | Some a ->
         Printf.eprintf "Arity reconstructed; constructors/positivity/elimination: %b\n%!"
           (MC.TemplateIndCheck.check_block_second MC.Config.sprop_checker_flags MC.PCUICCumulativitySpec.Build_GuardChecker res sigma name m
             a.MC.TemplateIndCheck.ar_params a.ar_body a.ar_shape<>None))
     | _->())
  | None->()
let report ()=MC.Conversion_hook.report()
