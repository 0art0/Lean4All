(* Reproduction: EXE ORIGINAL.ndjson RAW_ENVIRONMENT.marshal NUL_NAMES.bin.
   Original declaration types/bodies use canonical original dependency views here;
   this diagnostic does not establish dependency acceptance. The separate complete
   replay checks every original dependency. A Marshal cache stores syntax only and
   must match the current extracted AST ABI. Semantic controls preserve actual
   context/guard/type/evaluator checks; timeout or any declined body exits nonzero. *)
let force p=Whnf_memo.with_scope(fun()->Syntax_sharing.with_scope(fun()->p.Partial.value(Obj.repr())))
let stage name f=let t=Unix.gettimeofday()in let r=f()in Printf.printf "STAGE %S %.6f\n%!"name(Unix.gettimeofday()-.t);r
exception Case_timeout
let tested=ref false
let ()=
 Printexc.record_backtrace true;
 if Sys.getenv_opt "TRACE"=Some "1"then(Sys.set_signal Sys.sigvtalrm(Sys.Signal_handle(fun _->Printf.eprintf "STACK %s\n%!"(Printexc.raw_backtrace_to_string(Printexc.get_callstack 120))));ignore(Unix.setitimer Unix.ITIMER_VIRTUAL {Unix.it_interval=5.;it_value=5.}));
 let raw=stage "exact original import (dependency proofs not checked)"(fun()->
  if Sys.file_exists Sys.argv.(2)then(let ch=open_in_bin Sys.argv.(2)in let e:Ast.Env.global_env=Marshal.from_channel ch in close_in ch;e)
  else(let resolved=match LeanStream.parse_resolve_lean(Byte_string.read_snapshot Sys.argv.(1))with Some x->x|_->failwith"parse"in
   let e=match force(LeanImport.resolved_import resolved)with LeanTranslate.ImportOk e->e|_->failwith"translate"in let ch=open_out_bin Sys.argv.(2)in Marshal.to_channel ch e [];close_out ch;e))in
 if Array.length Sys.argv>4 && Sys.argv.(4)="prepare"then()else begin
 let canonical=stage "canonical dependency views (not proof replay)"(fun()->TemplateKernelView.kernel_decls_view raw.Ast.Env.universes raw.Ast.Env.retroknowledge raw.Ast.Env.declarations)in
 let rec find name raws views=match raws,views with
 |(kn,Ast.Env.ConstantDecl c)::_,_::tail when Byte_string.to_string(snd kn)=name->kn,c,tail
 |_::rs,_::vs->find name rs vs|_->failwith("target missing: "^name)in
 let names=String.split_on_char '\000' (Byte_string.to_string(Byte_string.read_snapshot Sys.argv.(3)))|>Stdlib.List.filter(fun x->x<>"")in
 Sys.set_signal Sys.sigalrm(Sys.Signal_handle(fun _->raise Case_timeout));
 Stdlib.List.iteri(fun index name->Whnf_memo.with_scope(fun()->Syntax_sharing.with_scope(fun()->Printf.printf"BEGIN %d %S\n%!"index name;let started=Unix.gettimeofday()in ignore(Unix.alarm (int_of_string(Stdlib.Option.value ~default:"90"(Sys.getenv_opt "CASE_SECONDS"))));
  (try let kn,c,prefix=find name raw.Ast.Env.declarations canonical in
   let u=c.Ast.Env.cst_universes in let levels=TemplateDirectUniverseLevels.direct_ext_levels raw.Ast.Env.universes u in
   let prep=UniversesDec.prepare_universes(TemplateDirectUniverseLevels.direct_ext_constraints raw.Ast.Env.universes u)in
   let univs=TemplateConversion.template_prepared_universes prep raw.Ast.Env.retroknowledge(TemplateConversion.template_summary_of prefix)in
   let valid_sort=TemplateDirectUniverseLevels.direct_sortb true levels in let valid_instance=TemplateDirectCheck.direct_prepared_instanceb levels prep in
   let signatures=TemplateDirectConversionModel.completed_direct_signatures prefix in
   let guard=TemplateGuardSpecification.template_recursive_guard Driver.executable_template_guard raw.Ast.Env.universes u raw.Ast.Env.retroknowledge(TemplateStaged.stage_completed prefix)in
   let backend=TemplateNatContextStage.arithmetic_worker_driver TemplateNatStagedContext.arithmetic_stage_context prefix univs valid_sort valid_instance guard in
   let backend=match Sys.getenv_opt"PERF_DRIVER"with
   |Some"projection-selected"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun q->backend.TemplateConversionTwoContexts.template_backend_execute_selected q || TemplateNatWorkerBackend.arithmetic_projection_request_hint q)}
   |Some"compact-selected"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun q->backend.TemplateConversionTwoContexts.template_backend_execute_selected q || TemplateNatWorkerBackend.arithmetic_compact_demand_selected prefix q)}
   |Some"small-selected"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun q->backend.TemplateConversionTwoContexts.template_backend_execute_selected q || TemplateNatWorkerBackend.arithmetic_small_request_hint q)}
   |Some"no-projection-routing"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=TemplateNatWorkerBackend.arithmetic_checked_selected prefix}
   |Some"all-selected"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun _->true)}
   |Some"no-selected"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun _->false)}
   |Some"no-native"->{backend with TemplateConversionTwoContexts.template_backend_execute_selected=(fun _->false);template_backend_conversion_probe=(fun _ _ _->Partial.p_ret None)}
   |_->backend in
   let previous=backend.TemplateConversionTwoContexts.template_backend_conversion_probe in
   let backend={backend with TemplateConversionTwoContexts.template_backend_conversion_probe=(fun ctx l r->
    Partial.p_bind(previous ctx l r)(fun answer->
     if not !tested && answer=Some true then(match TemplateNatDataHoles.data_hole_signed_nat ctx with None->()|Some nat->
      tested:=true;
      let intind={Kernames.inductive_mind=(fst nat.Kernames.inductive_mind,Byte_string.of_string "[\"Int\"]@0");inductive_ind=Datatypes.O}in
      let z n=Ast.cached_Rocq_tNat nat(Z.of_int n)in
      let int n=Ast.cached_Rocq_tApp(Ast.cached_Rocq_tConstruct intind Datatypes.O []) [z n]in
      let old=TemplateNatContextStage.arithmetic_without_data_frontend TemplateNatStagedContext.arithmetic_stage_context
       prefix univs valid_sort valid_instance guard
       (TemplateNatContextStage.arithmetic_inference_probe TemplateNatStagedContext.arithmetic_stage_context prefix univs valid_sort valid_instance guard)in
      let compare a b=force(TemplateNatDataHoles.data_hole_compare prefix univs old valid_sort valid_instance guard
       (TemplateNatStagedContext.arithmetic_stage_context prefix univs valid_sort valid_instance)
       TemplateNatContextStage.arithmetic_oracle_fuel nat intind ctx a b)in
      if compare(int 0)(int 0)<>Some true then failwith"equal Int rejected";
      Printf.eprintf "PROBE equal data accepted\n%!";
      if compare(int 0)(int 1)<>None then failwith"unequal data accepted";
      Printf.eprintf "PROBE unequal data declined\n%!";
      let bad=Ast.cached_Rocq_tApp(Ast.cached_Rocq_tConstruct intind Datatypes.O []) [Ast.cached_Rocq_tInd nat []]in
      if compare bad(int 0)<>None then failwith"ill-typed data accepted";
      Printf.eprintf "PROBE ill-typed data declined\n%!"
     );Partial.p_ret answer))}in
   let infer=TemplateDirectCheckEliminations.template_direct_infer_terms prefix univs signatures backend valid_sort valid_instance guard in
   let t=Unix.gettimeofday()in let typ=force(infer c.Ast.Env.cst_type [])in
   let sorted=force(TemplateDirectCheck.direct_sort(Obj.magic prefix)univs backend [](Partial.p_ret typ))in
   if not(Stdlib.Option.is_some typ && Stdlib.Option.is_some sorted)then failwith"declared type";
   let expected=TemplateDirectCheckEliminations.direct_cast_view prefix signatures valid_instance c.Ast.Env.cst_type in
   let type_seconds=Unix.gettimeofday()-.t in let body=match c.Ast.Env.cst_body with Some x->x|_->failwith"body"in
   let t=Unix.gettimeofday()in let answer=force(TemplateDirectCheckEliminations.direct_check_with prefix univs signatures backend valid_instance infer body [] expected)in
   ignore(Unix.alarm 0);Printf.printf"RESULT %d %s %.6f %.6f %.6f\n%!"index(if Stdlib.Option.is_some answer then"accepted"else"declined")type_seconds(Unix.gettimeofday()-.t)(Unix.gettimeofday()-.started);if not(Stdlib.Option.is_some answer)then exit 2
  with Case_timeout->ignore(Unix.alarm 0);Printf.printf"RESULT %d timeout 0 0 %.6f\n%!"index(Unix.gettimeofday()-.started);exit 124
  |e->ignore(Unix.alarm 0);Printf.printf"RESULT %d error 0 0 %.6f %S\n%!"index(Unix.gettimeofday()-.started)(Printexc.to_string e);exit 2)));Gc.full_major())names; if not !tested then failwith"semantic controls not reached" end
