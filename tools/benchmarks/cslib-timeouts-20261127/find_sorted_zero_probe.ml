(* Diagnostic original-body and semantic controls; canonical dependency views do not establish dependency acceptance. Raw Marshal cache requires matching AST ABI. *)
let controls_ran=ref false
let force p=Whnf_memo.with_scope(fun()->Syntax_sharing.with_scope(fun()->p.Partial.value(Obj.repr())))
let stage name f=let t=Unix.gettimeofday()in let r=f()in Printf.printf "STAGE %S %.6f\n%!"name(Unix.gettimeofday()-.t);r
exception Case_timeout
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

   let validate=TemplateNatStagedContext.arithmetic_stage_context prefix univs valid_sort valid_instance in
   let original=TemplateNatContextStage.arithmetic_oracle_proposal TemplateNatStagedContext.arithmetic_stage_context prefix univs valid_sort valid_instance guard in
   let head q:Ast.term option option=Obj.magic(force(TemplateNatOracleZeroHead.oracle_zero_head_proposal validate guard prefix univs valid_sort valid_instance TemplateNatContextStage.arithmetic_oracle_fuel q))in
   let proposal q=
    (match q with
     |TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(ctx,t))->
      (match TemplateNatOracleZeroHead.oracle_zero_product_family t with
       |Some ind when not !controls_ran->
        if head q=None then () else begin
        controls_ran:=true;
        (match head q with Some(Some(Ast.Rocq_tConstruct(_,_,i,Datatypes.O,[])))when Kernames.eq_inductive_def i ind->()|_->failwith"zero head");
        Printf.eprintf "PROBE original product zero checked\n%!";
        let one=Ast.cached_Rocq_tNat ind Z.one in let ty=Ast.cached_Rocq_tInd ind []in
        let query=TemplateConversionTwoContexts.Rocq_split_compare(ctx,ty,Universes.Sort.type1,ctx,ty,Universes.Sort.type1,t,one)in
        let answer:bool option option=Obj.magic(force(TemplateNatOracleProposal.oracle_proposal validate guard prefix univs valid_sort valid_instance TemplateNatContextStage.arithmetic_oracle_fuel query))in
        assert(answer=Some(Some false));Printf.eprintf "PROBE wrong one rejected\n%!";
        let fn,args=AstUtils.decompose_app t in let rhs,lhs,rest=match Stdlib.List.rev args with r::a::rest->r,a,rest|_->failwith"product args"in
        let product a b=Ast.mkApps fn(Stdlib.List.rev(b::a::rest))in
        let invalid_projection={Kernames.proj_ind=ind;Kernames.proj_npars=Datatypes.O;Kernames.proj_arg=Datatypes.O}in
        let bad_lhs=Ast.cached_Rocq_tApp (Ast.cached_Rocq_tProj invalid_projection (Ast.cached_Rocq_tNat ind Z.zero))[Ast.cached_Rocq_tNat ind Z.zero]in
        let badq=TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(ctx,product bad_lhs rhs))in
        assert(TemplateNatOracleZeroHead.oracle_zero_head_selected badq);assert(head badq=None);
        Printf.eprintf "PROBE ill-typed zero nomination declined\n%!";
        let positive=TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(ctx,product one rhs))in
        assert(not(TemplateNatOracleZeroHead.oracle_zero_head_selected positive));assert(head positive=None);
        Printf.eprintf "PROBE positive product retained fallback\n%!";
        let pf,pa=AstUtils.decompose_app rhs in let open_rhs=match Stdlib.List.rev pa with _::rest->Ast.mkApps pf(Stdlib.List.rev(Ast.cached_Rocq_tRel Datatypes.O::rest))|_->failwith"power args"in
        let oq=TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(ctx,product lhs open_rhs))in
        assert(not(TemplateNatOracleZeroHead.oracle_zero_head_selected oq));assert(head oq=None);
        Printf.eprintf "PROBE open product retained fallback\n%!"
        end
       |_->())|_->());original q in
   let old_probe=backend.TemplateConversionTwoContexts.template_backend_conversion_probe in
   let backend=TemplateCertifiedStrategy.template_shortcut_driver prefix univs(TemplateConversionTwoContexts.template_completed_backend prefix univs)proposal
    (TemplateNatContextStage.arithmetic_oracle_selected prefix)(TemplateNatContextStage.arithmetic_oracle_terms_selected prefix)in
   let backend=TemplateCertifiedStrategy.template_reselect_driver prefix univs backend
    (TemplateNatWorkerBackend.arithmetic_execution_selected backend.TemplateConversionTwoContexts.template_backend_execute_selected)in
   let backend={backend with TemplateConversionTwoContexts.template_backend_conversion_probe=old_probe}in
   let infer=TemplateDirectCheckEliminations.template_direct_infer_terms prefix univs signatures backend valid_sort valid_instance guard in
   let t=Unix.gettimeofday()in let typ=force(infer c.Ast.Env.cst_type [])in
   let sorted=force(TemplateDirectCheck.direct_sort(Obj.magic prefix)univs backend [](Partial.p_ret typ))in
   if not(Stdlib.Option.is_some typ && Stdlib.Option.is_some sorted)then failwith"declared type";
   let expected=TemplateDirectCheckEliminations.direct_cast_view prefix signatures valid_instance c.Ast.Env.cst_type in
   let type_seconds=Unix.gettimeofday()-.t in let body=match c.Ast.Env.cst_body with Some x->x|_->failwith"body"in
   let t=Unix.gettimeofday()in let answer=force(TemplateDirectCheckEliminations.direct_check_with prefix univs signatures backend valid_instance infer body [] expected)in
   ignore(Unix.alarm 0);assert(Stdlib.Option.is_some answer);Printf.printf"RESULT %d %s %.6f %.6f %.6f\n%!"index(if Stdlib.Option.is_some answer then"accepted"else"declined")type_seconds(Unix.gettimeofday()-.t)(Unix.gettimeofday()-.started)
  with Case_timeout->ignore(Unix.alarm 0);exit 124;Printf.printf"RESULT %d timeout 0 0 %.6f\n%!"index(Unix.gettimeofday()-.started);exit 124
  |e->ignore(Unix.alarm 0);Printf.printf"RESULT %d error 0 0 %.6f %S\n%!"index(Unix.gettimeofday()-.started)(Printexc.to_string e);exit 2)));Gc.full_major())names end

let ()=assert !controls_ran
