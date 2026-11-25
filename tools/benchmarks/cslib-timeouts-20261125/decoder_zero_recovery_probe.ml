(* Diagnostic checks against original exported declarations. Canonical dependency
   views do not constitute dependency-proof replay; complete genuine replays,
   pinned inputs and native validation are recorded in decoder-recovery.json.
   Link against pipeline/_build/pipeline.cmxa with rocq-dev and the local
   Template runtime; arguments: original export NDJSON, raw-data import cache.
   Marshal caches must use the current extracted AST ABI. *)
let force p=Whnf_memo.with_scope(fun()->Syntax_sharing.with_scope(fun()->p.Partial.value(Obj.repr())))
let stage name f=let t=Unix.gettimeofday()in let r=f()in Printf.printf "STAGE %S %.6f\n%!"name(Unix.gettimeofday()-.t);r
exception Case_timeout
let ()=
 Printexc.record_backtrace true;
 let raw=stage "exact original import (dependency proofs not checked)"(fun()->
  if Sys.file_exists Sys.argv.(2)then(let ch=open_in_bin Sys.argv.(2)in let e:Ast.Env.global_env=Marshal.from_channel ch in close_in ch;e)
  else(let resolved=match LeanStream.parse_resolve_lean(Byte_string.read_snapshot Sys.argv.(1))with Some x->x|_->failwith"parse"in
   let e=match force(LeanImport.resolved_import resolved)with LeanTranslate.ImportOk e->e|_->failwith"translate"in let ch=open_out_bin Sys.argv.(2)in Marshal.to_channel ch e [];close_out ch;e))in
 if Array.length Sys.argv>4 && Sys.argv.(4)="prepare"then()else begin
 let canonical=stage "canonical dependency views (not proof replay)"(fun()->TemplateKernelView.kernel_decls_view raw.Ast.Env.universes raw.Ast.Env.retroknowledge raw.Ast.Env.declarations)in
 let rec find name raws views=match raws,views with
 |(kn,Ast.Env.ConstantDecl c)::_,_::tail when Byte_string.to_string(snd kn)=name->kn,c,tail
 |_::rs,_::vs->find name rs vs|_->failwith("target missing: "^name)in
 let _,c,prefix=find "[\"_private\",\"Init\",\"Data\",\"String\",\"Decode\",0,\"ByteArray\",\"utf8DecodeChar?\",\"assemble₂\",\"_proof_2\"]@0" raw.Ast.Env.declarations canonical in
   let u=c.Ast.Env.cst_universes in let levels=TemplateDirectUniverseLevels.direct_ext_levels raw.Ast.Env.universes u in
   let prep=UniversesDec.prepare_universes(TemplateDirectUniverseLevels.direct_ext_constraints raw.Ast.Env.universes u)in
   let univs=TemplateConversion.template_prepared_universes prep raw.Ast.Env.retroknowledge(TemplateConversion.template_summary_of prefix)in
   let valid_sort=TemplateDirectUniverseLevels.direct_sortb true levels in let valid_instance=TemplateDirectCheck.direct_prepared_instanceb levels prep in

 let key name = fst(Stdlib.List.find(fun(k,_)->Byte_string.to_string(snd k)=name)prefix)in
 let ind={Kernames.inductive_mind=key "[\"Nat\"]@0";inductive_ind=Datatypes.O}in
 let literal n=Ast.cached_Rocq_tNat ind (Z.of_int n)in
 let sub=Ast.cached_Rocq_tConst(key "[\"Nat\",\"sub\"]@0")[]in
 Sys.set_signal Sys.sigalrm(Sys.Signal_handle(fun _->raise Case_timeout));
 Stdlib.List.iter(fun(a,b)->
  let t=Unix.gettimeofday()in ignore(Unix.alarm 15);
  try let q=TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf([],Ast.mkApps sub [literal a;literal b])) in
   let answer:Ast.term option option=Obj.magic(force(TemplateNatZeroHead.arithmetic_zero_head_proposal prefix univs valid_sort valid_instance q))in
   ignore(Unix.alarm 0);
   let seen=match answer with Some(Some(Ast.Rocq_tConstruct(_,_,i,Datatypes.O,[]))) when i=ind ->"exact-zero"|None->"declined"|_->"unexpected"in
   Printf.printf "ZERO_PROPOSAL %d %d %s %.6f\n%!"a b seen(Unix.gettimeofday()-.t);
   let expected=if a<=b&&b>=17 then "exact-zero"else "declined"in
   if seen<>expected then failwith "zero-head probe returned an unexpected answer"
  with Case_timeout->ignore(Unix.alarm 0);Printf.printf "SUB %d %d timeout %.6f\n%!"a b(Unix.gettimeofday()-.t); failwith "zero-head probe deadline")
 [(2,8);(32,67108864);(1984,55296);(61440,1114112);(55296,1984)];
 let addition=match TemplateNatArithmeticEvaluator.arithmetic_addition_dependency prefix with Some f->f|None->failwith "missing addition"in
 let candidate=Ast.mkApps addition [literal 31;literal 1]in
 let request=TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf([],candidate))in
 let head=match (Obj.magic(force(TemplateConversionTwoContexts.template_split_run prefix univs request)):Ast.term option)with Some h->h|None->failwith "no original head"in
 let binder={BasicAst.binder_name=BasicAst.Rocq_nAnon;binder_relevance=BasicAst.Relevant}in
 let identity=Ast.cached_Rocq_tLambda binder (Ast.cached_Rocq_tInd ind []) (Ast.cached_Rocq_tRel Datatypes.O)in
 let beta_redex=Ast.mkApps identity [literal 32]in
 Stdlib.List.iter(fun(label,raw,value,expected)->
  ignore(Unix.alarm 15);
  let got=force(TemplateNatZeroNumeral.arithmetic_numeral_head_check prefix univs valid_sort valid_instance ind candidate raw (Z.of_int value))in
  ignore(Unix.alarm 0);
  Printf.printf "ORIGIN_CHECK %s %b\n%!"label (Stdlib.Option.is_some got);
  if Stdlib.Option.is_some got<>expected then failwith("wrong exact-head check: "^label))
 [("exact-original-head",head,32,true);("convertible-beta-redex-is-not-the-exact-head",beta_redex,32,false);("different-literal",literal 33,32,false);("forged-value-with-the-same-head",head,33,false)];
 let multiplication=match TemplateNatArithmeticEvaluator.arithmetic_multiplication_dependency prefix with Some f->f|None->failwith "missing multiplication"in
 let successor n=Ast.mkApps(Ast.cached_Rocq_tConstruct ind(Datatypes.S Datatypes.O)[])[literal n]in
 Stdlib.List.iter(fun(first,second,value,bound)->
  let source=Ast.mkApps multiplication[successor(first-1);literal second]in
  let raw=match (Obj.magic(force(TemplateConversionTwoContexts.template_split_run prefix univs
   (TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf([],source))))):Ast.term option)with
   |Some x->x|None->failwith "multiplication has no head"in
  let verify label expected f=ignore(Unix.alarm 90);let t=Unix.gettimeofday()in
   let result=f()in ignore(Unix.alarm 0);Printf.printf "MULTIPLICATION_CHECK %d %s %b %.6f\n%!" value label result (Unix.gettimeofday()-.t);
   if result<>expected then failwith label in
  verify "preserves-original-successor-argument" true(fun()->
   match TemplateNatZeroNumeral.arithmetic_zero_multiplication_origin prefix ind raw (Z.of_int value)with
    |Some proposed->TemplateSyntaxEquality.eqb_template_term proposed source|None->false);
  verify "checked-numeral-recovery" true(fun()->Stdlib.Option.is_some(force(
   TemplateNatZeroNumeral.arithmetic_zero_numeral_check prefix univs valid_sort valid_instance ind raw (Z.of_int value))));
  verify "wrong-value-is-rejected" false(fun()->Stdlib.Option.is_some(force(
   TemplateNatZeroNumeral.arithmetic_zero_numeral_check prefix univs valid_sort valid_instance ind raw (Z.of_int(value+1)))));
  verify "convertible-compact-source-is-not-exact" false(fun()->Stdlib.Option.is_some(force(
   TemplateNatZeroNumeral.arithmetic_numeral_head_check prefix univs valid_sort valid_instance ind
     (Ast.mkApps multiplication[literal first;literal second]) raw (Z.of_int value))));
  verify "certified-zero-from-lazy-operands" true(fun()->
   let right=Ast.mkApps multiplication[literal 1;literal bound]in
   let answer:Ast.term option option=Obj.magic(force(TemplateNatZeroHead.arithmetic_zero_head_proposal prefix univs valid_sort valid_instance
    (TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf([],Ast.mkApps sub[raw;right])))))in
   match answer with Some(Some(Ast.Rocq_tConstruct(_,_,i,Datatypes.O,[])))when Kernames.reflect_eq_inductive ind i->true|_->false)
 )[(64,31,1984,55296);(4096,15,61440,1114112)]
 end
