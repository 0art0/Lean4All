(* Distributed under the terms of the MIT license. *)
(* Native representation pass. Typed constructor identities distinguish Template
   terms from PCUIC terms and same-named local constructors. Every logical field
   is retained; the first integer is an advisory hash and the second is exact syntax-summary metadata. *)
open Asttypes
open Parsetree
open Ast_helper
let constructors = Hashtbl.create 31
let key l = l.Location.loc_start.Lexing.pos_cnum,l.Location.loc_end.Lexing.pos_cnum
let root_type = ref None
let is_type file env ty =
 let env=Envaux.env_of_only_summary env in
 let rec check seen ty = match Types.get_desc ty with
 | Types.Tconstr(p,_,_) -> let name=Path.name p in
   if (match p with Path.Pdot(Path.Pident id,"term") -> Ident.persistent id && Ident.name id="Ast" | Path.Pident id -> (match !root_type with Some expected -> Ident.same id expected | None -> false) | _ -> false) then true
   else if Stdlib.List.mem name seen then false else
   (try match (Env.find_type p env).Types.type_manifest with
    | Some ty -> check(name::seen)ty | None -> false
    with Not_found -> false)
 | _ -> false
 in check [] ty
let exprs=Hashtbl.create 257
let pats=Hashtbl.create 257
let types=Hashtbl.create 31
let scan file action =
 let current_env=ref Env.empty and depth=ref 0 in
 let iterator={Tast_iterator.default_iterator with
  structure=(fun self st -> let old= !current_env in current_env:=st.Typedtree.str_final_env;incr depth;
   Tast_iterator.default_iterator.structure self st;decr depth;current_env:=old);
  signature=(fun self st -> let old= !current_env in current_env:=st.Typedtree.sig_final_env;incr depth;
   Tast_iterator.default_iterator.signature self st;decr depth;current_env:=old);
  type_declaration=(fun self d ->
   (* The sharing predicate enumerates these records' fields. An added field
      must fail closed rather than silently becoming irrelevant to equality. *)
   let expected=match file,!depth,d.Typedtree.typ_name.txt with
    | "Ast",1,"predicate" -> Some ["puinst";"pparams";"pcontext";"preturn";"pinvert"]
    | "Ast",1,"branch" -> Some ["bcontext";"bbody"]
    | "BasicAst",1,"binder_annot" -> Some ["binder_name";"binder_relevance"]
    | "TemplateBasicAst",1,"context_decl" -> Some ["decl_name";"decl_body";"decl_type"]
    | "TemplateBasicAst",1,"def" -> Some ["dname";"dtype";"dbody";"rarg"]
    | _ -> None in
   (match expected with
    | None -> ()
    | Some expected ->
      let actual=match d.Typedtree.typ_type.Types.type_kind with
       | Types.Type_record(fields,_) -> Stdlib.List.map(fun field->Ident.name field.Types.ld_id)fields
       | _ -> [] in
      if actual<>expected then failwith("unsupported exact-sharing record schema "^file^"."^d.typ_name.txt));
   let own=file="Ast" && !depth=1 && d.Typedtree.typ_name.txt="term" in
   if own then root_type:=Some d.typ_id;
   let target=own || (match d.typ_type.Types.type_manifest with Some t->is_type file !current_env t|None->false)in
   (if target then match d.typ_type.Types.type_kind with Types.Type_variant _->Hashtbl.replace types(key d.typ_loc)()|_->());
   Tast_iterator.default_iterator.type_declaration self d);
  expr=(fun self e -> (match e.Typedtree.exp_desc with
   | Typedtree.Texp_construct(_,d,_) when is_type file e.exp_env d.Types.cstr_res -> Hashtbl.replace exprs (key e.exp_loc) ()
   | _ -> ()); Tast_iterator.default_iterator.expr self e);
  pat=(fun (type k) self (p:k Typedtree.general_pattern) -> (match p.pat_desc with
   | Typedtree.Tpat_construct(_,d,_,_) when is_type file p.pat_env d.Types.cstr_res -> Hashtbl.replace pats (key p.pat_loc) ()
   | _ -> ()); Tast_iterator.default_iterator.pat self p)}in
 action iterator
let last = function Longident.Lident s|Longident.Ldot(_,s)->s | _->failwith "applied constructor path"
let args_pattern p=match p.ppat_desc with Ppat_tuple ps->ps|_->[p]
let args_expression p=match p.pexp_desc with Pexp_tuple ps->ps|_->[p]
let intty=Typ.constr (Location.mknoloc(Longident.Lident "int")) []
let termty=Typ.constr(Location.mknoloc(Longident.Lident "term"))[]
let parse_file f reader=let ch=open_in f in Fun.protect~finally:(fun()->close_in ch)(fun()->let b=Lexing.from_channel ch in Location.init b f;reader b)
let write_atomic file printer value =
 let temporary,channel=Filename.open_temp_file ~temp_dir:(Filename.dirname file) ".term-hash-" ".tmp" in
 Fun.protect ~finally:(fun()->close_out_noerr channel;if Sys.file_exists temporary then Sys.remove temporary)(fun()->
  Format.fprintf(Format.formatter_of_out_channel channel)"%a@." printer value;
  close_out channel;Sys.rename temporary file)
let helper_source=ref ""
(* Only top-level Ast.lift/subst/closedn are wrapped. Locally shadowed helpers and
   similarly named PCUIC functions retain their original implementation. *)
let share_transforms argument_name items =
 let wrapped=Hashtbl.create 3 in
 let ident n=Exp.ident(Location.mknoloc(Longident.Lident n)) in
 let unit_expr=Exp.construct(Location.mknoloc(Longident.Lident "()"))None in
 let memo scope parameter depth term body =
   let delayed = Exp.apply (ident "cached_is_deferred_string") [Nolabel,ident term] in
   let result = if scope="cached_closed_scope" then
     Exp.construct (Location.mknoloc (Longident.Lident "true")) None else ident term in
   let body = Exp.ifthenelse delayed result (Some body) in
   Exp.apply (ident "cached_transform")
    (Stdlib.List.map(fun e->Nolabel,e)
      [ident scope;parameter;ident depth;ident term;
       ident (if scope="cached_closed_scope" then "cached_known_closed" else "cached_known_same");
       Exp.fun_ Nolabel None (Pat.construct(Location.mknoloc(Longident.Lident "()")) None) body]) in
 let binding v = match v.pvb_pat.ppat_desc with
 | Ppat_var {txt=("lift"|"subst" as name);_} ->
   let rec arguments names e = match e.pexp_desc with
   | Pexp_fun(Nolabel,None,({ppat_desc=Ppat_var {txt=n;_};_} as p),body)
       when Stdlib.List.length names < 3 ->
       let inner=arguments (names@[n]) body in
       {e with pexp_desc=Pexp_fun(Nolabel,None,p,inner)}
   | _ -> (match names with
     | [parameter;depth;term] ->
       Hashtbl.replace wrapped name ();
       let scope=if name="lift" then "cached_lift_scope" else "cached_subst_scope" in
       memo scope (ident parameter) depth term e
     | _ -> failwith("unsupported Ast."^name^" argument schema")) in
   {v with pvb_expr=arguments [] v.pvb_expr}
 | Ppat_var {txt="closedn";_} ->
   (match v.pvb_expr.pexp_desc with
    | Pexp_fun(Nolabel,None,({ppat_desc=Ppat_var {txt=depth;_};_} as p),({pexp_desc=Pexp_function _;_} as body)) ->
      Hashtbl.replace wrapped "closedn" ();
      let body=memo "cached_closed_scope" unit_expr depth argument_name
        (Exp.apply body [Nolabel,ident argument_name]) in
      let inner=Exp.fun_ Nolabel None (Pat.var(Location.mknoloc argument_name)) body in
      {v with pvb_expr={v.pvb_expr with pexp_desc=Pexp_fun(Nolabel,None,p,inner)}}
    | _ -> failwith "unsupported Ast.closedn argument schema")
 | _ -> v in
 let result=Stdlib.List.map(fun item->match item.pstr_desc with
  | Pstr_value(kind,bindings)->{item with pstr_desc=Pstr_value(kind,Stdlib.List.map binding bindings)}
  | _->item)items in
 if Hashtbl.length wrapped<>3 then failwith "missing Ast.lift/subst/closedn definitions";
 result
(* Metadata accessors are changed only at the source module's root. A nested
   same-named helper or a changed argument schema must not be captured. *)
let share_demand_getters alias items =
 let rewritten=ref false in
 let binding v = match v.pvb_pat.ppat_desc with
 | Ppat_var {txt=("syntax_demand_literal"|"syntax_demand_constant" as name);_}->
   let unary=match v.pvb_expr.pexp_desc with
    | Pexp_function _ -> true
    | Pexp_fun(Nolabel,None,{ppat_desc=Ppat_var _;_},body)->
      (match body.pexp_desc with Pexp_fun _|Pexp_function _->false|_->true)
    | _ -> false in
   if not unary then failwith("unsupported literal-demand accessor schema "^name);
   rewritten:=true;
   let getter=if name="syntax_demand_literal" then "cached_demand_literal" else "cached_demand_constant" in
   (match Parse.implementation(Lexing.from_string("let "^name^" term = "^alias^"."^getter^" term"))with
    |[{pstr_desc=Pstr_value(_, [b]);_}]->{v with pvb_expr=b.pvb_expr}
    |_->assert false)
 |_->v in
 let items=Stdlib.List.map(fun item->match item.pstr_desc with
  |Pstr_value(recursive,bindings)->{item with pstr_desc=Pstr_value(recursive,Stdlib.List.map binding bindings)}
  |_->item)items in
 !rewritten,items
(* Root-only exact reference sharing; every runtime argument is a key.
   Unsupported arities fail before rewriting the file. No nested names match. *)
let share_context_operations module_name fresh_arg identifiers items =
 let targets=match module_name with
 | "TemplateDirectDeclarationCheck" -> ["direct_context",9,"share"]
 | "TemplateDirectConversionModel" -> ["completed_direct_signatures",1,"signatures"]
 | "TemplateConversionTwoContexts" -> ["template_completed_backend",2,"completed"]
 | "TemplateNatWorkerBackend" -> ["arithmetic_worker_driver",4,"worker";
                                  "arithmetic_character_demand",1,"character_demand"]
 | "TemplateDirectCheckEliminations" -> ["direct_cast_view",4,"view";
                                      "template_direct_infer_terms",9,"infer_terms"]
 | "TemplateNatContextStage" -> ["arithmetic_complex_execution_context",1,"complex_context";
                                 "arithmetic_worker_driver",6,"staged_worker"]
 | _ -> [] in
 if targets=[] then items else begin
 if Hashtbl.mem identifiers "Context_prefix" then failwith "reserved context sharing module Context_prefix";
 let rec fresh n=let x="Rocq4all_Context_Reference_"^string_of_int n in
  if Hashtbl.mem identifiers x then fresh(n+1)else x in
 let alias=fresh 0 and count=ref 0 in
 let ident n=Exp.ident(Location.mknoloc(Longident.Lident n))in
 let wrap helper arguments body =
  Exp.apply (Exp.ident(Location.mknoloc(Longident.Ldot(Longident.Lident alias,helper))))
   (Stdlib.List.map(fun n->Nolabel,ident n)arguments @
    [Nolabel,Exp.fun_ Nolabel None (Pat.construct(Location.mknoloc(Longident.Lident "()"))None)body]) in
 let binding b=match b.pvb_pat.ppat_desc with
 |Ppat_var{txt=name;_}->(match Stdlib.List.find_opt(fun(n,_,_)->n=name)targets with
  |None->b|Some(_,arity,helper)->
   incr count;
   let rec descend arguments e =
    if Stdlib.List.length arguments=arity then
     (if name<>"completed_direct_signatures" && (match e.pexp_desc with Pexp_fun _|Pexp_function _->true|_->false)
      then failwith("unsupported context sharing argument schema "^module_name^"."^name);
      wrap helper arguments e) else
    match e.pexp_desc with
    |Pexp_fun(Nolabel,None,({ppat_desc=Ppat_var{txt=n;_};_}as p),body)->
      {e with pexp_desc=Pexp_fun(Nolabel,None,p,descend(arguments@[n])body)}
    |Pexp_function _ when Stdlib.List.length arguments=arity-1 ->
      Exp.fun_ Nolabel None(Pat.var(Location.mknoloc fresh_arg))
       (wrap helper (arguments@[fresh_arg]) (Exp.apply e [Nolabel,ident fresh_arg]))
    |_->failwith("unsupported context sharing argument schema "^module_name^"."^name) in
   {b with pvb_expr=descend [] b.pvb_expr})
 |_->b in
 let result=Stdlib.List.map(fun item->match item.pstr_desc with
 |Pstr_value(kind,bindings)->{item with pstr_desc=Pstr_value(kind,Stdlib.List.map binding bindings)}
 |_->item)items in
 if !count=0 then items else
 let declarations=Parse.implementation(Lexing.from_string("module "^alias^" = Context_prefix"))in
 declarations@result
 end
let run file =
 let stem=Filename.remove_extension file in let module_name=String.capitalize_ascii(Filename.basename stem)in
 Hashtbl.clear exprs;Hashtbl.clear pats;Hashtbl.clear types;root_type:=None;
 let _,cmt=Cmt_format.read (stem^".cmt")in
 (match cmt with Some ({Cmt_format.cmt_annots=Cmt_format.Implementation t;_}as info)->Load_path.init info.cmt_loadpath;scan module_name(fun i->i.structure i t)|_->failwith("missing complete typed source "^file));
 let original_source=parse_file file Parse.implementation in
 let identifiers=Hashtbl.create 31 in
 let channel=open_in file in
 Fun.protect ~finally:(fun()->close_in channel)(fun()->
  let lex=Lexing.from_channel channel in
  let rec tokens()=match Lexer.token lex with
   | Parser.UIDENT n | Parser.LIDENT n ->Hashtbl.replace identifiers n ();tokens()
   | Parser.EOF->()|_->tokens()in tokens());
 let rec fresh n=let name="Rocq4all_Cached_Term_Ast_"^string_of_int n in if Hashtbl.mem identifiers name then fresh(n+1)else name in
 let alias=fresh 0 in
 let rec fresh_argument n=
  let name="rocq4all_shared_input_"^string_of_int n in
  if Hashtbl.mem identifiers name then fresh_argument(n+1)else name in
 if module_name="Ast" then begin
  let helpers=Parse.implementation(Lexing.from_string !helper_source)in
  Stdlib.List.iter(fun item->match item.pstr_desc with
   | Pstr_value(_,bindings)->Stdlib.List.iter(fun binding->match binding.pvb_pat.ppat_desc with
      | Ppat_var{txt=name;_} when Hashtbl.mem identifiers name->failwith("reserved term metadata helper "^name)
      | _->())bindings
   | Pstr_module {pmb_name={txt=Some name;_};_} when Hashtbl.mem identifiers name->
       failwith("reserved term metadata helper module "^name)
   | _->())helpers
 end;
 let string_fields = Hashtbl.create 17 in
 let string_variable = ref 0 in
 let rec fresh_string_pattern () =
   let name = "rocq4all_string_field_" ^ string_of_int !string_variable in
   incr string_variable;
   if Hashtbl.mem identifiers name then fresh_string_pattern ()
   else Location.mknoloc name in
 let variable name = Exp.ident (Location.mknoloc (Longident.Lident name)) in
 let ast_helper name = Exp.ident (Location.mknoloc (Longident.Ldot (Longident.Lident alias, name))) in
 let mapper={Ast_mapper.default_mapper with
  case=(fun self c ->
    let mapped = Ast_mapper.default_mapper.case self c in
    let fields = ref [] in
    let visitor = {Ast_iterator.default_iterator with pat=(fun self p ->
      (match Hashtbl.find_opt string_fields (key p.ppat_loc) with
      | Some entry -> fields := entry :: !fields
      | None -> ());
      Ast_iterator.default_iterator.pat self p)} in
    visitor.pat visitor c.pc_lhs;
    let force body = Stdlib.List.fold_left (fun body (names, payload, field, expansion) ->
      let value = Exp.apply (ast_helper "cached_force_string_expansion")
        [Nolabel, variable names; Nolabel, variable payload; Nolabel, variable field] in
      Exp.let_ Nonrecursive [Vb.mk expansion value] body) body !fields in
    {mapped with pc_rhs=force mapped.pc_rhs; pc_guard=Option.map force mapped.pc_guard});

  value_binding=(fun self v -> let v=Ast_mapper.default_mapper.value_binding self v in
   match v.pvb_pat.ppat_desc with
   | Ppat_var {txt="string_expansion";_} when module_name="Ast" ->
     let code = "let string_expansion names payload = cached_force_string_expansion names payload None" in
     (match Parse.implementation (Lexing.from_string code) with
      | [{pstr_desc=Pstr_value(_, [binding]);_}] -> {v with pvb_expr=binding.pvb_expr}
      | _ -> assert false)
   | Ppat_var {txt="make_string_literal";_} when module_name="LeanStringTranslate" ->
     {v with pvb_expr=ast_helper "cached_deferred_string_literal"}
   | Ppat_var {txt="support_cutoff";_} when module_name="Syntax_sharing" ->
     let code = "fun term -> Ln_replay_policy.word_cutoff max_int ("^alias^".cached_summary term)" in
     {v with pvb_expr=Parse.expression (Lexing.from_string code)}
   | Ppat_var {txt=("hash"|"node_hash"|"supported" as name);_} when module_name="Syntax_sharing" && (match v.pvb_expr.pexp_desc with Pexp_fun _ -> true | _ -> false) ->
     let code=if name="supported" then ("let supported _ k term compute = "^alias^".cached_supported k term compute") else if name="hash" then ("let hash term = "^alias^".cached_hash term") else ("let node_hash _ term = "^alias^".cached_hash term") in
     let parsed=Parse.implementation(Lexing.from_string code)in
     (match parsed with [{pstr_desc=Pstr_value(_, [binding]);_}]->{v with pvb_expr=binding.pvb_expr}|_->assert false)
   | _ -> v);
  expr=(fun self e -> let marked=Hashtbl.mem exprs(key e.pexp_loc)in let e=Ast_mapper.default_mapper.expr self e in
   if marked then match e.pexp_desc with
   | Pexp_construct(c,Some a)->
     let name=Longident.Ldot(Longident.Lident alias,"cached_"^last c.txt)in
     {e with pexp_desc=Pexp_apply(Exp.ident(Location.mknoloc name),Stdlib.List.map(fun a->Nolabel,a)(args_expression a))}
   | _->failwith"unexpected term expression shape"
   else e);
  pat=(fun self p -> let marked=Hashtbl.mem pats(key p.ppat_loc)in let p=Ast_mapper.default_mapper.pat self p in
   if marked then match p.ppat_desc with
   | Ppat_construct(_,Some(_, {ppat_desc=Ppat_any;_})) -> p
   | Ppat_construct(c,Some(vs,a)) ->
     let fields = match last c.txt, args_pattern a with
       | "Rocq_tStr", [names; payload; ({ppat_desc=Ppat_var _;_} as expansion)] ->
         let bind pp =
           match pp.ppat_desc with
           | Ppat_var n -> n.txt, pp
           | Ppat_any -> let n = fresh_string_pattern () in n.txt, Pat.var n
           | _ -> let n = fresh_string_pattern () in n.txt, Pat.alias pp n in
         let names_var, names = bind names in
         let payload_var, payload = bind payload in
         let field = fresh_string_pattern () in
         Hashtbl.add string_fields (key p.ppat_loc)
           (names_var, payload_var, field.txt, expansion);
         [names; payload; Pat.var field]
       | "Rocq_tStr", [_; _; {ppat_desc=Ppat_any;_}] -> args_pattern a
       | "Rocq_tStr", _ -> failwith "unsupported string expansion pattern"
       | _, fields -> fields in
     {p with ppat_desc=Ppat_construct(c,Some(vs,Pat.tuple(Pat.any()::Pat.any()::fields)))}
   | _->failwith"unexpected term pattern shape" else p);
  type_declaration=(fun self d->let d=Ast_mapper.default_mapper.type_declaration self d in
   if Hashtbl.mem types(key d.ptype_loc) then match d.ptype_kind with
   | Ptype_variant cs -> {d with ptype_kind=Ptype_variant(Stdlib.List.map(fun c->match c.pcd_args with
     | Pcstr_tuple ts -> let schema=["Rocq_tRel",1;"Rocq_tVar",1;"Rocq_tEvar",2;"Rocq_tSort",1;"Rocq_tCast",3;"Rocq_tProd",3;"Rocq_tLambda",3;"Rocq_tLetIn",4;"Rocq_tApp",2;"Rocq_tConst",2;"Rocq_tInd",2;"Rocq_tConstruct",3;"Rocq_tCase",4;"Rocq_tProj",2;"Rocq_tFix",2;"Rocq_tCoFix",2;"Rocq_tInt",1;"Rocq_tFloat",1;"Rocq_tString",1;"Rocq_tArray",4;"Rocq_tNat",2;"Rocq_tStr",3] in
     if Stdlib.List.length cs <> Stdlib.List.length schema || Stdlib.List.assoc_opt c.pcd_name.txt schema <> Some(Stdlib.List.length ts) then failwith "unsupported Ast.term constructor schema";
     Hashtbl.replace constructors c.pcd_name.txt ts;
     let stored = match c.pcd_name.txt, ts with
       | "Rocq_tStr", [names; payload; expansion] ->
         [names; payload; Typ.constr (Location.mknoloc (Longident.Lident "option")) [expansion]]
       | _, ts -> ts in
     {c with pcd_args=Pcstr_tuple(intty::intty::stored)}
     | _->failwith"record term constructor")cs)}
   | _->failwith"unexpected term type" else d);
  structure=(fun self items -> Stdlib.List.concat_map(fun i->let mapped=Ast_mapper.default_mapper.structure_item self i in
   match i.pstr_desc with Pstr_type(_,ds)when module_name="Ast" && Stdlib.List.exists(fun d->Hashtbl.mem types(key d.ptype_loc))ds ->
    let b=Lexing.from_string !helper_source in Location.init b "__cached_hash_helpers.ml";let helpers=Parse.implementation b in
    let names=Hashtbl.fold(fun n _ acc->("let cached_"^n^" = cached_"^n)::acc)constructors[] |> Stdlib.List.sort String.compare in
    let code="module "^alias^" = struct let cached_hash = cached_hash let cached_summary = cached_summary let cached_demand_literal = cached_demand_literal let cached_demand_constant = cached_demand_constant let cached_supported = cached_supported let cached_force_string_expansion = cached_force_string_expansion let cached_deferred_string_literal = cached_deferred_string_literal "^String.concat " " names^" end"in
    mapped::(helpers@Parse.implementation(Lexing.from_string code))
   | _->[mapped])items)}in
 let output=mapper.structure mapper original_source in
 let demand_getters,output=if module_name="TemplateSyntaxSummary" then share_demand_getters alias output else false,output in
 let output=if module_name="Ast" then share_transforms (fresh_argument 0) output else output in
 let output=if module_name="Ast" || (Hashtbl.length exprs=0 && Hashtbl.length string_fields=0 && not demand_getters && module_name<>"Syntax_sharing") then output else Parse.implementation(Lexing.from_string("module "^alias^" = Ast"))@output in
 let output=share_context_operations module_name (fresh_argument 0) identifiers output in
 write_atomic file Pprintast.structure output;
 if Sys.file_exists(stem^".mli") then begin
 Hashtbl.clear types;root_type:=None;
 let info=Cmt_format.read_cmt(stem^".cmti")in
 Load_path.init info.cmt_loadpath;
 (match info.cmt_annots with Cmt_format.Interface sg->scan module_name(fun i->i.signature i sg)|_->failwith "missing typed interface");
 let source=parse_file(stem^".mli")Parse.interface in let source=mapper.signature mapper source in
 let additions=Hashtbl.fold(fun n ts acc -> let ty=Stdlib.List.fold_right(fun a b->Typ.arrow Nolabel a b)ts termty in
 Sig.value(Val.mk(Location.mknoloc("cached_"^n))ty)::acc)constructors [] |> Stdlib.List.sort(fun a b -> match a.psig_desc,b.psig_desc with Psig_value a,Psig_value b -> String.compare a.pval_name.txt b.pval_name.txt | _ -> assert false) in
 let additions=Parse.interface(Lexing.from_string "val cached_hash : term -> int\nval cached_summary : term -> int\nval cached_demand_literal : term -> bool\nval cached_demand_constant : term -> bool\nval cached_supported : Datatypes.nat -> term -> (unit -> bool) -> bool\nval cached_intern_exact : term -> term\nval cached_intern_stats : unit -> int * int * int\nval cached_force_string_expansion : StringLit.string_names -> StringLit.string_payload -> term option -> term\nval cached_deferred_string_literal : StringLit.string_names -> StringLit.string_payload -> term\n")@additions in
 write_atomic (stem^".mli") Pprintast.signature(source@(if module_name="Ast" then additions else []))
 end
let ()=helper_source:=(let f=open_in Sys.argv.(1)in let s=really_input_string f(in_channel_length f)in close_in f;s);
 for i=2 to Array.length Sys.argv-1 do run Sys.argv.(i)done
