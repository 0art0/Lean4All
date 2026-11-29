(* Distributed under the terms of the MIT license. *)
(* Generated TemplateNat modules contain closed Byte_string.cons chains inside
   hot functions. Hoist only those pure literals, without changing any dynamic
   constructor call. This pass never visits substitution/lifting modules. *)
open Asttypes
open Parsetree
open Ast_helper

let is_runtime field = function
  | { pexp_desc = Pexp_ident { txt = Longident.Ldot
        (Longident.Lident "Byte_string", name); _ }; _ } -> name = field
  | _ -> false

let rec literal expression =
  if is_runtime "empty" expression then Some ""
  else match expression.pexp_desc with
    | Pexp_apply (constructor, [(Nolabel, { pexp_desc = Pexp_tuple
        [{ pexp_desc = Pexp_constant (Pconst_char c); _ }; tail]; _ })])
      when is_runtime "cons" constructor ->
        (match literal tail with
         | None -> None
         | Some suffix -> Some (String.make 1 c ^ suffix))
    | _ -> None

let transform structure =
  let occupied = Hashtbl.create 128 in
  let reserve name = Hashtbl.replace occupied name () in
  let iterator = { Ast_iterator.default_iterator with
    pat = (fun self pattern ->
      (match pattern.ppat_desc with
       | Ppat_var name | Ppat_alias (_, name) -> reserve name.txt
       | Ppat_unpack { txt = Some "Byte_string"; _ } ->
           failwith "cannot hoist with a locally shadowed Byte_string module"
       | _ -> ());
      Ast_iterator.default_iterator.pat self pattern);
    value_description = (fun self description ->
      reserve description.pval_name.txt;
      Ast_iterator.default_iterator.value_description self description);
    module_expr = (fun self expression ->
      (match expression.pmod_desc with
       | Pmod_functor (Named ({ txt = Some "Byte_string"; _ }, _), _) ->
           failwith "cannot hoist with a shadowed Byte_string functor parameter"
       | _ -> ());
      Ast_iterator.default_iterator.module_expr self expression);
    module_binding = (fun self binding ->
      if binding.pmb_name.txt = Some "Byte_string" then
        failwith "cannot hoist with a shadowed Byte_string module";
      Ast_iterator.default_iterator.module_binding self binding);
    expr = (fun self expression ->
      (match expression.pexp_desc with
       | Pexp_ident { txt = Longident.Lident name; _ } -> reserve name
       | Pexp_letmodule ({ txt = Some "Byte_string"; _ }, _, _) ->
           failwith "cannot hoist with a locally shadowed Byte_string module"
       | _ -> ());
      Ast_iterator.default_iterator.expr self expression) } in
  iterator.structure iterator structure;
  let names = Hashtbl.create 128 and definitions = ref [] and sites = ref 0 in
  let next = ref 0 in
  let fresh () =
    let rec pick () =
      let name = "__rocq4all_bytes_" ^ string_of_int !next in
      incr next;
      if Hashtbl.mem occupied name then pick () else (reserve name; name) in
    pick () in
  let mapper = { Ast_mapper.default_mapper with expr = (fun self expression ->
    match literal expression with
    | Some value when String.length value > 0 ->
        incr sites;
        let name = match Hashtbl.find_opt names value with
          | Some name -> name
          | None ->
              let name = fresh () in
              Hashtbl.add names value name;
              let payload = Exp.constant (Pconst_string (value, Location.none, None)) in
              let value = Exp.apply
                (Exp.ident (Location.mknoloc (Longident.Ldot
                  (Longident.Lident "Byte_string", "of_string"))))
                [(Nolabel, payload)] in
              definitions := Str.value Nonrecursive
                [Vb.mk (Pat.var (Location.mknoloc name)) value] :: !definitions;
              name in
        { expression with pexp_desc = Pexp_ident
            (Location.mknoloc (Longident.Lident name)) }
    | _ -> Ast_mapper.default_mapper.expr self expression) } in
  let transformed = mapper.structure mapper structure in
  List.rev !definitions @ transformed, !sites, Hashtbl.length names

let file path =
  let source = open_in path in
  let structure = Fun.protect ~finally:(fun () -> close_in_noerr source)
    (fun () -> let lexbuf = Lexing.from_channel source in
      Location.init lexbuf path; Parse.implementation lexbuf) in
  let transformed, sites, count = transform structure in
  if sites > 0 then begin
    let temporary, output = Filename.open_temp_file
      ~temp_dir:(Filename.dirname path) ".hoisted-" ".ml" in
    Fun.protect ~finally:(fun () -> close_out_noerr output;
      if Sys.file_exists temporary then Sys.remove temporary)
      (fun () -> let formatter = Format.formatter_of_out_channel output in
        Pprintast.structure formatter transformed;
        Format.pp_print_newline formatter (); close_out output;
        Sys.rename temporary path)
  end;
  sites, count

let () =
  let sites = ref 0 and count = ref 0 in
  for i = 1 to Array.length Sys.argv - 1 do
    let n, m = file Sys.argv.(i) in sites := !sites + n; count := !count + m
  done;
  Printf.printf "Hoisted bytestring literals: %d sites, %d module-local values\n%!"
    !sites !count
