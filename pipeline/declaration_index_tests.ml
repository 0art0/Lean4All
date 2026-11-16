(* Distributed under the terms of the MIT license. *)
open Ast
open Kernames

let checks = ref 0
let require label condition =
  incr checks;
  if not condition then failwith ("declaration index: " ^ label)
let key i = (MPfile [Byte_string.of_string "IndexTests"], Byte_string.of_string (string_of_int i))
let declaration i = Env.ConstantDecl {
  Env.cst_type = Rocq_tVar (Byte_string.of_string ("type" ^ string_of_int i));
  Env.cst_body = None; Env.cst_universes = Universes.Monomorphic_ctx;
  Env.cst_relevance = BasicAst.Relevant; Env.cst_quot = None;
  Env.cst_height = Datatypes.O }
let same left right = match left, right with
  | None, None -> true
  | Some a, Some b -> a == b
  | _ -> false
let compare label env query =
  require label (same
    (TemplateDeclarationIndex.template_shared_lookup env query)
    (TemplateDeclarationIndex.template_lookup_list env query))
let () =
  compare "empty" [] (key 0);
  let versions = ref [[]] in
  let env = ref [] in
  for i = 0 to 999 do
    env := (key (i mod 113), declaration i) :: !env;
    versions := !env :: !versions;
    for j = 0 to 120 do compare "persistent prefix / shadowing / miss" !env (key j) done
  done;
  Stdlib.List.iteri (fun i prefix -> compare "old prefix after extensions" prefix (key (i mod 113))) !versions;
  let label = Byte_string.of_string "same_label" in
  let ka = MPfile [Byte_string.of_string "ModuleA"], label in
  let kb = MPfile [Byte_string.of_string "ModuleB"], label in
  let scoped = [ka, declaration 3001; kb, declaration 3002] in
  compare "same label / distinct module A" scoped ka;
  compare "same label / distinct module B" scoped kb;
  let base = !env in
  let binding = key 7 in
  let arity = declaration 1001 and checked = declaration 1002 in
  let temporary = (binding, arity) :: base in
  let completed = (binding, checked) :: base in
  require "temporary signature" (same (TemplateDeclarationIndex.template_shared_lookup temporary binding) (Some arity));
  require "checked declaration replaces signature" (same (TemplateDeclarationIndex.template_shared_lookup completed binding) (Some checked));
  compare "restored prefix" base binding;
  require "shared immutable index" (TemplateDeclarationIndex.template_declaration_index base == TemplateDeclarationIndex.template_declaration_index base);
  (* Same head name/hash and same tail, different declaration: the cache must
     distinguish the environment objects, not names, lengths or signatures. *)
  for i = 0 to 499 do
    let sibling = (binding, declaration (2000+i)) :: base in
    compare "separate sibling environments" sibling binding;
    if i mod 13 = 0 then Gc.full_major ()
  done;
  Gc.full_major ();
  Stdlib.List.iteri (fun i prefix -> compare "post-GC lookup" prefix (key (i mod 121))) !versions;
  Printf.printf "PASS declaration index (%d differential and sharing checks)\n" !checks
