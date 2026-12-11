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
  Env.cst_height = Datatypes.O; Env.cst_abbrev = false; Env.cst_opaque = false }
let same left right = match left, right with
  | None, None -> true
  | Some a, Some b -> a == b
  | _ -> false
let compare label env query =
  require label (same
    (TemplateDeclarationIndex.template_shared_lookup env query)
    (TemplateDeclarationIndex.template_lookup_list env query));
  require (label ^ " / literal metadata") (same
    (TemplateNatRegistration.literal_lookup env query)
    (TemplateDeclarationIndex.template_lookup_list env query))
let () =
  (* Imported identifiers are assembled as ropes with long shared prefixes.
     Bounded polymorphic hashing can stop before reaching their suffixes. *)
  let rope text =
    let result = ref Byte_string.empty in
    for i = String.length text - 1 downto 0 do
      result := Byte_string.cons (text.[i], !result)
    done;
    !result in
  let prefix = rope "[\"Shared\",\"Long\",\"Imported\",\"Declaration\",\"Prefix\"," in
  let module_path = MPfile [rope "LeanDirect"; rope "0"] in
  let hashes = Hashtbl.create 1024 in
  for i = 0 to 999 do
    let label = Byte_string.append prefix (rope (string_of_int i ^ "]@0")) in
    let name = module_path, label in
    Hashtbl.replace hashes (Declaration_index_cache.hash_name name) ();
    compare "shared-prefix rope identifier" [name, declaration i] name;
    require "name hashing independent of rope representation"
      (Declaration_index_cache.hash_name name =
       Declaration_index_cache.hash_name
         (module_path, Byte_string.of_string (Byte_string.to_string label)))
  done;
  require "identifier hash distribution" (Hashtbl.length hashes > 900);
  Hashtbl.clear hashes;
  for i = 0 to 999 do
    let path = MPdot (module_path, Byte_string.append prefix (rope (string_of_int i))) in
    let name = path, rope "same_label" in
    Hashtbl.replace hashes (Declaration_index_cache.hash_name name) ();
    compare "shared-prefix module path" [name, declaration i] name
  done;
  require "module-path hash distribution" (Hashtbl.length hashes > 900);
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
  let rank = TemplateNestedPositivityChecker.nested_rank in
  let rec int_of_positive = function
    | BinNums.Rocq_xH -> 1
    | BinNums.Rocq_xO rest -> 2 * int_of_positive rest
    | BinNums.Rocq_xI rest -> 2 * int_of_positive rest + 1
  in
  let int_of_rank = function
    | BinNums.N0 -> 0
    | BinNums.Npos number -> int_of_positive number
  in
  let check_rank label prefix query =
    let rec expected = function
      | [] -> 0
      | (name, _) :: tail ->
          if Kername.reflect_kername name query then 1 + Stdlib.List.length tail
          else expected tail
    in
    require label (int_of_rank (rank prefix query) = expected prefix)
  in
  let extended = (binding, checked) :: (key 2001, arity) :: base in
  Stdlib.List.iter (fun prefix ->
    Stdlib.List.iter (check_rank "positivity rank / shadowing / absent name" prefix)
      [binding; key 2001; key 111; key 99999])
    [[]; base; temporary; extended; completed; base];
  require "positivity rank shares indices over extensions"
    (rank base (key 111) == rank extended (key 111));
  Gc.full_major ();
  Stdlib.List.iteri (fun i prefix -> check_rank "positivity rank of old prefix" prefix (key (i mod 113))) !versions;
  let open DeclarationIndexExtract in
  let _, base_index = Stdlib.List.fold_left (fun (prefix, index) ((name, value) as entry) ->
    (entry :: prefix, checked_prefix_extend prefix name value index))
    ([], checked_prefix_empty) (Stdlib.List.rev base) in
  let completed_index = checked_prefix_extend base binding checked base_index in
  let scoped prefix index run =
    Declaration_index_cache.with_prefix prefix index.prefix_declarations index.prefix_ranks run in
  scoped completed completed_index (fun () ->
    require "carried declaration table"
      (TemplateDeclarationIndex.template_declaration_index completed == completed_index.prefix_declarations);
    require "carried rank table"
      (Declaration_index_cache.share_ranks completed (fun () -> assert false) == completed_index.prefix_ranks);
    compare "carried checked prefix" completed binding;
    compare "temporary signature over carried tail" temporary binding;
    check_rank "temporary rank over carried tail" temporary binding;
    (try scoped base base_index (fun () ->
       compare "nested carried prefix" base binding;
       raise Exit)
     with Exit -> ());
    require "carried prefix restored after nested exception"
      (TemplateDeclarationIndex.template_declaration_index completed == completed_index.prefix_declarations));
  Printf.printf "PASS declaration index (%d differential and sharing checks)\n" !checks
