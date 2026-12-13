(* Distributed under the terms of the MIT license. *)
open Ast
open Kernames
open TemplateStaged
open TemplateConversion

let checks = ref 0
let require label value = incr checks; if not value then failwith label
let key i = MPfile [Byte_string.of_string "PreparationTests"], Byte_string.of_string (string_of_int i)
let declaration i = Env.ConstantDecl {
  Env.cst_type = Rocq_tVar (Byte_string.of_string ("type" ^ string_of_int i));
  Env.cst_body = None; Env.cst_universes = Universes.Monomorphic_ctx;
  Env.cst_relevance = BasicAst.Relevant;
  Env.cst_quot = (if i mod 17 = 0 then Some Environment.QuotType else None);
  Env.cst_height = Datatypes.O; Env.cst_abbrev = false; Env.cst_opaque = false }
let body name = { Env.ind_name = Byte_string.of_string name;
  Env.ind_indices = []; Env.ind_sort = Universes.Sort.type1;
  Env.ind_type = Rocq_tSort Universes.Sort.type1;
  Env.ind_kelim = Universes.IntoAny; Env.ind_ctors = []; Env.ind_projs = [];
  Env.ind_relevance = BasicAst.Relevant }
let block = { Env.ind_finite = BasicAst.Finite; Env.ind_npars = Datatypes.O;
  Env.ind_npars_rec = Datatypes.O; Env.ind_params = [];
  Env.ind_bodies = [body "A"; body "B"];
  Env.ind_universes = Universes.Monomorphic_ctx;
  Env.ind_variance = Some [Universes.Variance.Covariant] }
let rec reference_view = function
  | [] -> []
  | (name, Rocq_template_completed d) :: tail -> (name,d) :: reference_view tail
  | (name, Rocq_template_pending _) :: tail ->
      Stdlib.List.filter (fun (other,_) -> not (Kernames.Kername.reflect_kername name other)) (reference_view tail)
let reference_stage env = Stdlib.List.map (fun (name,d) -> name,Rocq_template_completed d) env
let compare env =
  let summary = template_summary_of env in
  require "quotient summary reference" (summary.summary_quots = template_quots_of env);
  require "variance summary reference" (summary.summary_masks = template_masks_of env);
  require "summary shared" (summary == template_summary_of env);
  let staged = stage_completed env in
  require "completed stage preserves checked prefix identity" (staged_completed_view staged == env);
  for n = 0 to 12 do
    let query = key n in
    let absent = match TemplateDeclarationIndex.template_lookup_list env query with None -> true | Some _ -> false in
    require "indexed freshness" (TemplateDirectEnvCheck.direct_freshb query env = absent)
  done;
  staged
let check_arithmetic_dependencies () =
  let open TemplateNatArithmeticEvaluator in
  let name id = MPfile [], Byte_string.of_string id in
  let add = name "Nat.add" and mul = name "Nat.mul" and pred = name "Nat.pred" in
  let base = [add, declaration 1; mul, declaration 2; pred, declaration 3] in
  let left = (name "Nat.add@1", declaration 4) :: base in
  let right = (name "Nat.add@2", declaration 5) :: base in
  let check env =
    let compare_candidate label get scan =
      require label (get env = scan env) in
    compare_candidate "addition scan" arithmetic_addition_dependency
      arithmetic_addition_dependency_reference;
    compare_candidate "multiplication scan" arithmetic_multiplication_dependency
      arithmetic_multiplication_dependency_reference;
    compare_candidate "predecessor scan" arithmetic_predecessor_dependency
      arithmetic_predecessor_dependency_reference in
  Stdlib.List.iter check [base; base; left; right; []; [add, declaration 6]];
  Gc.full_major ();
  Stdlib.List.iter check [right; left; base; []]

let () =
  check_arithmetic_dependencies ();
  let masks = PCUICToTemplateMovable.template_block_masks (key 9999) block in
  require "variance fixture has masks" (masks <> []);
  let versions = ref [[]] and env = ref [] in
  ignore (compare []);
  for i = 0 to 699 do
    let d = if i mod 19 = 0 then Env.InductiveDecl block else declaration i in
    env := (key (i mod 71), d) :: !env;
    versions := !env :: !versions;
    ignore (compare !env)
  done;
  let signature = completed_mutual_signature block in
  let staged = stage_completed !env in
  let masked = stage_arities !env (key 7) signature in
  let masked_reference = (key 7,Rocq_template_pending signature) :: reference_stage !env in
  let summary = template_summary_of !env in
  require "completed stage reuses summary" (staged_summary_of staged == summary);
  require "pending signature hides all old duplicates" (staged_completed_view masked = reference_view masked_reference);
  require "pending signature shadows indexed declarations"
    (staged_find masked (key 7) = Some (Rocq_template_pending (signature_no_variance signature)));
  require "pending signature does not remove completed variance or quotient entries"
    (staged_summary_of masked == summary);
  let fresh = stage_arities !env (key 99999) signature in
  require "fresh pending signature reuses completed tail" (staged_completed_view fresh == staged_completed_view staged);
  require "pending stage uses indexed completed lookup"
    (staged_completed_lookup fresh (key 8) = TemplateDeclarationIndex.template_lookup_list !env (key 8));
  require "absent name in pending stage" (staged_find fresh (key 99998) = None);
  let value = declaration 9010 in
  let replaced = Rocq_staged_push (key 7, Rocq_template_completed value, masked) in
  let expected_view = reference_view ((key 7,Rocq_template_completed value) :: masked_reference) in
  require "completed declaration above pending signature" (staged_completed_view replaced = expected_view);
  require "completed view shared" (staged_completed_view replaced == staged_completed_view replaced);
  require "lookup through a temporary completed declaration"
    (staged_completed_lookup replaced (key 7) = Some value);
  require "summary includes temporary completed declaration and unmasked base"
    (staged_summary_of replaced = template_summary_of ((key 7,value) :: !env));
  for i = 0 to 199 do
    let sibling = (key 7,declaration (10000+i)) :: !env in
    ignore (compare sibling);
    if i mod 9 = 0 then Gc.full_major ()
  done;
  Gc.full_major ();
  Stdlib.List.iter (fun env -> ignore(compare env)) !versions;
  Printf.printf "PASS environment preparation (%d reference, sharing and GC checks)\n" !checks
