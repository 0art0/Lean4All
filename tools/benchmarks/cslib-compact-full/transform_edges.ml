open Ast
open Datatypes

let nat n =
  let rec build n result = if n = 0 then result else build (n - 1) (S result) in
  build n O

let rel n = cached_Rocq_tRel (nat n)
let sort = cached_Rocq_tSort Universes.Sort.type1
let binder = BasicAst.{binder_name = Rocq_nAnon; binder_relevance = Relevant}
let lambda body = cached_Rocq_tLambda binder sort body

let nest binder_count body =
  let rec go n body = if n = 0 then body else go (n - 1) (lambda body) in
  go binder_count body

let same context new_term reference_term =
  if not (TemplateSyntaxEquality.eqb_template_term new_term reference_term)
  then failwith ("mismatched term: " ^ context)

let inspect term depth =
  let k = nat depth in
  Stdlib.List.iter (fun amount ->
    let n = nat amount in
    same "lift" (lift n k term) (Reference_transforms.lift n k term)) [0; 1; 37];
  Stdlib.List.iter (fun replacements ->
    same "substitution" (subst replacements k term)
      (Reference_transforms.subst replacements k term))
    [[]; [sort]; [rel 1; rel 0]];
  if closedn k term <> Reference_transforms.closedn k term
  then failwith "mismatched closedness"

let () =
  let nested_app = cached_Rocq_tApp (cached_Rocq_tApp (rel 2) [sort]) [sort] in
  let empty_app = cached_Rocq_tApp sort [] in
  Stdlib.List.iter (fun term -> Stdlib.List.iter (inspect term) [0; 1; 2; 3; 65; 513])
    [nest 512 (rel 255); nest 257 (rel 512); nest 512 nested_app;
     nest 512 empty_app; nested_app; empty_app];
  print_endline "PASS deep binders, empty applications and nested application spines"
