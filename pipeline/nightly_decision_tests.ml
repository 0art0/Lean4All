(* Actual checked nightly prefix, not a synthetic arithmetic oracle. *)
open Ast
open TemplateNatWorkerRegistration
open TemplateNatWorkerEntryRegistration
let force p = p.Partial.value (Obj.repr ())
let require name condition = if not condition then failwith name
let () =
 let input = Sys.argv.(1) in
 let env = match force (LeanStream.import_lean_stream (Byte_string.read_snapshot input)) with
 | LeanTranslate.ImportOk env -> env | _ -> failwith "nightly import" in
 let rec before = function
 | [] -> failwith "missing string literal user"
 (* the prefix before the definition whose value is the string literal "≤"; the literal is a
    node of that definition, no longer a generated constant of its own *)
 | ((_,label),raw)::tail -> if Byte_string.to_string label="[\"LiteralLE\",\"value\"]@0" then tail,raw else before tail in
 let ds,raw = before env.Env.declarations in
 let prefix = {env with Env.declarations=ds} in
 let checked = match force (TemplateNestedKernel.run_template_nested_kernel_environment
   Driver.executable_template_guard true prefix) with
 | Some env -> env | None -> failwith "nightly predecessor kernel check" in
 let ds=checked.Env.declarations in
 let key name = fst (Stdlib.List.find (fun ((_,label),_) -> Byte_string.to_string label=name) ds) in
 require "minimal fixture must not supply legacy equality-decision helper"
  (not (Stdlib.List.exists (fun ((_,label),_) -> Byte_string.to_string label="[\"instDecidableEqBool\"]@0") ds));
 let ind={Kernames.inductive_mind=key "[\"Nat\"]@0";inductive_ind=Datatypes.O} in
 let boolean=TemplateNatWorkerEvaluator.arithmetic_worker_boolean_family ind in
 let ud=TemplateEnvWalk.raw_universes_decl raw in
 let prepared=TemplateDirectEnvCheck.direct_declaration_universes env.Env.universes
   (PCUICEnvUniverses.prepare_ambient_universes env.Env.universes) ud in
 let levels=TemplateDirectEnvCheck.direct_ext_levels env.Env.universes ud in
 let universes=TemplateConversion.template_prepared_universes prepared checked.Env.retroknowledge
   (TemplateConversion.template_summary_of (Obj.magic ds)) in
 let vs=TemplateDirectEnvCheck.direct_sortb true levels in
 let vi=TemplateDirectCheck.direct_prepared_instanceb levels prepared in
 let frame r=force (TemplateNatBooleanFrameValidation.arithmetic_validate_frame ds universes vs vi
   ind boolean r.registration_negate r.registration_positive r.registration_negative r.registration_frame) in
 Stdlib.List.iter (fun (name,quotient) ->
  let fn=Rocq_tConst (key name,[]) in
  let old=TemplateNatWorkerCandidates.arithmetic_worker_entry_candidate ind boolean fn quotient in
  let fresh=TemplateNatWorkerCandidates.arithmetic_worker_entry_candidate_in ds ind boolean fn quotient in
  require "legacy frame must fail on actual nightly representation" (frame old.entry_registration=None);
  require "record frame must typecheck and validate both Boolean branches" (frame fresh.entry_registration<>None);
  require "complete actual worker/entry equations must certify"
   (force (TemplateNatWorkerEntryRegistration.arithmetic_worker_entry_check ds universes vs vi ind boolean fresh)<>None);
  let forged={fresh with entry_registration={fresh.entry_registration with registration_frame=Rocq_tNat(ind,Z.zero)}} in
  require "a well-typed constant-zero frame must not certify"
   (force (TemplateNatWorkerEntryRegistration.arithmetic_worker_entry_check ds universes vs vi ind boolean forged)=None);
  let r=fresh.entry_registration in
  let wrong_bit=match r.registration_frame with
  | Rocq_tApp(head,[ty;p;Rocq_tApp(ctor,[p';_;proof]);yes;no]) ->
    Rocq_tApp(head,[ty;p;Rocq_tApp(ctor,[p';Rocq_tConstruct(boolean,Datatypes.O,[]);proof]);yes;no])
  | _ -> failwith "unexpected decision frame shape" in
  require "changing the Boolean data field must fail validation"
   (frame {r with registration_frame=wrong_bit}=None)
 ) ["[\"Nat\",\"div\"]@0",true;"[\"Nat\",\"modCore\"]@0",false];
 print_endline "PASS nightly decision frames (actual div/mod certificates, missing legacy helper, forged frames rejected)"
