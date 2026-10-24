(* Distributed under the terms of the MIT license. *)
(* Construct untrusted trace data; the Rocq regression verifies every call. *)
open PFix
let calls = ref 0
let body = NestedPositivityExtraction.native_constructor_body
type trace = Ret | Call of trace * trace
let rec run tree = match tree with
 | Rocq_o_ret answer -> answer, Ret
 | Rocq_o_grd _ -> failwith "unexpected proof guard"
 | Rocq_o_rec (request, next) ->
   incr calls;
   let answer, called = run (body request) in
   let result, rest = run (next answer) in
   result, Call (called, rest)
let rec print_trace out = function
 | Ret -> output_char out '0'
 | Call (called, rest) ->
   print_trace out called; print_trace out rest; output_char out '1'
let rec run_all index = function
 | Datatypes.Rocq_nil -> []
 | Datatypes.Rocq_cons (request, rest) ->
   let result, trace = run (body request) in
   if not (Obj.obj result : bool) then
     failwith (Printf.sprintf "Constructor %d rejected" index);
   trace :: run_all (index + 1) rest
let () =
 let traces = run_all 0 NestedPositivityExtraction.native_constructor_requests in
 let out = open_out Sys.argv.(1) in
 output_string out {|(* Distributed under the terms of the MIT license. *)
(** Generated finite call traces, encoded in postfix order: 0 returns, 1 calls.
    Regenerate with tools/test-nested-positivity.py --generate-native-traces.
    The data is untrusted; NativeTests verifies it with trace_run_sound. *)
From MetaRocq.Utils Require Import utils.
Definition native_constructor_trace_data := [
|};
 Stdlib.List.iteri (fun index trace ->
   if index > 0 then output_string out ";\n";
   output_string out " \""; print_trace out trace; output_string out "\"%bs") traces;
 output_string out "\n].\n"; close_out out;
 Printf.printf "Generated %d constructor traces: %d calls\n" (Stdlib.List.length traces) !calls
