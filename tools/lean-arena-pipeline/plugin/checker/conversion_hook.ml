(* The elaborating checker's one computational conversion call, routed here
   by extract.sh so that the direct partial comparator can run on the same
   problems.

   METALEAN_CONVERSION selects what decides each problem:
     view     the certified isconv_term_view;
     partial  (default) isconv_template_split on the Template translation, falling
              back to the view when it answers None or times out;
     both     both run, the view decides; times and disagreements recorded.
   METALEAN_PARTIAL_TIMEOUT bounds one partial run, in seconds (default 10):
   the partial comparator is a partial function and may diverge.
   METALEAN_CONVERSION_LOG names a file receiving one line per problem. *)

open PCUICSafeConversion

type mode = View | Partial | Both

let mode =
  match Sys.getenv_opt "METALEAN_CONVERSION" with
  | Some "partial" -> Partial
  | Some "both" -> Both
  | Some "view" -> View
  | _ -> Partial

let partial_timeout =
  match Sys.getenv_opt "METALEAN_PARTIAL_TIMEOUT" with
  | Some s -> (try float_of_string s with _ -> 10.)
  | None -> 10.

let log =
  match Sys.getenv_opt "METALEAN_CONVERSION_LOG" with
  | Some f -> Some (open_out_gen [Open_append; Open_creat] 0o644 f)
  | None -> None

(* counters *)
let calls = ref 0
let view_time = ref 0.
let partial_time = ref 0.
let translate_time = ref 0.
let partial_true = ref 0
let partial_false = ref 0
let partial_none = ref 0
let partial_timeouts = ref 0
let partial_untranslatable = ref 0
let view_true = ref 0
let view_false = ref 0
let disagreements = ref 0
let view_max = ref 0.
let partial_max = ref 0.

let reset () =
  Stdlib.List.iter (fun r -> r := 0) [calls; partial_true; partial_false; partial_none;
    partial_timeouts; partial_untranslatable; view_true; view_false; disagreements];
  Stdlib.List.iter (fun r -> r := 0.) [view_time; partial_time; translate_time; view_max; partial_max]

let timed f =
  let t0 = Unix.gettimeofday () in
  let r = f () in
  (r, Unix.gettimeofday () -. t0)

exception Partial_timeout

let with_timeout seconds f =
  let fire _ = raise Partial_timeout in
  let old = Sys.signal Sys.sigalrm (Sys.Signal_handle fire) in
  let stop () =
    ignore (Unix.setitimer Unix.ITIMER_REAL { Unix.it_interval = 0.; it_value = 0. });
    Sys.set_signal Sys.sigalrm old in
  ignore (Unix.setitimer Unix.ITIMER_REAL { Unix.it_interval = 0.; it_value = seconds });
  match f () with
  | r -> stop (); Some r
  | exception Partial_timeout -> stop (); None
  | exception e -> stop (); raise e

(* The translated environment is rebuilt only when the checker moves to a
   new environment value. *)
let cached_env = ref None

let template_declarations (sigma : PCUICAst.PCUICEnvironment.global_env_ext) =
  let env = fst sigma in
  match !cached_env with
  | Some (e, decls) when e == env -> decls
  | _ ->
    let decls = PCUICToTemplate.trans_global_decls env.PCUICAst.PCUICEnvironment.declarations in
    cached_env := Some (env, decls); decls

type partial_answer = Answer of bool | Undecided | Timeout | Untranslatable

let run_partial sigma gamma t u a s =
  let (prepared, dt) = timed (fun () ->
    match template_declarations sigma with
    | None -> None
    | Some decls ->
      Some (decls,
            TemplateConversion.template_constraint_universes
              (PCUICAst.global_ext_constraints sigma),
            PCUICToTemplate.trans_local gamma,
            PCUICToTemplate.trans a, PCUICToTemplate.trans t, PCUICToTemplate.trans u)) in
  translate_time := !translate_time +. dt;
  match prepared with
  | None -> incr partial_untranslatable; (Untranslatable, 0.)
  | Some (decls, universes, gamma', a', t', u') ->
    let (answer, dt) = timed (fun () ->
      with_timeout partial_timeout (fun () ->
        (TemplateConversionTwoContexts.isconv_template_split decls universes gamma' a' s t' u')
          .Partial.value (Obj.magic ()))) in
    partial_time := !partial_time +. dt;
    (match log with
     | Some oc -> Printf.fprintf oc "partial-ended %d %.6f %s\n" !calls dt
                    (match answer with None -> "timeout" | Some None -> "none"
                     | Some (Some b) -> string_of_bool b); flush oc
     | None -> ());
    if dt > !partial_max then partial_max := dt;
    let answer = match answer with
      | None -> incr partial_timeouts; Timeout
      | Some None -> incr partial_none; Undecided
      | Some (Some true) -> incr partial_true; Answer true
      | Some (Some false) -> incr partial_false; Answer false in
    (answer, dt)

let run_view cf gc sigma gamma t u a s =
  let (result, dt) = timed (fun () ->
    PCUICSafeConversionComplete.isconv_term_view cf gc sigma gamma t u a s) in
  view_time := !view_time +. dt;
  if dt > !view_max then view_max := dt;
  (match result with ConvSuccess _ -> incr view_true | ConvError _ -> incr view_false);
  (result, dt)

let verdict = function ConvSuccess _ -> true | ConvError _ -> false

let rejection t u =
  ConvError { error_left = PCUICToTemplate.trans t; error_right = PCUICToTemplate.trans u;
              error_left_normal = PCUICNormalForms.Rocq_nfRel Datatypes.O;
              error_right_normal = PCUICNormalForms.Rocq_nfRel Datatypes.O }

let show = function
  | Answer b -> string_of_bool b | Undecided -> "none"
  | Timeout -> "timeout" | Untranslatable -> "untranslatable"

let record view (vt : float) partial (pt : float) =
  match log with
  | None -> ()
  | Some oc ->
    Printf.fprintf oc "%d view=%s %.6f partial=%s %.6f\n" !calls
      (match view with Some b -> string_of_bool b | None -> "-") vt
      (match partial with Some a -> show a | None -> "-") pt;
    flush oc

let isconv_term_view cf gc sigma gamma t u a s =
  incr calls;
  (match log with
   | Some oc -> Printf.fprintf oc "start %d %.3f\n" !calls (Unix.gettimeofday ()); flush oc
   | None -> ());
  match mode with
  | View ->
    let (result, vt) = run_view cf gc sigma gamma t u a s in
    record (Some (verdict result)) vt None 0.; result
  | Both ->
    let (result, vt) = run_view cf gc sigma gamma t u a s in
    let (answer, pt) = run_partial sigma gamma t u a s in
    (match answer with
     | Answer b when b <> verdict result -> incr disagreements
     | _ -> ());
    record (Some (verdict result)) vt (Some answer) pt; result
  | Partial ->
    let (answer, pt) = run_partial sigma gamma t u a s in
    match answer with
    | Answer true -> record None 0. (Some answer) pt; ConvSuccess (Obj.magic ())
    | Answer false -> record None 0. (Some answer) pt; rejection t u
    | _ ->
      let (result, vt) = run_view cf gc sigma gamma t u a s in
      record (Some (verdict result)) vt (Some answer) pt; result

let report () =
  let mode_name = match mode with View -> "view" | Partial -> "partial" | Both -> "both" in
  Printf.sprintf
    "MetaLean conversion [%s]: %d calls; view %d true %d false in %.6fs (max %.6fs); \
     partial %d true %d false %d none %d timeout %d untranslatable in %.6fs (max %.6fs), \
     translation %.6fs; %d disagreements. backend=split"
    mode_name !calls !view_true !view_false !view_time !view_max
    !partial_true !partial_false !partial_none !partial_timeouts !partial_untranslatable
    !partial_time !partial_max !translate_time !disagreements
