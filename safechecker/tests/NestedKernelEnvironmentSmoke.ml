(* Force the extracted partial computation. The dummy argument occupies an
   erased proof position; it is not a Rocq definedness witness. A returned
   answer tests this execution only. A timeout is an incomplete check. *)
let execute computation = computation.Partial.value (Obj.repr ())

let failures = ref 0

let check label expected computation =
  let actual = match execute computation with
    | Datatypes.Some _ -> true | Datatypes.None -> false in
  if actual <> expected then (
    incr failures;
    Printf.printf "FAIL %s: expected %b, got %b\n%!" label expected actual)
  else Printf.printf "PASS %s\n%!" label

let run () =
  let open TemplateNestedKernelTests in
  check "nested environment: container field" true (nested_env_run nested_env_positive);
  check "nested environment: nested recursive container" true (nested_env_run nested_env_nested_container);
  check "nested environment: repeated container" true (nested_env_run nested_env_repeated);
  check "nested environment: negative field rejected" false (nested_env_run nested_env_negative);
  check "nested environment: ill-typed field rejected" false (nested_env_run nested_env_bad_type);
  check "nested environment: mutual nested recursion" true (nested_env_run nested_env_mutual);
  check "nested environment: distinct SProp proof parameters" true
    (nested_env_sprop_run nested_env_sprop_uniform);
  check "nested environment: nested recursive container" true (nested_env_run nested_env_nested_container);
  check "nested environment: dead local capture" true (nested_env_run nested_env_dead_capture);
  (* Nonuniform container parameters stay abstract when a container is opened
     (see TemplateNestedNonuniformCounterexample). *)
  check "nonuniform nesting: container prefix accepted" true (nested_env_run nested_nonuniform_good);
  check "nonuniform nesting: unsafe function change rejected" false (nested_env_run nested_nonuniform_bad);
  check "nonuniform nesting: safe data change accepted" true (nested_env_run nested_nonuniform_safe_environment);
  (* The argument of the container is an arity lift of a lambda that mentions
     the owner (TO_REVIEW.md 108). *)
  check "nested environment: arity lift at a container argument" true (nested_env_run nested_lift_argument);
  check "nested environment: arity lift at a container argument, with a parameter" true
    (nested_env_run nested_lift_parameter_argument);
  let open TemplateNestedKernelNonuniformTests in
  (* The dependent request response erases to Obj.t; this request's Rocq
     response type is bool. This cast is runtime extraction plumbing only. *)
  let generic : bool = Obj.obj (execute nested_nonuniform_generic) in
  if generic then (incr failures; Printf.printf "FAIL generic policy accepted unsafe nonuniform field\n%!")
  else Printf.printf "PASS generic policy rejects the unsafe field\n%!"
;
  Stdlib.List.iter (fun (label, expected, request) ->
    let actual : bool = execute request in
    if actual = expected then Printf.printf "PASS generic environment policy: %s\n%!" label
    else (incr failures; Printf.printf "FAIL generic environment policy: %s: expected %b, got %b\n%!" label expected actual))
    ["unsafe function change rejected", false, nested_nonuniform_bad_generic_environment;
     "valid container prefix accepted", true, nested_nonuniform_good_generic_environment;
     "safe data change accepted", true, nested_nonuniform_safe_generic_environment]
;
  let open TemplateUniformityPublicTests in
  check "nonuniform fixture passes direct core" true (uniform_direct_core_run uniform_nonuniform_environment);
  check "nonuniform fixture passes nested core" true (uniform_nested_core_run uniform_nonuniform_environment);
  Stdlib.List.iter (fun (label, runner) ->
    check (label ^ ": nonuniform suffix") true (runner uniform_nonuniform_environment);
    check (label ^ ": conservative zero prefix") true (runner uniform_zero_count);
    check (label ^ ": incorrect uniform prefix") false (runner uniform_wrong_count);
    check (label ^ ": count exceeds parameters") false (runner uniform_out_of_bounds);
    check (label ^ ": phantom-hidden neutral application") false (runner uniform_hidden_environment))
    ["direct uniformity", uniform_direct_run; "nested uniformity", uniform_nested_run]
 ;
  check "conservative box annotation is valid" true (uniform_nested_run uniform_conservative_box);
  check "nested opening obeys recorded count" false (uniform_nested_run uniform_limited_nesting);
  check "phantom-hidden fixture passes old core" true (uniform_nested_core_run uniform_hidden_environment)
;
  if !failures <> 0 then failwith (Printf.sprintf "%d environment checks failed" !failures)
