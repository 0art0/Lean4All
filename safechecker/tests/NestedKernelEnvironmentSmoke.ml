(* Force the extracted partial computation. The dummy argument occupies an
   erased proof position; it is not a Rocq definedness witness. A returned
   answer tests this execution only. A timeout is an incomplete check. *)
let execute computation = computation.Partial.value (Obj.repr ())

let check label expected computation =
  let actual = match execute computation with
    | Datatypes.Some _ -> true | Datatypes.None -> false in
  if actual <> expected then
    failwith (Printf.sprintf "%s: expected %b, got %b" label expected actual);
  Printf.printf "PASS %s\n%!" label

let run () =
  let open TemplateNestedKernelEnvironmentTests in
  check "nested environment: container field" true (nested_env_run nested_env_positive);
  check "nested environment: repeated container" true (nested_env_run nested_env_repeated);
  check "nested environment: negative field rejected" false (nested_env_run nested_env_negative);
  check "nested environment: ill-typed field rejected" false (nested_env_run nested_env_bad_type);
  check "nested environment: mutual nested recursion" true (nested_env_run nested_env_mutual);
  check "nested environment: distinct SProp proof parameters" true
    (nested_env_sprop_run nested_env_sprop_uniform)
