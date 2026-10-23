(* export_tests.exe DIR: write [Inputs.export_tests], the quoted test
   environments printed by the extracted [print_env], to DIR/NAME.ndjson, and
   the manifest DIR/manifest, one line "NAME FLAGS VERDICT" per test, with
   FLAGS the checker flags (sprop or prop) and VERDICT the expected one. *)
let () =
  let dir = if Array.length Sys.argv > 1 then Sys.argv.(1) else "." in
  let s = Shell.of_bytestring in
  Out_channel.with_open_bin (Filename.concat dir "manifest") (fun manifest ->
      Stdlib.List.iter (fun (((name, flags), verdict), text) ->
          let path = Filename.concat dir (s name ^ ".ndjson") in
          Out_channel.with_open_bin path (fun oc -> Out_channel.output_string oc (s text));
          Printf.fprintf manifest "%s %s %s\n" (s name) (s flags) (s verdict);
          print_endline path)
        Inputs.export_tests)
