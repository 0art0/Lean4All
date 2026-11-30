(* run 123 breakdown probe: the preparation alone (mutualisation, pre-environment, field tables, born table) *)
Time Definition prep_ok := Eval vm_compute in match @acc_prep orc_f true tt with Some _ => true | None => false end.
Print prep_ok.
