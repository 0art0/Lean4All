Time Definition o_hit := Eval vm_compute in forallb (fun p => uo p.1 p.2) NEW.
Time Definition o_miss := Eval vm_compute in #|filter (fun p => uo p.2 p.1) NEW|.
Time Definition o_hit10 := Eval vm_compute in forallb (fun _ => forallb (fun p => uo p.1 p.2) NEW) (seq 0 10).
Print o_hit. Print o_miss. Print o_hit10.
