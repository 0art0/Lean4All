(* r118 diag18: per-component comparison of the arity of each old copy between the
   compiled copies (mvp_copies) and the copies of the born table (bsh_cps):
   1 sort, 2 number of captures, 3 capture types, 4 capture sorts, 5 number of indices,
   6 index types, 7 index sorts, 8 binder names.  First entry: (1000 + #old, [#bsh_cps]). *)
Section D18.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition vcode (a c : nested_body_view) : list nat :=
  (if eqb a.(nbv_sort) c.(nbv_sort) then [] else [1]) ++
  (if #|a.(nbv_captures)| =? #|c.(nbv_captures)| then [] else [2]) ++
  (if eqb (map nb_type a.(nbv_captures)) (map nb_type c.(nbv_captures)) then [] else [3]) ++
  (if eqb (map nb_sort a.(nbv_captures)) (map nb_sort c.(nbv_captures)) then [] else [4]) ++
  (if #|a.(nbv_indices)| =? #|c.(nbv_indices)| then [] else [5]) ++
  (if eqb (map nb_type a.(nbv_indices)) (map nb_type c.(nbv_indices)) then [] else [6]) ++
  (if eqb (map nb_sort a.(nbv_indices)) (map nb_sort c.(nbv_indices)) then [] else [7]) ++
  (if eqb (map nb_name (a.(nbv_captures) ++ a.(nbv_indices))) (map nb_name (c.(nbv_captures) ++ c.(nbv_indices))) then [] else [8]).
Definition vdet (b : mvp_bshared) : list (nat * list nat) :=
  let old := mvp_copies Σ kn tg md in
  (1000 + #|old|, [#|b.(bsh_cps)|]) ::
  filter (fun e => negb (is_nil e.2))
    (map (fun e : nat * (nested_body_view * nested_body_view) => (e.1, vcode e.2.1 e.2.2)) (idx (combine old b.(bsh_cps)))).
End D18.
Definition vdetu (P : PT) : list (nat * list nat) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @vdet ft d' kn tg md2 b.
