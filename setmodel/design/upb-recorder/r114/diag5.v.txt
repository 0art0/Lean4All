(* run 114: first failing sub-check of nested_constructor_validb on given copies. *)
Section Fv.
Context (src tg : kername) (mt : mutual_inductive_body) (no : nat).
Definition rtc (n : nat) (t : term) : nat :=
  (if closedn n t then 0 else 1) + (if no_ind_occ src t then 0 else 2) + (if no_ind_occ tg t then 0 else 4).
Definition rak (j : nat) (l : list term) : bool :=
  match nth_error mt.(ind_bodies) j with Some body => #|l| =? ind_realargs body | None => false end.
Definition rtl n l := fold_left (fun acc t => if acc =? 0 then rtc n t else acc) l 0.
Fixpoint fvc (n : nat) (v : nested_field_view) : nat * string :=
  match v with
  | nfv_constant t => (if rtc n t =? 0 then 0 else 100 + rtc n t, "")
  | nfv_recursive i args => let c := (if i <? no then 0 else 1) + (if rak i args then 0 else 2) + 10 * rtl n args in
      (if c =? 0 then 0 else 200 + c, "")
  | nfv_container ind _ _ caps ixs cp =>
      let c := (if ind.(inductive_mind) == src then 1 else 0) + (if rak (no + cp) (caps ++ ixs) then 0 else 2) + 10 * rtl n (caps ++ ixs) in
      (if c =? 0 then 0 else 300 + c, string_of_kername ind.(inductive_mind))
  | nfv_product _ _ _ A body => if rtc n A =? 0 then let (c, s) := fvc (S n) body in (if c =? 0 then 0 else 1000 + c, s) else (400 + rtc n A, "")
  end.
Fixpoint cvc (i n : nat) (v : nested_constructor_view) : list (nat * (nat * string)) :=
  match v with
  | ncv_result args => if rtl n args =? 0 then [] else [(99, (rtl n args, ""))]
  | ncv_argument _ _ _ f rest => let r := fvc n f in (if r.1 =? 0 then [] else [(i, r)]) ++ cvc (S i) (S n) rest
  end.
End Fv.
Definition fvdg (P : PT) (cps : list nat) : list (nat * string * list (string * list (nat * (nat * string)))) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  let no := #|b.(bsh_sh).(msh_origs)| in
  flat_map (fun p : nat * nested_body_view => let (i, bv) := p in
    if existsb (Nat.eqb i) cps then
      [(i, bv.(nbv_name), map (fun c : ident * nested_constructor_view => (c.1, cvc kn tg b.(bsh_mt) no 0 (mvp_npars md2) c.2)) bv.(nbv_constructors))]
    else []) (idx b.(bsh_cps)).
