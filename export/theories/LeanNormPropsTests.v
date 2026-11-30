(* Distributed under the terms of the MIT license. *)
(** * Tests of [LeanNormProps]

    The two kinds of input that [canon_x] refuses so that
    [resolve_lfile_of] holds ([LeanNorm.lean_readable]: the names that
    [resolve] reserves, including the recursor name of an inductive
    without recursors, are unique, and recursors are named after their
    inductive, after [canon_name]): [resolve] accepts them, but their
    normal form would not be read back.  And the assumptions of the
    theorems. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanNorm LeanNormProps.
Import ListNotations.
Local Open Scope bs_scope.

Definition type1 : xexpr := XSort (LvSucc LvZero).

Definition ind_named (n : lean_name) (recs : list xrec) : xdecl :=
  XDInd {| xi_name := n; xi_univs := []; xi_type := type1; xi_nparams := 0; xi_nindices := 0;
           xi_recursive := false; xi_ctors := []; xi_recs := recs |}.

Definition axiom_named (n : lean_name) : xdecl :=
  XDConst {| xc_name := n; xc_univs := []; xc_type := type1; xc_body := None; xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HOpaque  |}.

(** An inductive [A] without recursor and an axiom whose one component
    is ["A.rec"]: [resolve] reserves [A.rec] (the components [A], [rec])
    for the recursor of [A], which renders differently from the axiom's
    name, but the normal form of the axiom's name is [A.rec]. *)
Definition clash_rec : list xdecl := [ind_named [NStr "A"] []; axiom_named [NStr "A.rec"]].

Example clash_rec_resolves : resolve (lfile_of clash_rec) = IOk clash_rec.
Proof. vm_compute. reflexivity. Qed.

Example clash_rec_no_normal_form : canon_x clash_rec = None.
Proof. vm_compute. reflexivity. Qed.

Example clash_rec_explain :
  canon_x_explain clash_rec = "the name [""A"",""rec""] (after canon_name) is that of a declaration and of the " ^
    "recursor of an inductive without recursors".
Proof. vm_compute. reflexivity. Qed.

(** An inductive whose name is the one empty component: its normal form
    is the anonymous name, that of its recursor [[""; "rec"]], which is
    not the anonymous name followed by [rec]. *)
Definition empty_rec : xrec :=
  {| xrec_name := [NStr ""; NStr "rec"]; xrec_univs := []; xrec_type := type1; xrec_rules := [];
     xrec_nparams := 0; xrec_nindices := 0; xrec_nmotives := 1; xrec_nminors := 0 |}.

Definition empty_name : list xdecl := [ind_named [NStr ""] [empty_rec]].

Example empty_name_resolves : resolve (lfile_of empty_name) = IOk empty_name.
Proof. vm_compute. reflexivity. Qed.

Example empty_name_no_normal_form : canon_x empty_name = None.
Proof. vm_compute. reflexivity. Qed.

Example empty_name_explain :
  canon_x_explain empty_name = "[]: a recursor not named after its inductive (after canon_name)".
Proof. vm_compute. reflexivity. Qed.

(** [Quot.sound] is an ordinary axiom: [resolve] reads it back. *)
Example sound_resolves :
  resolve (lfile_of [axiom_named [NStr "Quot"; NStr "sound"]]) = IOk [axiom_named [NStr "Quot"; NStr "sound"]].
Proof. vm_compute. reflexivity. Qed.
