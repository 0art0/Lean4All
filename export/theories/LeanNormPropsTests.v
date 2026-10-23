(* Distributed under the terms of the MIT license. *)
(** * Tests of [LeanNormProps]

    The two kinds of input that [canon_x] refuses so that
    [resolve_lfile_of] holds ([LeanNorm.lean_readable]: the names that
    [resolve] reserves, including the recursor name of an inductive
    without recursors, are unique, and recursors are named after their
    inductive, after [canon_name]): [resolve] accepts them, but their
    normal form would not be read back.  A declaration named like
    [Quot.sound] (after [canon_name]) has no normal form either:
    [resolve] declines [Quot.sound].  And the assumptions of the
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
  XDConst {| xc_name := n; xc_univs := []; xc_type := type1; xc_body := None; xc_theorem := false |}.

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

(** An axiom whose one component is ["Quot.sound"]: [resolve] reads it
    (the declined name is [Quot.sound], two components), but its normal
    form is [Quot.sound]. *)
Definition one_sound : list xdecl := [axiom_named [NStr "Quot.sound"]].

Example one_sound_resolves : resolve (lfile_of one_sound) = IOk one_sound.
Proof. vm_compute. reflexivity. Qed.

Example one_sound_no_normal_form : canon_x one_sound = None.
Proof. vm_compute. reflexivity. Qed.

Example one_sound_explain :
  canon_x_explain one_sound = "the name [""Quot"",""sound""] (after canon_name) is declared, and Quot.sound is declined".
Proof. vm_compute. reflexivity. Qed.

Example sound_declined : resolve (lfile_of [axiom_named quot_sound_name]) = IDecline quot_sound_msg.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions resolve_lfile_of_gen.
Print Assumptions print_lfile_of_inj.
Print Assumptions canon_x_idem.
Print Assumptions norm_xlev_idem.
Print Assumptions resolve_lfile_of.
Print Assumptions norm_lean_idem.
Print Assumptions norm_lean_resolve.
Print Assumptions lfile_of_inj.
Print Assumptions canon_name_idem.
Print Assumptions contract_idem.
Print Assumptions nat_chain_fixed.
Print Assumptions sort_by_idem.
Print Assumptions order_rules_idem.
Print Assumptions rename_idem.
