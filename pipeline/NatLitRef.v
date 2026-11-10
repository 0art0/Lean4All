(* Distributed under the terms of the MIT license. *)
(** * Plain extraction of [NatLit], the reference of the differential test

    This file does not require [NatLitExtract], so none of the Zarith directives
    applies: [natlit] and its operations extract through [N] as written.
    [natlit_tests.ml] compares the 19 realized functions of [NatLitExtract] with
    these on edge and random values. *)
From MetaRocq.Common Require NatLit.
From Stdlib Require Extraction ExtrOcamlBasic.

Set Extraction Output Directory "extracted_ref".
Extraction "natlit_ref.ml"
  NatLit.to_N NatLit.of_N NatLit.succ NatLit.add NatLit.sub NatLit.mul NatLit.div
  NatLit.modulo NatLit.gcd NatLit.land NatLit.lor NatLit.lxor NatLit.shiftl
  NatLit.shiftr NatLit.pow NatLit.eqb NatLit.leb NatLit.pred_view NatLit.bits
  NatLit.fits NatLit.succ_checked NatLit.nat_op_checked.
