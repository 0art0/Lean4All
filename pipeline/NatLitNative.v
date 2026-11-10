(* Distributed under the terms of the MIT license. *)
(** Standalone native extraction for the carrier differential tests. The
    reference extraction deliberately does not import [NatLitExtract]. *)
From MetaRocq.Pipeline Require NatLitExtract.
From MetaRocq.Common Require NatLit.
From Stdlib Require Extraction ExtrOcamlBasic.

Set Extraction Output Directory "extracted_natlit".
Separate Extraction
  NatLit.to_N NatLit.of_N NatLit.succ NatLit.add NatLit.sub NatLit.mul NatLit.div
  NatLit.modulo NatLit.gcd NatLit.land NatLit.lor NatLit.lxor NatLit.shiftl
  NatLit.shiftr NatLit.pow NatLit.eqb NatLit.leb NatLit.pred_view NatLit.bits
  NatLit.fits NatLit.succ_checked NatLit.nat_op_checked.
