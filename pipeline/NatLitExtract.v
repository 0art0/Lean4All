(* Distributed under the terms of the MIT license. *)
(** Zarith realizations shared by the pipeline and standalone differential
    tests. Requiring this file installs the extraction directives; it does
    not extract a program or change the checker. *)
From MetaRocq.Common Require NatLit.
From Stdlib Require Extraction ExtrOcamlBasic.

(** Natural number literals as Zarith integers ([natlit_glue.ml]).  Each
    directive claims agreement with the Rocq definition through [N]
    ([NatLit.v]) on every input: [div x 0 = 0], [modulo x 0 = x], truncated
    [sub], [bits] is [N.size] ([Z.numbits]).  [natlit_tests.ml] compares
    them with the plain extraction of [NatLit]. [N], [positive] and [nat]
    extract as before. *)
Extract Inductive NatLit.natlit => "Z.t" [ "Natlit_glue.of_n" ] "Natlit_glue.case".
Extract Constant NatLit.to_N => "Natlit_glue.to_n".
Extract Constant NatLit.of_N => "Natlit_glue.of_n".
Extract Constant NatLit.succ => "Z.succ".
Extract Constant NatLit.add => "Z.add".
Extract Constant NatLit.sub => "Natlit_glue.sub".
Extract Constant NatLit.mul => "Z.mul".
Extract Constant NatLit.div => "Natlit_glue.div".
Extract Constant NatLit.modulo => "Natlit_glue.modulo".
Extract Constant NatLit.gcd => "Z.gcd".
Extract Constant NatLit.land => "Z.logand".
Extract Constant NatLit.lor => "Z.logor".
Extract Constant NatLit.lxor => "Z.logxor".
Extract Constant NatLit.shiftl => "Natlit_glue.shiftl".
Extract Constant NatLit.shiftr => "Natlit_glue.shiftr".
Extract Constant NatLit.pow => "Natlit_glue.pow".
Extract Constant NatLit.eqb => "Z.equal".
Extract Constant NatLit.leb => "Z.leq".
Extract Constant NatLit.pred_view => "Natlit_glue.pred_view".
Extract Constant NatLit.bits => "Natlit_glue.bits".
