(* Primitive types *)

From Stdlib Require Import Uint63 PrimFloat SpecFloat FloatOps ZArith HexadecimalString.
From MetaRocq.Utils Require Import bytestring MRString.
Local Open Scope bs.

Variant prim_tag :=
  | primInt
  | primFloat
  | primString
  | primArray.
From MetaRocq.Utils Require Import MRNoConfusion.

Derive NoConfusion for prim_tag.

Definition prim_tag_eqdec (x y : prim_tag) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

#[global] Instance prim_tag_EqDec : Classes.EqDec prim_tag := prim_tag_eqdec.
