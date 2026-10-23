(* Distributed under the terms of the MIT license. *)

(** Abstract guard interface. Typing and conversion take a [GuardChecker] parameter *)
From MetaRocq.PCUIC Require Import PCUICAst.

Inductive FixCoFix : Type := Fix | CoFix.

Class GuardChecker := {
  guard : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop
}.

Definition fix_guard {gc : GuardChecker} := guard Fix.
Definition cofix_guard {gc : GuardChecker} := guard CoFix.
