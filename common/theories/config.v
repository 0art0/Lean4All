(* Distributed under the terms of the MIT license. *)

(** Select exactly one propositional sort: [true] enables SProp and [false]
    enables proof-relevant Prop. Type universes are available in both modes. *)
Class checker_flags := {
  use_sprop : bool
}.

Definition sprop_checker_flags : checker_flags := {| use_sprop := true |}.
Definition prop_checker_flags : checker_flags := {| use_sprop := false |}.

Local Instance default_checker_flags : checker_flags := sprop_checker_flags.
Local Instance type_in_type : checker_flags := default_checker_flags.
Local Instance extraction_checker_flags : checker_flags := default_checker_flags.
