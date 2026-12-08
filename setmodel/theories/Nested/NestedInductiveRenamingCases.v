(* Distributed under the terms of the MIT license. *)
(** * Renaming global inductives: the syntax the typing rules compute

    Commutation of [nested_map_names f] with the constructions the typing and
    conversion rules compute from a declaration and a match: application
    spines, the predicate and branch contexts of a case, the branch types,
    the type of a match, iota, the projections of the irrelevant iota rule,
    and record eta.  Everything here is pure syntax. *)
(* The lemmas moved to [MetaRocq.SafeChecker.PCUICNestedRenamingCases]
   (they only depend on pcuic); re-exported under the same names. *)
From MetaRocq.SetModel Require Export NestedInductiveRenaming.
From MetaRocq.SafeChecker Require Export PCUICNestedRenamingCases.
