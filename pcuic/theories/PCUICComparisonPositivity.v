(* Distributed under the terms of the MIT license. *)
(** The production, proof-opaque comparison criterion and its structural
    stability instance. The proof follows conversion lookup weakening, so it
    is defined at the end of PCUICWeakeningEnvTyp without a dependency cycle. *)
From MetaRocq.PCUIC Require Export PCUICWeakeningEnvTyp.

(** Preserve the public qualified name without registering a second instance. *)
Definition comparison_positivity_stable :=
  @PCUICWeakeningEnvTyp.comparison_positivity_stable.
Arguments comparison_positivity_stable {cf gc gcc}.
