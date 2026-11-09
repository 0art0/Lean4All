(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require NestedUniformParameters.
From MetaRocq.PCUIC Require Export PCUICAst.

(** The declaration-side certificate is independent of the choice of typed
    conversion. Instantiate it with the comparison relation used by the
    consuming checker or semantic development. *)
Module PCUICUniformParameters := NestedUniformParameters.NestedUniformParameters
  PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping PCUICConversion
  PCUICLookup PCUICGlobalMaps.
Export PCUICUniformParameters.
