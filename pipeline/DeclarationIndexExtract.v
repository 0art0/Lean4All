(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require TemplateDeclarationIndex.
From Stdlib Require Extraction.

(** The selected AVL lookup is proved pointwise equal to the list reference.
    Sharing is an extraction/runtime optimization, like the existing immutable
    bytestring carrier: it only reuses an index computed by the Rocq code. *)
Extract Inlined Constant TemplateDeclarationIndex.template_equal_lookup =>
  "(fun _ indexed -> indexed)".
Extract Constant TemplateDeclarationIndex.template_share_index =>
  "Declaration_index_cache.share".
