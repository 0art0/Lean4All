(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require TemplateDeclarationIndex TemplateLiteralIndex.
From Stdlib Require Extraction.

(** The selected AVL lookup is proved pointwise equal to the list reference.
    Sharing is an extraction/runtime optimization, like the existing immutable
    bytestring carrier: it only reuses an index computed by the Rocq code. *)
Extract Inlined Constant TemplateDeclarationIndex.template_equal_lookup =>
  "(fun _ indexed -> indexed)".
Extract Constant TemplateDeclarationIndex.template_share_index =>
  "Declaration_index_cache.share".

(** [template_literal_lookup_index] proves this specialization agrees with
    literal metadata's original list lookup, including shadowed/temporary
    declarations.  Reuse the same extracted Rocq index, not a new oracle. *)
Extract Constant MetaRocq.Template.TemplateNatRegistration.literal_lookup =>
  "TemplateDeclarationIndex.template_shared_lookup".
