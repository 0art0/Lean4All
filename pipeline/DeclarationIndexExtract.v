(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require TemplateDeclarationIndex TemplateLiteralIndex TemplateEnvironmentPreparationCorrect TemplateConversion TemplateStaged.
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

(** Each sharing instance computes its uniquely specified Rocq reference
    result. Typed weak tables distinguish temporary branches by exact identity. *)
Extract Inlined Constant TemplateConversion.template_equal_summary =>
  "(fun _ efficient -> efficient ())".
Extract Constant TemplateConversion.template_share_summary =>
  "let module Shared = Environment_preparation_cache.Make (Declaration_index_cache.Key) (struct type t = template_env_summary end) in Shared.share".
Extract Inlined Constant TemplateStaged.template_equal_completed =>
  "(fun _ efficient -> efficient ())".
Extract Constant TemplateStaged.template_share_completed =>
  "let module Shared = Environment_preparation_cache.Make (Declaration_index_cache.Key) (struct type t = template_staged_declarations end) in Shared.share".
Extract Inlined Constant TemplateStaged.template_equal_completed_view =>
  "(fun _ efficient -> efficient ())".
Extract Constant TemplateStaged.template_share_completed_view =>
  "let module Shared = Environment_preparation_cache.Make (struct type t = template_staged_declarations let equal a b = a == b let hash = function [] -> 0 | (name, _) :: _ -> Declaration_index_cache.hash_name name end) (struct type t = Ast.Env.global_declarations end) in Shared.share".
(** [template_fresh_by_index_exact] covers duplicate and shadowed names too. *)
Extract Constant TemplateDirectEnvCheck.direct_freshb =>
  "(fun name declarations -> match TemplateDeclarationIndex.template_shared_lookup declarations name with None -> true | Some _ -> false)".
