(** Extraction of the Template checker to OCaml.

    Primitive integers, floats, strings and arrays are realized by the Rocq
    kernel's own implementations, so the extracted code links against
    [rocq-runtime.kernel]. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectInductiveCheck TemplateGuardSpecification TemplateDirectKernelEnvironment.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICUncheckedGuard TemplateDirectUnguardedGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString ExtrOCamlPArray.
Set Warnings "-extraction-opaque-accessed,-extraction-logical-axiom,-extraction-reserved-identifier".
Extraction Language OCaml.
Set Extraction Output Directory "out".
From MetaRocq.Common Require Import config Universes.
(** The direct checker runs the guard checker and the Template guard it is
    given, parameters as [checker_flags]. The extracted checker runs at the
    guard checker [accept_all_guard] (no guard condition, no obligations) with
    the Template guard [direct_unguarded_template_guard], which accepts every
    block; the checker still decides the syntactic restrictions [wf_fixpoint]
    and [wf_cofixpoint] ([template_recursive_guard], specified in
    [TemplateRecursiveWellformed]). *)

(** Export the direct checker, standalone partial comparison and translation
    helpers, universe constructors for the plugin's quoter, and checker flags. *)
Separate Extraction check_template_kernel_environment accept_all_guard
  direct_unguarded_template_guard
  config.sprop_checker_flags
  Universes.Universe.of_level Universes.Universe.succ Universes.Universe.from_kernel_repr
  Universes.LevelSetProp.of_list Universes.UContext.make Universes.UContext.make'
  Universes.AUContext.make Universes.UnivConstraint.make
  Universes.UnivConstraintSet.add Universes.UnivConstraintSet.empty Universes.Sort.type0
  isconv_template_split infer_template_conversion_split template_constraint_universes
  PCUICToTemplate.trans_local PCUICToTemplate.trans_global_decls.
