(** Extraction of the Template checker to OCaml.

    Primitive integers, floats, strings and arrays are realized by the Rocq
    kernel's own implementations, so the extracted code links against
    [rocq-runtime.kernel]. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectInductiveCheck TemplateGuardSpecification TemplateDirectKernelEnvironment.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString ExtrOCamlPArray.
Set Warnings "-extraction-opaque-accessed,-extraction-logical-axiom,-extraction-reserved-identifier".
Extraction Language OCaml.
Set Extraction Output Directory "out".
From MetaRocq.Common Require Import config Universes.
(** The direct checker runs the Template guard it is given, a parameter as
    [checker_flags]. No guard checker is implemented yet, so the extracted
    checker currently runs with one accepting every block. *)
Definition unchecked_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ _ _ _ _ => true |}.

(** Export the direct checker, standalone partial comparison and translation
    helpers, universe constructors for the plugin's quoter, and checker flags. *)
Separate Extraction check_template_kernel_environment unchecked_template_guard
  config.sprop_checker_flags
  Universes.Universe.of_level Universes.Universe.succ Universes.Universe.from_kernel_repr
  Universes.LevelSetProp.of_list Universes.UContext.make Universes.UContext.make'
  Universes.AUContext.make Universes.UnivConstraint.make
  Universes.UnivConstraintSet.add Universes.UnivConstraintSet.empty Universes.Sort.type0
  isconv_template_split infer_template_conversion_split template_constraint_universes
  PCUICToTemplate.trans_local PCUICToTemplate.trans_global_decls.
