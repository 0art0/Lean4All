(* Distributed under the terms of the MIT license. *)
(** Completed generic validation of already checked constructor types supplies
    the specialization compiler's generic certificate. Neither this pass nor
    candidate emission proves generated declaration typing or a set model. The
    existing production checker and its proof-opaque policy are unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PartialFixpoint TemplateConversionFoundations
 TemplateNestedGenericBlock TemplateNestedGenericPositivity TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 PCUICNestedPositivityInitialSignature PCUICNestedPositivitySaturation PCUICNestedPositivityConstructorShape.
From MetaRocq.SetModel Require Import NestedGenericPositivity NestedGenericExpansion NestedGenericReflection NestedGenericCompilation.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition generic_block_input md :=
 map (fun body => map (fun cd => trans cd.(cstr_type)) body.(ind_ctors)) md.(ind_bodies).
Section Checking.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : forall universes, ∥ Property1 (Σ.1,universes) ∥)
 (hHeads : forall universes, ∥ DeclarativeNeutralInjectivity (Σ.1,universes) ∥)
 (kn : kername) (md : mutual_inductive_body)
 (wfAr : wf (arities_env Σ kn md)) (fresh : lookup_env Σ kn = None)
 (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Lemma generic_checked_constructor_sound i body indices cd sorts
 (checked : on_constructor (lift_typing typing) Σ kn md i body indices cd sorts)
 (accepted : template_nested_generic declarations kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies))
   (nt_constructor [] 0 (mkInd kn i) (abstract_ind_instance md) false (trans cd.(cstr_type))) ↦ true) :
 ∥ generic_positive_constructor Σ kn md i [] cd.(cstr_type) ∥.
Proof.
 destruct (on_ctype checked) as [_ [s [typed relevance]]].
 eapply (template_nested_generic_constructor_reflected wfΣ hInj hHeads declarations translated kn md
   i [] cd.(cstr_type) (nested_declared_signature (arities_env Σ kn md).1)).
 - exact (subject_closed (wfΣ := wfAr) typed).
 - exact (nested_typed_head_saturated wfAr typed).
 - exact (nested_arities_symbolic_signature wfΣ kn md wfAr fresh).
 - rw (cstr_eq checked). apply nested_constructor_telescope_products,
     nested_constructor_telescope_products. constructor.
 - exact accepted.
Qed.
Lemma generic_checked_constructors_sound i body indices constructors sorts
 (checked : All2 (on_constructor (lift_typing typing) Σ kn md i body indices) constructors sorts)
 (accepted : template_nested_generic_constructors declarations kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) i (map (fun cd => trans cd.(cstr_type)) constructors) ↦ true) :
 ∥ All (fun cd => generic_positive_constructor Σ kn md i [] cd.(cstr_type)) constructors ∥.
Proof.
 induction checked as [|cd us cds uss first rest IH]; [apply sq; constructor|].
 apply nested_partial_bind_inv in accepted as [[|] [head tail]].
 - destruct (generic_checked_constructor_sound _ _ _ _ _ first head) as [positive].
   destruct (IH tail) as [remaining]. apply sq; now constructor.
 - destruct tail as [defined impossible]. discriminate (impossible defined).
Qed.
Lemma generic_checked_bodies_sound start bodies
 (checked : Alli (on_ind_body (lift_typing typing) Σ kn md) start bodies)
 (accepted : template_nested_generic_bodies declarations kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) start
   (map (fun body => map (fun cd => trans cd.(cstr_type)) body.(ind_ctors)) bodies) ↦ true) :
 ∥ Alli (fun i body => All (fun cd => generic_positive_constructor Σ kn md i [] cd.(cstr_type))
     body.(ind_ctors)) start bodies ∥.
Proof.
 induction checked as [start|start body bodies first rest IH]; [apply sq; constructor|].
 apply nested_partial_bind_inv in accepted as [[|] [head tail]].
 - destruct (generic_checked_constructors_sound _ _ _ _ _ (onConstructors first) head) as [positive].
   destruct (IH tail) as [remaining]. apply sq; now constructor.
 - destruct tail as [defined impossible]. discriminate (impossible defined).
Qed.
Theorem generic_checked_block_sound
 (checked : on_inductive (lift_typing typing) Σ kn md)
 (accepted : template_nested_generic_block declarations kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) (generic_block_input md) ↦ true) :
 ∥ generic_block_positive Σ kn md ∥.
Proof. exact (generic_checked_bodies_sound _ _ (onInductives checked) accepted). Qed.
End Checking.

From MetaRocq.PCUIC Require Import PCUICGlobalEnv.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment.
(** No generic-positivity certificate is an input to this interface. Checked
    source declarations and a completed validation supply it constructively,
    under the same kernel resources used by the existing reflection proofs. *)
Theorem generic_validate_and_compile {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect} (base : global_env) (wfbase : wf base)
 (kernel : direct_kernel_assumptions) (owner target : kername)
 (md : mutual_inductive_body) (u : Instance.t) (protected : nat -> nat -> bool)
 (fresh : fresh_global owner base.(declarations))
 (universes : on_udecl base.(universes) md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (base,md.(ind_universes)) owner md)
 (raw_declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls base.(declarations) = Some raw_declarations)
 (accepted : template_nested_generic_block raw_declarations owner (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies)) (generic_block_input md) ↦ true) :
 ∥ generic_compilation_candidate (base,md.(ind_universes)) owner target md u protected ∥.
Proof.
 assert (staged : wf (arities_env (base,md.(ind_universes)) owner md)).
 { destruct base as [univs decls retro]. destruct wfbase as [wu wd].
   exact (wf_arities_env wu wd fresh universes checked). }
 assert (missing : lookup_env base owner = None).
 { now apply fresh_global_iff_lookup_global_None. }
 assert (heads : forall universes, ∥ DeclarativeNeutralInjectivity (base,universes) ∥).
 { intro levels. destruct (kernel_comparison kernel (base,levels) wfbase) as [comparison].
   exact (sq (comparison_neutral_injectivity comparison)). }
 destruct (generic_checked_block_sound (Σ := (base,md.(ind_universes))) wfbase
   (fun levels => kernel_injectivity kernel (base,levels) wfbase) heads
   owner md staged missing raw_declarations translated checked accepted) as [positive].
 apply sq. exact (generic_compile_checked_block base wfbase owner target md u protected
   fresh universes checked positive).
Qed.
