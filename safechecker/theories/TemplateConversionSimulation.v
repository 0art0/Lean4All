(* Distributed under the terms of the MIT license. *)
(** Typed origins for the mutually recursive Template evaluator and reader. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** These are proof-side origins of successful computations. They retain the
    original subject; inferred type annotations need not match its caches. *)
Definition template_head_origin {cf : checker_flags} (Σ : global_env_ext) Γ t A raw : Type :=
  ∑ u, (trans u = raw) * cumulSpec0 typing Σ Γ Conv t u A.
Definition template_reader_origin {cf : checker_flags} (Σ : global_env_ext) Γ t raw : Type :=
  ∑ A, (trans A = raw) * typing Σ Γ t A.

Lemma template_trans_sort_inv t s : trans t = Ast.tSort s -> t = tSort s.
Proof.
  destruct t; cbn [trans]; try discriminate.
  - now intros [= ->].
  - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
  - destruct args; discriminate.
  - destruct args; discriminate.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma template_trans_product_inv t na A B : trans t = Ast.tProd na A B ->
  ∑ sa sb C D, (t = tProd na sa sb C D) * (trans C = A) * (trans D = B).
Proof.
  destruct t; cbn [trans]; try discriminate.
  - intros [= names domains codomains]. exists sA, sB, t1, t2.
    repeat split; try assumption. now rw names.
  - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
  - destruct args; discriminate.
  - destruct args; discriminate.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma template_decomposed_global_not_ordinary raw head args
  (decomposed : AstUtils.decompose_app raw = (head, args))
  (global : template_global_head head = true) :
  template_ordinary_application raw = false.
Proof.
  destruct raw; try reflexivity.
  cbn [AstUtils.decompose_app] in decomposed. injection decomposed as <- <-.
  cbn [template_ordinary_application]. now rw global.
Qed.

Section GlobalOrigins.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Saturated raw global spines have saturated typed source nodes. Typing
    excludes a source application whose function is such a global node. *)
Lemma template_trans_inductive_inv {Γ t T ind inst rawargs}
  (typed : typing Σ Γ t T)
  (decomposed : AstUtils.decompose_app (trans t) = (Ast.tInd ind inst, rawargs)) :
  ∑ args, (t = tInd ind inst args) * (map trans args = rawargs).
Proof.
  destruct t; cbn [trans] in decomposed; try discriminate.
  - pose proof (ordinary := template_source_application_origin wfΣ hInj typed).
    pose proof (global := template_decomposed_global_not_ordinary _ _ _ decomposed eq_refl).
    rw global in ordinary. discriminate.
  - destruct args; cbn [Ast.mkApps map AstUtils.decompose_app] in decomposed;
      injection decomposed as <- <- <-; eexists; split; reflexivity.
  - destruct args; discriminate.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma template_trans_constructor_inv {Γ t T ind k inst rawargs}
  (typed : typing Σ Γ t T)
  (decomposed : AstUtils.decompose_app (trans t) = (Ast.tConstruct ind k inst, rawargs)) :
  ∑ args, (t = tConstruct ind k inst args) * (map trans args = rawargs).
Proof.
  destruct t; cbn [trans] in decomposed; try discriminate.
  - pose proof (ordinary := template_source_application_origin wfΣ hInj typed).
    pose proof (global := template_decomposed_global_not_ordinary _ _ _ decomposed eq_refl).
    rw global in ordinary. discriminate.
  - destruct args; discriminate.
  - destruct args; cbn [Ast.mkApps map AstUtils.decompose_app] in decomposed;
      injection decomposed as <- <- <- <-; eexists; split; reflexivity.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.
End GlobalOrigins.

(** The head premise is the smaller-budget evaluator induction hypothesis.
    The argument spine itself is traversed structurally. *)
Section Spine.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Lemma template_apply_type_origin args : forall Γ f T C raw,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ f C ->
 template_apply_type head (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) = Some raw ->
 ∥ template_reader_origin Σ Γ (mkApps f args) raw ∥.
Proof.
 induction args as [|a args ih]; intros Γ f T C raw typed inferred computed.
 - cbn [template_apply_type] in computed. injection computed as <-.
   sq. exists C. split; [reflexivity|exact inferred].
 - cbn [template_apply_type map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [exposed|] eqn:found; [|discriminate].
   destruct exposed; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sorted].
   destruct (heads _ _ _ _ sorted found) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape dom] codom]]]]].
   subst H.
   pose proof (new_sorted := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_head : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact new_sorted|exact converted]. }
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
   destruct (template_mkApps_components_typed typed) as [[F prefix] _].
   pose proof (old_head := annotated_app_head prefix).
   pose proof (argument := annotated_app_argument prefix).
   pose proof (new_app := template_application_retyping wfΣ hInj old_head argument new_head).
   rw -codom -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) T (subst0 [a.(aa_arg)] B) raw typed new_app computed).
Qed.
End Spine.

Section ReaderStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.

Lemma template_exposed_reader_origin {Γ t A rawtype raw}
 (typed : typing Σ Γ t A)
 (read : infer (trans_local Γ) (trans t) = Some rawtype)
 (exposed : head (trans_local Γ) rawtype = Some raw) :
 ∥ template_reader_origin Σ Γ t raw ∥.
Proof.
 destruct (readers _ _ _ _ typed read) as [[C [erased inferred]]].
 rw -erased in exposed.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sorted].
 destruct (heads _ _ _ _ sorted exposed) as [[H [erasedH converted]]].
 sq. exists H. split; [exact erasedH|].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma template_sort_origin_step {Γ t A s}
 (typed : typing Σ Γ t A)
 (read : template_sort declarations universes (S n) (trans_local Γ) (trans t) = Some s) :
 ∥ typing Σ Γ t (tSort s) ∥.
Proof.
 change (match infer (trans_local Γ) (trans t) with
 | Some C => match head (trans_local Γ) C with
   | Some (Ast.tSort s) => Some s | _ => None end
 | None => None end = Some s) in read.
 destruct (infer (trans_local Γ) (trans t)) as [rawtype|] eqn:read_type; [|discriminate].
 destruct (head (trans_local Γ) rawtype) as [raw|] eqn:exposed; [|discriminate].
 destruct raw; try discriminate.
 injection read as <-.
 destruct (template_exposed_reader_origin typed read_type exposed) as [[C [erased inferred]]].
 apply template_trans_sort_inv in erased. subst C. now sq.
Qed.

Lemma template_application_reader_origin_step {Γ na sa sb A B f a T raw}
 (typed : typing Σ Γ (tApp na sa sb A B f a) T)
 (read : template_infer declarations universes (S n) (trans_local Γ)
    (trans (tApp na sa sb A B f a)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tApp na sa sb A B f a) raw ∥.
Proof.
 remember (tApp na sa sb A B f a) as t eqn:source.
 destruct (decompose_app t) as [h args] eqn:decomposed.
 pose proof (rebuilt := decompose_app_inv decomposed).
 assert (nonempty : args <> []).
 { intro empty. subst args. cbn [mkApps] in rebuilt.
   pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
   rw -rebuilt source in not_app. discriminate. }
 pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
 rw rebuilt in typed |- *.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
 rw rebuilt (template_trans_application_spine h args not_app no_prefix nonempty) in read.
 rw template_infer_next /template_infer_step in read.
 cbn -[template_infer template_whnf template_apply_type] in read.
 destruct (infer (trans_local Γ) (trans h)) as [rawtype|] eqn:read_head; [|discriminate].
 destruct (template_mkApps_components_typed typed) as [[C head_typed] _].
 destruct (readers _ _ _ _ head_typed read_head) as [[D [erased inferred]]].
 rw -erased in read.
 exact (template_apply_type_origin wfΣ hInj head heads args Γ h T D raw typed inferred read).
Qed.

Lemma template_case_reader_origin_step {Γ ci p c brs T raw}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (read : template_infer declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tCase ci p c brs) raw ∥.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md [id [declared [returned [old [side branches]]]]]]].
 rw template_infer_next /template_infer_step /= in read.
 destruct (infer (trans_local Γ) (trans c)) as [rawtype|] eqn:read_c; [|discriminate].
 destruct (head (trans_local Γ) rawtype) as [rawhead|] eqn:exposed; [|discriminate].
 destruct (AstUtils.decompose_app rawhead) as [h args] eqn:decomposed.
 destruct h; try discriminate.
 destruct (eqb ind ci.(ci_ind)) eqn:family; [|discriminate].
 apply ReflectEq.eqb_eq in family. subst ind.
 destruct (template_exposed_reader_origin old read_c exposed) as [[C [erased inferred]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sorted].
 assert (source_head : AstUtils.decompose_app (trans C) = (Ast.tInd ci.(ci_ind) u, args)).
 { now rw erased. }
 destruct (template_trans_inductive_inv wfΣ hInj sorted source_head) as [values [shape values_erased]].
 subst C args.
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 destruct (template_case_motive_from_exposed_head wfΣ hInj hNorm typed declared
   inferred block body) as [R [computed converted]].
 rw lookup skipn_map computed in read. injection read as <-.
 sq. exists R. split; [reflexivity|].
 eapply type_Cumul.
 - eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor.
 - exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
 - exact converted.
Qed.

Lemma template_projection_reader_origin_step {Γ p u pars s c T raw}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (read : template_infer declarations universes (S n) (trans_local Γ)
   (trans (tProj p u pars s c)) = Some raw) :
 ∥ template_reader_origin Σ Γ (tProj p u pars s c) raw ∥.
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [consistent [old rest]]]]]]].
 pose proof (read_original := read).
 rw template_infer_next /template_infer_step /= in read.
 destruct (infer (trans_local Γ) (trans c)) as [rawtype|] eqn:read_c; [|discriminate].
 destruct (head (trans_local Γ) rawtype) as [rawhead|] eqn:exposed; [|discriminate].
 destruct (AstUtils.decompose_app rawhead) as [h args] eqn:decomposed.
 destruct h; try discriminate.
 destruct (eqb ind p.(proj_ind)) eqn:family; [|discriminate].
 apply ReflectEq.eqb_eq in family. subst ind.
 destruct (template_exposed_reader_origin old read_c exposed) as [[C [erased inferred]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sc sorted].
 assert (source_head : AstUtils.decompose_app (trans C) = (Ast.tInd p.(proj_ind) u0, args)).
 { now rw erased. }
 destruct (template_trans_inductive_inv wfΣ hInj sorted source_head) as [values [shape values_erased]].
 subst C args.
 destruct (template_projection_retyping wfΣ hInj typed declared inferred) as [count result].
 destruct (readers _ _ _ _ old read_c) as [[D [erasedD inferredD]]].
 rw -erasedD in read_c exposed.
 pose proof (computed := template_infer_trans_projection wfΣ translated universes n
   (u := u) (pars := pars) (s := s) (v := u0) (args := values) declared count read_c ltac:(rw erased; exact exposed)).
 rw computed in read_original. injection read_original as <-.
 sq. eexists. split; [|exact result]. reflexivity.
Qed.

(** These premises are precisely the predecessor-fuel clauses of the mutual
    induction; no reader clause at the current budget is assumed. *)
Theorem template_reader_origin_step {Γ t T raw}
 (typed : typing Σ Γ t T)
 (read : template_infer declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_reader_origin Σ Γ t raw ∥.
Proof.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim];
   try contradiction.
 - destruct (template_typed_rel_lookup typed) as [d selected].
   destruct (template_rel_reader_sound wfΣ declarations universes n typed selected) as [computed result].
   rw computed in read. injection read as <-. sq. eexists. split; [|exact result]. reflexivity.
 - destruct (template_sort_reader_sound wfΣ declarations universes n typed) as [computed result].
   rw computed in read. injection read as <-. sq. eexists. split; [|exact result]. reflexivity.
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [cached relevance]]]]. cbn in cached. subst sx.
   change (match sort_of (trans_local Γ) (trans A) with
     | Some readA => match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
       | Some readB => Some (Ast.tSort (Sort.sort_of_product readA readB)) | None => None end
     | None => None end = Some raw) in read.
   destruct (sort_of (trans_local Γ) (trans A)) as [readA|] eqn:read_domain; [|discriminate].
   destruct (sort_of (trans_local (Γ ,, vass na sa A)) (trans B)) as [readB|] eqn:read_codom;
     [|discriminate].
   injection read as <-.
   destruct (sorts _ _ _ _ domain read_domain) as [domain_read].
   destruct (sorts _ _ _ _ codomain read_codom) as [codom_read].
   sq. exists (tSort (Sort.sort_of_product readA readB)). split; [reflexivity|].
   exact (template_product_retyping wfΣ hInj hNorm domain relevance codomain domain_read codom_read).
 - destruct (inversion_tLambda typed) as [judge [cached body]].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   change (option_map (Ast.tProd na (trans A))
     (infer (trans_local (Γ ,, vass na sa A)) (trans b)) = Some raw) in read.
   destruct (infer (trans_local (Γ ,, vass na sa A)) (trans b)) as [bodytype|] eqn:read_body;
     [|discriminate].
   destruct (readers _ _ _ _ body read_body) as [[C [erased inferred]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sc sorted].
   rw -erased in read. injection read as <-.
   sq. exists (tProd na sa sc A C). split; [reflexivity|].
   exact (template_lambda_retyping wfΣ hInj hNorm domain relevance cached body sorted inferred).
 - destruct (inversion_tLetIn typed) as [sb [judge [cached body]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   change (option_map (Ast.subst0 [trans a])
     (infer (trans_local (Γ ,, vdef na sa a A)) (trans b)) = Some raw) in read.
   destruct (infer (trans_local (Γ ,, vdef na sa a A)) (trans b)) as [bodytype|] eqn:read_body;
     [|discriminate].
   destruct (readers _ _ _ _ body read_body) as [[C [erased inferred]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sc sorted].
   rw -erased in read. cbn [option_map] in read.
   rw -(trans_subst C [a] 0) in read. injection read as <-.
   sq. exists (subst0 [a] C). split; [reflexivity|].
   exact (template_let_retyping wfΣ hInj hNorm domain relevance value cached body sorted inferred).
 - exact (template_application_reader_origin_step typed read).
 - destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
   destruct (template_constant_reader_sound wfΣ translated universes n typed declared) as [computed result].
   rw computed in read. injection read as <-. sq. eexists. split; [|exact result]. reflexivity.
 - destruct (template_inductive_reader_result wfΣ translated universes (S n) typed read) as [C result].
   sq. exists C. exact result.
 - destruct (template_constructor_reader_result wfΣ translated universes (S n) typed read) as [C result].
   sq. exists C. exact result.
 - exact (template_case_reader_origin_step typed read).
 - exact (template_projection_reader_origin_step typed read).
 - destruct (template_fix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
   destruct (complete n) as [computed result]. rw computed in read. injection read as <-.
   sq. eexists. split; [|exact result]. reflexivity.
 - destruct (template_cofix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
   destruct (complete n) as [computed result]. rw computed in read. injection read as <-.
   sq. eexists. split; [|exact result]. reflexivity.
Qed.

End ReaderStep.

Section ReadersFromHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Theorem template_readers_sound_of_heads
 (heads : forall fuel Γ t A raw, typing Σ Γ t A ->
   template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_head_origin Σ Γ t A raw ∥) :
 forall fuel,
 (forall Γ t A raw, typing Σ Γ t A ->
   template_infer declarations universes fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_reader_origin Σ Γ t raw ∥) /\
 (forall Γ t A s, typing Σ Γ t A ->
   template_sort declarations universes fuel (trans_local Γ) (trans t) = Some s ->
   ∥ typing Σ Γ t (tSort s) ∥).
Proof.
 intro fuel. induction fuel as [|n [readers sorts]].
 - split; intros Γ t A raw typed read; discriminate read.
 - split.
   + intros Γ t A raw typed read.
     exact (template_reader_origin_step wfΣ hInj hNorm translated universes n
       (heads n) readers sorts typed read).
   + intros Γ t A s typed read.
     exact (template_sort_origin_step wfΣ universes n (heads n) readers typed read).
Qed.
End ReadersFromHeads.

Section HeadSteps.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_head_origin Σ Γ t A raw ∥.

Lemma template_head_origin_continue {Γ t u A raw}
 (typed : typing Σ Γ t A) (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (read : template_whnf declarations universes n (trans_local Γ) (trans u) = Some raw) :
 ∥ template_head_origin Σ Γ t A raw ∥.
Proof.
 destruct (heads _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ converted).2 read)
   as [[v [erased next]]].
 sq. exists v. split; [exact erased|].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact converted|exact next].
Qed.

Lemma template_head_origin_self {Γ t A raw}
 (typed : typing Σ Γ t A) (same : trans t = raw) :
 ∥ template_head_origin Σ Γ t A raw ∥.
Proof. sq. exists t. split; [exact same|now apply cumul_Refl]. Qed.

(** Applications and eliminators have their own simulation clauses. All
    other supported source heads are either opaque or take one contraction. *)
Theorem template_head_origin_simple_step {Γ t A raw}
 (typed : typing Σ Γ t A)
 (simple : match t with tApp _ _ _ _ _ _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ => False | _ => True end)
 (read : template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_head_origin Σ Γ t A raw ∥.
Proof.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb X Y|na sa sb X Y b|
   na sa a X b Y|na sa sb X Y f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim];
   try contradiction.
 - destruct (template_typed_rel_lookup typed) as [d selected].
   destruct d.(decl_body) as [body|] eqn:defined.
   + rw (template_whnf_trans_local_definition declarations universes n Γ i d body selected defined) in read.
     eapply template_head_origin_continue; [exact typed| |exact read].
     eapply ComputationalSoundness.rel_step_comparison_sound; [exact wfΣ| |exact typed].
     now rw selected /= defined.
   + rw (template_whnf_trans_assumption declarations universes n Γ i d selected defined) in read.
     injection read as <-. now apply template_head_origin_self.
 - injection read as <-. now apply template_head_origin_self.
 - injection read as <-. now apply template_head_origin_self.
 - injection read as <-. now apply template_head_origin_self.
 - rw template_whnf_trans_let in read.
   eapply template_head_origin_continue; [exact typed| |exact read].
   exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
 - destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
   destruct cb.(cst_body) as [body|] eqn:defined.
   + rw (template_whnf_trans_constant wfΣ translated universes n Γ kn inst cb body declared defined) in read.
     eapply template_head_origin_continue; [exact typed| |exact read].
     exact (ComputationalSoundness.constant_step_comparison_sound wfΣ declared defined typed).
   + rw (template_whnf_trans_axiom wfΣ translated universes n Γ kn inst cb declared defined) in read.
     injection read as <-. now apply template_head_origin_self.
 - destruct n; destruct args; try discriminate read;
     injection read as <-; now apply template_head_origin_self.
 - destruct n; destruct args; try discriminate read;
     injection read as <-; now apply template_head_origin_self.
 - injection read as <-. now apply template_head_origin_self.
 - injection read as <-. now apply template_head_origin_self.
Qed.
End HeadSteps.

Lemma template_trans_cofix_spine_inv t rawds idx rawargs
 (decomposed : AstUtils.decompose_app (trans t) = (Ast.tCoFix rawds idx, rawargs)) :
 ∑ ds args, (t = mkApps (tCoFix ds idx) args) *
   (map template_erased_definition ds = rawds) *
   (map (fun a => trans a.(aa_arg)) args = rawargs).
Proof.
 destruct (decompose_app t) as [h args] eqn:source.
 pose proof (not_app := decompose_app_notApp _ _ _ source).
 rw (template_decompose_trans source) in decomposed.
 injection decomposed as heads arguments.
 destruct h; cbn [template_origin_head] in heads; try discriminate; try discriminate not_app.
 - injection heads as definitions index.
   subst idx. exists mfix, args. split; [split|].
   + exact (decompose_app_inv source).
   + exact definitions.
   + exact arguments.
 - destruct prim as [tag value]. destruct value; discriminate heads.
Qed.

Section ConstructorIndex.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_projection_constructor_index {Γ p u pars s ind k inst args T}
 (typed : typing Σ Γ (tProj p u pars s (tConstruct ind k inst args)) T)
 (same : ind = p.(proj_ind)) : k = 0.
Proof.
 subst ind.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
 destruct (inversion_tConstruct scrutinee)
   as [md' [id' [cd' [context [constructor rest']]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared)))
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 constructor))) as [<- <-].
 destruct (on_declared_projection (wfΣ := wfΣ) declared) as [[_ ctors] _].
 destruct constructor as [_ selected]. rw ctors in selected.
 destruct k; [reflexivity|]. destruct k; discriminate selected.
Qed.
End ConstructorIndex.

Section ProjectionHead.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.

Theorem template_projection_head_origin_step {Γ p u pars s c T raw}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tProj p u pars s c)) = Some raw) :
 ∥ template_head_origin Σ Γ (tProj p u pars s c) T raw ∥.
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
 rw template_whnf_projection_next in read. fold trans in read.
 destruct (head (trans_local Γ) (trans c)) as [rawc|] eqn:read_c; [|discriminate].
 destruct (heads _ _ _ _ scrutinee read_c) as [[c' [erased converted]]].
 pose proof (scrutinee' := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (congruence := ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ typed
   (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
 pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ congruence).2).
 destruct (AstUtils.decompose_app rawc) as [h args] eqn:decomposed.
 destruct h; try (injection read as <-; sq; exists (tProj p u pars s c'); split;
   [cbn [trans]; now rw erased|exact congruence]).
 - destruct (eqb ind p.(proj_ind)) eqn:family; [|discriminate].
   apply ReflectEq.eqb_eq in family. subst ind.
   assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tConstruct p.(proj_ind) idx u0, args)).
   { now rw erased. }
   destruct (template_trans_constructor_inv wfΣ hInj scrutinee' source_head)
     as [values [shape values_erased]]. subst c' args.
   pose proof (index := template_projection_constructor_index wfΣ typed' eq_refl). subst idx.
   rw nth_error_map in read.
   destruct (nth_error values (p.(proj_npars) + p.(proj_arg))) as [field|] eqn:selected;
     [|discriminate]. cbn [option_map] in read.
   pose proof (step := template_head_contraction_sound wfΣ hInj
     (template_head_constructor_projection Σ Γ p u pars s values u0 field selected) typed').
   assert (to_field : cumulSpec0 typing Σ Γ Conv (tProj p u pars s c) field T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
   exact (template_head_origin_continue wfΣ universes n heads typed to_field read).
 - assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tCoFix mfix idx, args)).
   { now rw erased. }
   destruct (template_trans_cofix_spine_inv c' _ _ _ source_head)
     as [ds [annotations [[shape definitions] arguments]]]. subst c' mfix args.
   rw trans_unfold_cofix in read.
   destruct (unfold_cofix ds idx) as [[rarg body]|] eqn:unfolded; [|discriminate].
   cbn [option_map] in read.
   rw -trans_mkApps in read.
   change (head (trans_local Γ) (trans (tProj p u pars s (mkApps body annotations))) = Some raw) in read.
   pose proof (step := ComputationalSoundness.cofix_projection_comparison_sound wfΣ typed' unfolded).
   assert (to_body : cumulSpec0 typing Σ Γ Conv (tProj p u pars s c)
       (tProj p u pars s (mkApps body annotations)) T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
   exact (template_head_origin_continue wfΣ universes n heads typed to_body read).
Qed.
End ProjectionHead.
