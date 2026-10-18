(* Distributed under the terms of the MIT license. *)
(** Simulation of direct Template application evaluation, including guarded fix unfolding. *)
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation.

Definition template_application_step
 (reduce infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort) Γ f args : option Ast.term :=
 match f, args with
 | Ast.tLambda _ _ body, a :: rest => reduce Γ (Ast.mkApps (Ast.subst0 [a] body) rest)
 | Ast.tFix ds idx, _ =>
   match template_unfold false ds idx with
   | Some (rarg, body) => match nth_error args rarg with
     | None => Some (Ast.mkApps f args)
     | Some arg => match infer Γ arg with
       | Some A => match sort_of Γ A with
         | Some s => if Sort.is_sprop s then Some (Ast.mkApps f args) else
           match reduce Γ arg with
           | Some arg' => let '(h, _) := AstUtils.decompose_app arg' in
             let args' := firstn rarg args ++ arg' :: skipn (S rarg) args in
             match h with
             | Ast.tConstruct _ _ _ => reduce Γ (Ast.mkApps body args')
             | _ => Some (Ast.mkApps f args') end
           | None => None end
         | None => None end
       | None => None end
     end
   | None => None end
 | _, _ => Some (Ast.mkApps f args)
 end.

Lemma template_whnf_application_next declarations universes n Γ f args :
 template_whnf declarations universes (S n) Γ (Ast.tApp f args) =
 match template_whnf declarations universes n Γ f with
 | Some h => let '(f', prefix) := AstUtils.decompose_app h in
   template_application_step (template_whnf declarations universes n)
     (template_infer declarations universes n) (template_sort declarations universes n)
     Γ f' (prefix ++ args)
 | None => None end.
Proof. reflexivity. Qed.

Definition template_replace_argument (a : app_annot) (value : term) :=
 mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) value.
Definition template_replace_spine args n a value :=
 firstn n args ++ template_replace_argument a value :: skipn (S n) args.

Lemma template_spine_selected_split {X} (args : list X) n a (selected : nth_error args n = Some a) :
 args = firstn n args ++ a :: skipn (S n) args.
Proof.
 transitivity (firstn n args ++ skipn n args).
 - symmetry. apply firstn_skipn.
 - now rw (annotated_skipn_nth args n a selected).
Qed.

Lemma template_replace_spine_selected args n a value (selected : nth_error args n = Some a) :
 nth_error (template_replace_spine args n a value) n = Some (template_replace_argument a value).
Proof.
 unfold template_replace_spine.
 assert (bound : n < #|args|) by (eapply nth_error_Some_length; exact selected).
 assert (prefix : #|firstn n args| = n) by (rw length_firstn Nat.min_l; lia).
 rw nth_error_app2; [lia|now rw prefix Nat.sub_diag].
Qed.

Lemma template_replace_spine_trans args n a value :
 map (fun a => trans a.(aa_arg)) (template_replace_spine args n a value) =
 firstn n (map (fun a => trans a.(aa_arg)) args) ++
   trans value :: skipn (S n) (map (fun a => trans a.(aa_arg)) args).
Proof.
 unfold template_replace_spine. rw map_app /= firstn_map skipn_map. reflexivity.
Qed.

Section Replacement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_replace_spine_conversion {Γ f args n a value A T}
 (typed : typing Σ Γ (mkApps f args) T) (selected : nth_error args n = Some a)
 (converted : cumulSpec0 typing Σ Γ Conv a.(aa_arg) value A) :
 cumulSpec0 typing Σ Γ Conv (mkApps f args)
   (mkApps f (template_replace_spine args n a value)) T.
Proof.
 pose proof (split := template_spine_selected_split args n a selected).
 assert (split_typed : typing Σ Γ (mkApps f (firstn n args ++ a :: skipn (S n) args)) T).
 { now rw -split. }
 pose proof (compared := ComputationalSoundness.mkApps_argument_comparison_sound wfΣ split_typed
   (fun B atB => conv_retarget (wfΣ := wfΣ) converted atB)).
 rw -split in compared. exact compared.
Qed.
End Replacement.

Section ApplicationHead.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations)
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

Lemma template_application_fix_origin_step {Γ ds idx args T raw}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (read : template_application_step head infer sort_of (trans_local Γ)
   (trans (tFix ds idx)) (map (fun a => trans a.(aa_arg)) args) = Some raw) :
 ∥ template_head_origin Σ Γ (mkApps (tFix ds idx) args) T raw ∥.
Proof.
 change (template_application_step head infer sort_of (trans_local Γ)
   (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) args) = Some raw) in read.
 cbn [template_application_step] in read. rw trans_unfold_fix in read.
 destruct (unfold_fix ds idx) as [[rarg body]|] eqn:unfolded; [|discriminate].
 cbn [option_map fst snd] in read. rw nth_error_map in read.
 destruct (nth_error args rarg) as [a|] eqn:selected.
 2: { cbn [option_map fst snd] in read. rw -(trans_mkApps (tFix ds idx) args) in read. injection read as <-.
      now apply template_head_origin_self. }
 cbn [option_map fst snd] in read.
 destruct (infer (trans_local Γ) (trans a.(aa_arg))) as [rawtype|] eqn:read_type; [|discriminate].
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [at_domain domain].
 destruct (readers _ _ _ _ at_domain read_type) as [[A [erased inferred]]].
 rw -erased in read.
 destruct (sort_of (trans_local Γ) (trans A)) as [s|] eqn:read_sort; [|discriminate].
 destruct (Sort.is_sprop s) eqn:irrelevant.
 - rw -(trans_mkApps (tFix ds idx) args) in read. injection read as <-. now apply template_head_origin_self.
 - destruct (head (trans_local Γ) (trans a.(aa_arg))) as [rawarg|] eqn:read_arg; [|discriminate].
   destruct (heads _ _ _ _ inferred read_arg) as [[value [erased_value converted]]].
   pose proof (atA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (replaced := template_replace_spine_conversion wfΣ typed selected converted).
   pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ replaced).2).
   pose proof (selected' := template_replace_spine_selected args rarg a value selected).
   rw -erased_value in read.
   rw -(template_replace_spine_trans args rarg a value) in read.
   destruct (AstUtils.decompose_app (trans value)) as [h values] eqn:decomposed.
   destruct h; try (
     rw -(trans_mkApps (tFix ds idx) _) in read; injection read as <-;
     sq; eexists; split; [reflexivity|exact replaced]).
   destruct (template_trans_constructor_inv wfΣ hInj atA decomposed)
     as [fields [shape arguments]]. subst value.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sA sortedA].
   destruct (sorts _ _ _ _ sortedA read_sort) as [sorted].
   assert (relevant : is_relevant typing Σ Γ A).
   { exists s. split; [exact sorted|]. destruct s; cbn in irrelevant; try discriminate; reflexivity. }
   assert (constructor : is_constructor rarg
       (map aa_arg (template_replace_spine args rarg a (tConstruct ind idx0 u fields))) = true).
   { unfold is_constructor. rw nth_error_map selected'. reflexivity. }
   pose proof (unfolding := cumul_fix typing Σ Γ Conv ds idx
     (template_replace_spine args rarg a (tConstruct ind idx0 u fields)) rarg body
     (template_replace_argument a (tConstruct ind idx0 u fields)) A T
     typed' unfolded constructor selected' atA relevant).
   rw -(trans_mkApps body _) in read.
   assert (to_body : cumulSpec0 typing Σ Γ Conv (mkApps (tFix ds idx) args)
       (mkApps body (template_replace_spine args rarg a (tConstruct ind idx0 u fields))) T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact replaced|exact unfolding]. }
   exact (template_head_origin_continue wfΣ universes n heads typed to_body read).
Qed.

Lemma template_application_spine_origin_step {Γ f args T raw}
 (typed : typing Σ Γ (mkApps f args) T) (nonempty : args <> [])
 (not_app : isApp f = false)
 (read : template_application_step head infer sort_of (trans_local Γ)
   (trans f) (map (fun a => trans a.(aa_arg)) args) = Some raw) :
 ∥ template_head_origin Σ Γ (mkApps f args) T raw ∥.
Proof.
 destruct args as [|a args]; [contradiction|].
 pose proof (prefix_typed := typed).
 change (typing Σ Γ (mkApps (mkApp a f) args) T) in prefix_typed.
 destruct (template_mkApps_components_typed prefix_typed) as [[C first_app] _].
 pose proof (function_typed := annotated_app_head first_app).
 pose proof (not_saturated := template_product_head_not_saturated wfΣ hInj function_typed).
 pose proof (supported := template_source_supported function_typed).
 destruct f as [i|ident|i es|s|na sa sb A B|na sa sb A B body|
   na sa b A body B|na sa sb A B f a'|kn inst|ind inst values|
   ind k inst values|ci p c brs|p inst pars s c|ds idx|ds idx|prim];
   try contradiction; try discriminate not_app;
   try (match type of typed with typing _ _ (mkApps ?f ?args) _ =>
     change (Some (Ast.mkApps (trans f) (map (fun a => trans a.(aa_arg)) args)) = Some raw) in read;
     rw -(trans_mkApps f args) in read; injection read as <-;
     now apply template_head_origin_self
   end).
 - change (head (trans_local Γ)
     (Ast.mkApps (Ast.subst0 [trans a.(aa_arg)] (trans body))
       (map (fun a => trans a.(aa_arg)) args)) = Some raw) in read.
   rw -(trans_subst body [a.(aa_arg)] 0)
     -(trans_mkApps (subst0 [a.(aa_arg)] body) args) in read.
   assert (beta : cumulSpec0 typing Σ Γ Conv
     (mkApps (tLambda na sa sb A B body) (a :: args))
     (mkApps (subst0 [a.(aa_arg)] body) args) T).
   { eapply (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ
       (mkApp a (tLambda na sa sb A B body)) (subst0 [a.(aa_arg)] body) args).
     - intros U atU. exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj atU).
     - exact typed. }
   exact (template_head_origin_continue wfΣ universes n heads typed beta read).
 - exact (template_application_fix_origin_step typed read).
Qed.

Theorem template_application_head_origin_step {Γ na sa sb A B f a T raw}
 (typed : typing Σ Γ (tApp na sa sb A B f a) T)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tApp na sa sb A B f a)) = Some raw) :
 ∥ template_head_origin Σ Γ (tApp na sa sb A B f a) T raw ∥.
Proof.
 remember (tApp na sa sb A B f a) as t eqn:source.
 destruct (decompose_app t) as [h args] eqn:decomposed.
 pose proof (rebuilt := decompose_app_inv decomposed).
 pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
 assert (nonempty : args <> []).
 { intro empty. subst args. cbn [mkApps] in rebuilt.
   rw -rebuilt source in not_app. discriminate. }
 rw rebuilt in typed |- *.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
 rw rebuilt (template_trans_application_spine h args not_app no_prefix nonempty)
   template_whnf_application_next in read. fold trans in read.
 destruct (head (trans_local Γ) (trans h)) as [rawhead|] eqn:read_head; [|discriminate].
 destruct (template_mkApps_components_typed typed) as [[C head_typed] _].
 destruct (heads _ _ _ _ head_typed read_head) as [[g [erased converted]]].
 pose proof (root_conversion := ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ h g args
   (fun U atU => conv_retarget (wfΣ := wfΣ) converted atU) T typed).
 destruct (decompose_app g) as [h' prefix] eqn:source_g.
 pose proof (rebuilt_g := decompose_app_inv source_g).
 rw rebuilt_g -mkApps_app in root_conversion.
 pose proof (new_typed := (cumul_typing wfΣ _ Conv _ _ _ root_conversion).2).
 pose proof (new_not_app := decompose_app_notApp _ _ _ source_g).
 assert (new_nonempty : prefix ++ args <> []).
 { intro empty. apply app_eq_nil in empty as [_ empty]. contradiction. }
 pose proof (new_no_prefix := template_application_spine_no_prefix wfΣ hInj new_nonempty new_typed).
 assert (raw_head : trans h' = template_origin_head h').
 { now rw (template_origin_trans h' new_not_app) new_no_prefix. }
 rw -erased (template_decompose_trans source_g) new_no_prefix /= -raw_head -map_app in read.
 destruct (template_application_spine_origin_step new_typed new_nonempty new_not_app read)
   as [[result [result_erased result_conversion]]].
 sq. exists result. split; [exact result_erased|].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact root_conversion|exact result_conversion].
Qed.
End ApplicationHead.
