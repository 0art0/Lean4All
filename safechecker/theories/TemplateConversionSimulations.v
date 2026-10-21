(* Distributed under the terms of the MIT license. *)
(** Telescopes, projections, spines, syntactic comparison and the simulation of evaluation.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTelescope] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICSubstitution PCUICClosedTyp PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations.
From Stdlib Require ssreflect ssrbool Lia.
From Equations.Prop Require DepElim.
Module TemplateConversionTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Interpreting declared telescopes in the direct reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICSubstitution PCUICClosedTyp PCUICConversionBoundary PCUICTelescopeWf.
Import PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Local Lemma template_trans_subst_single t a :
  Ast.subst0 [trans a] (trans t) = trans (subst0 [a] t).
Proof. symmetry. exact (trans_subst t [a] 0). Qed.

(** Proof-side result of reading a telescope, outermost declaration first.
    A reader with no remaining arguments retains any trailing let-bindings. *)
Fixpoint template_source_telescope (tel : context) (s : sort) (T : term)
  (σ args : list term) : option term :=
  match args with
  | [] => Some (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
  | a :: rest => match tel with
    | [] => None
    | d :: tel => match d.(decl_body) with
      | Some body => template_source_telescope tel s T (subst0 σ body :: σ) args
      | None => template_source_telescope tel s T (a :: σ) rest
      end
    end
  end.

(** The first head exposure can spend fuel traversing lets. Subsequent
    exposures retain the original budget of the spine reader. *)
Definition template_apply_type_first
  (first next : Ast.Env.context -> Ast.term -> option Ast.term) Γ A args :=
  match args with
  | [] => Some A
  | a :: args => match first Γ A with
    | Some (Ast.tProd _ _ B) => template_apply_type next Γ (Ast.subst0 [a] B) args
    | _ => None
    end
  end.

Lemma template_apply_type_first_same head Γ A args :
  template_apply_type_first head head Γ A args = template_apply_type head Γ A args.
Proof. destruct args; reflexivity. Qed.

Lemma template_source_telescope_total tel : forall s T σ args τ,
  make_context_subst tel args σ = Some τ ->
  {C : term & template_source_telescope tel s T σ args = Some C}.
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args τ complete.
  - destruct args; [eexists; reflexivity|discriminate].
  - destruct args as [|a args]; [eexists; reflexivity|].
    exact (ih s T (subst0 σ body :: σ) (a :: args) τ complete).
  - destruct args as [|a args]; [eexists; reflexivity|].
    exact (ih s T (a :: σ) args τ complete).
Qed.

Lemma template_source_telescope_compute declarations universes tel :
  forall s T σ args C first next Γ,
  template_source_telescope tel s T σ args = Some C ->
  #|tel| < first -> #|tel| < next ->
  template_apply_type_first (template_whnf declarations universes first)
    (template_whnf declarations universes next) (trans_local Γ)
    (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args) = Some (trans C).
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args C first next Γ computed first_bound next_bound; cbn in first_bound, next_bound.
  - destruct args; [injection computed as <-; reflexivity|discriminate].
  - destruct args as [|a args]; [injection computed as <-; reflexivity|].
    destruct first as [|first]; [lia|].
    cbn [List.rev]. rw it_mkProd_or_LetIn_app.
    unfold it_mkProd_or_LetIn at 1. cbn.
    rw trans_subst. cbn [trans Ast.subst template_apply_type_first map].
    cbn [template_whnf]. rw -(trans_subst body σ 0) template_trans_subst_single.
    change (template_apply_type_first (template_whnf declarations universes first)
      (template_whnf declarations universes next) (trans_local Γ)
      (trans ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := subst0 σ body}))
      (map trans (a :: args)) = Some (trans C)).
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0).
    exact (ih s T (subst0 σ body :: σ) (a :: args) C first next Γ computed ltac:(lia) ltac:(lia)).
  - destruct args as [|a args]; [injection computed as <-; reflexivity|].
    destruct first as [|first]; [lia|].
    cbn [List.rev]. rw it_mkProd_or_LetIn_app.
    unfold it_mkProd_or_LetIn at 1. cbn.
    rw trans_subst. cbn [trans Ast.subst template_apply_type_first map].
    cbn [template_whnf].
    rw -(trans_subst (it_mkProd_or_LetIn (List.rev tel) s T) σ 1) template_trans_subst_single.
    rw -template_apply_type_first_same.
    rw /subst1 -(subst_app_simpl [a] σ 0).
    exact (ih s T (a :: σ) args C next next Γ computed ltac:(lia) ltac:(lia)).
Qed.

(** A successful finite traversal already has the prescribed source result.
    Fuel bounds are needed for existence, but not for this uniqueness result. *)
Lemma template_source_telescope_result declarations universes tel :
  forall s T σ args C first next Γ raw,
  template_source_telescope tel s T σ args = Some C ->
  template_apply_type_first (template_whnf declarations universes first)
    (template_whnf declarations universes next) (trans_local Γ)
    (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args) = Some raw ->
  trans C = raw.
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args C first next Γ raw computed read.
  - destruct args; [injection computed as <-; now injection read|discriminate computed].
  - destruct args as [|a args]; [injection computed as <-; now injection read|].
    destruct first as [|first]; [discriminate read|].
    cbn [List.rev] in read. rw it_mkProd_or_LetIn_app in read.
    unfold it_mkProd_or_LetIn at 1 in read. cbn in read.
    rw trans_subst in read. cbn [trans Ast.subst template_apply_type_first map] in read.
    cbn [template_whnf] in read.
    rw -(trans_subst body σ 0) template_trans_subst_single in read.
    change (template_apply_type_first (template_whnf declarations universes first)
      (template_whnf declarations universes next) (trans_local Γ)
      (trans ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := subst0 σ body}))
      (map trans (a :: args)) = Some raw) in read.
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in read.
    exact (ih s T (subst0 σ body :: σ) (a :: args) C first next Γ raw computed read).
  - destruct args as [|a args]; [injection computed as <-; now injection read|].
    destruct first as [|first]; [discriminate read|].
    cbn [List.rev] in read. rw it_mkProd_or_LetIn_app in read.
    unfold it_mkProd_or_LetIn at 1 in read. cbn in read.
    rw trans_subst in read. cbn [trans Ast.subst template_apply_type_first map] in read.
    cbn [template_whnf] in read.
    rw -(trans_subst (it_mkProd_or_LetIn (List.rev tel) s T) σ 1) template_trans_subst_single in read.
    change (template_apply_type (template_whnf declarations universes next) (trans_local Γ)
      (trans ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := a}))
      (map trans args) = Some raw) in read.
    rw -template_apply_type_first_same in read.
    rw /subst1 -(subst_app_simpl [a] σ 0) in read.
    exact (ih s T (a :: σ) args C next next Γ raw computed read).
Qed.

Theorem template_apply_type_telescope declarations universes tel s T σ args C fuel Γ :
  template_source_telescope tel s T σ args = Some C -> #|tel| < fuel ->
  template_apply_type (template_whnf declarations universes fuel) (trans_local Γ)
    (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args) = Some (trans C).
Proof.
  intros result enough. rw -template_apply_type_first_same.
  exact (template_source_telescope_compute declarations universes tel s T σ args C fuel fuel Γ
    result enough enough).
Qed.

Theorem template_apply_type_saturated declarations universes tel s T args τ Γ :
  make_context_subst (List.rev tel) args [] = Some τ ->
  {C : term & {bound : nat & forall fuel, bound <= fuel ->
    template_apply_type (template_whnf declarations universes fuel) (trans_local Γ)
      (trans (it_mkProd_or_LetIn tel s T)) (map trans args) = Some (trans C)}}.
Proof.
  intro saturated.
  destruct (template_source_telescope_total (List.rev tel) s T [] args τ saturated) as [C result].
  exists C, (S #|tel|). intros fuel enough.
  pose proof (template_apply_type_telescope declarations universes (List.rev tel) s T [] args C fuel Γ
    result ltac:(rw List.length_rev; lia)) as success.
  rw rev_involutive subst_empty in success. exact success.
Qed.

Lemma template_telescope_product_cons d tel s T :
  it_mkProd_or_LetIn (List.rev (d :: tel)) s T =
    mkProd_or_LetIn d (it_sort_of_prod (List.rev tel) s)
      (it_mkProd_or_LetIn (List.rev tel) s T).
Proof. cbn [List.rev]. rw it_mkProd_or_LetIn_app. reflexivity. Qed.

(** Saturation may retain trailing definitions. They reduce to the sort
    without invoking type inference or comparison. *)
Lemma template_telescope_empty_head declarations universes tel : forall r s σ τ Γ,
 make_context_subst tel [] σ = Some τ ->
 {bound : nat & forall fuel, bound <= fuel -> template_whnf declarations universes fuel (trans_local Γ)
   (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) r (tSort s)))) = Some (Ast.tSort s)}.
Proof.
 induction tel as [|[na [body|] A sd] tel ih]; intros r s σ τ Γ complete.
 - exists 1. intros [|fuel] enough; [lia|reflexivity].
 - destruct (ih r s (subst0 σ body :: σ) τ Γ complete) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   rw template_telescope_product_cons.
   cbn [mkProd_or_LetIn subst0 subst trans].
   change (template_whnf declarations universes fuel (trans_local Γ)
     (Ast.subst0 [trans (subst0 σ body)]
       (trans (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) r (tSort s))))) = Some (Ast.tSort s)).
   pose proof (result := done fuel ltac:(lia)).
   rw (subst_app_simpl [subst0 σ body] σ 0) trans_subst in result.
   exact result.
 - discriminate complete.
Qed.

Lemma template_source_telescope_sort_head declarations universes tel :
 forall r s σ args τ C Γ,
 make_context_subst tel args σ = Some τ ->
 template_source_telescope tel r (tSort s) σ args = Some C ->
 {bound : nat & forall fuel, bound <= fuel -> template_whnf declarations universes fuel (trans_local Γ)
   (trans C) = Some (Ast.tSort s)}.
Proof.
 induction tel as [|[na [body|] A sd] tel ih]; intros r s σ args τ C Γ complete computed;
   destruct args as [|a args].
 all: try solve [cbn [template_source_telescope] in computed; injection computed as <-;
   exact (template_telescope_empty_head declarations universes _ r s σ τ Γ complete)].
 - discriminate complete.
 - exact (ih r s (subst0 σ body :: σ) (a :: args) τ C Γ complete computed).
 - exact (ih r s (a :: σ) args τ C Γ complete computed).
Qed.

(** Sort or inductive conclusions, preceded only by local definitions. *)
Fixpoint template_type_head_shape (inductive : bool) (t : term) : bool :=
 match t with
 | tSort _ => negb inductive
 | tInd _ _ _ => inductive
 | tLetIn _ _ _ _ body _ => template_type_head_shape inductive body
 | _ => false
 end.
Lemma template_type_head_shape_subst kind t : forall σ offset,
 template_type_head_shape kind t = true ->
 template_type_head_shape kind (subst σ offset t) = true.
Proof.
 induction t; intros σ offset shape; cbn [template_type_head_shape subst] in *;
   try discriminate shape; try exact shape.
 exact (IHt3 σ (S offset) shape).
Qed.
Lemma template_empty_telescope_head_shape kind tel : forall s T σ τ,
 template_type_head_shape kind T = true ->
 make_context_subst tel [] σ = Some τ ->
 template_type_head_shape kind (it_mkProd_or_LetIn (List.rev tel) s T) = true.
Proof.
 induction tel as [|[na [body|] A sd] tel ih]; intros s T σ τ shape complete.
 - exact shape.
 - rw template_telescope_product_cons. cbn [mkProd_or_LetIn template_type_head_shape].
   exact (ih s T (subst0 σ body :: σ) τ shape complete).
 - discriminate complete.
Qed.
Lemma template_source_telescope_head_shape kind tel : forall s T σ args τ C,
 template_type_head_shape kind T = true ->
 make_context_subst tel args σ = Some τ ->
 template_source_telescope tel s T σ args = Some C ->
 template_type_head_shape kind C = true.
Proof.
 induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args τ C shape complete computed;
   destruct args as [|a args].
 all: try solve [cbn [template_source_telescope] in computed; injection computed as <-;
   apply template_type_head_shape_subst;
   exact (template_empty_telescope_head_shape kind _ s T σ τ shape complete)].
 - discriminate complete.
 - exact (ih s T (subst0 σ body :: σ) (a :: args) τ C shape complete computed).
 - exact (ih s T (a :: σ) args τ C shape complete computed).
Qed.

Lemma template_telescope_empty_sort tel : forall s σ τ,
  make_context_subst tel [] σ = Some τ -> it_sort_of_prod (List.rev tel) s = s.
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s σ τ complete.
  - reflexivity.
  - cbn [List.rev]. rw it_sort_of_prod_app. cbn.
    exact (ih s (subst0 σ body :: σ) τ complete).
  - discriminate.
Qed.

Section TelescopeTyping.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_telescope_empty_conversion tel : forall s T σ τ Γ,
  make_context_subst tel [] σ = Some τ ->
  typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) (tSort s) ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) (subst0 τ T) (tSort s).
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ τ Γ complete sorted.
  - cbn in complete. injection complete as <-. now apply cumul_Refl.
  - rw template_telescope_product_cons in sorted |- *.
    cbn [mkProd_or_LetIn subst] in sorted |- *.
    pose proof (step := ComputationalSoundness.let_step_comparison_sound wfΣ sorted).
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in step.
    pose proof (rest := ih s T (subst0 σ body :: σ) τ Γ complete
      (cumul_typing wfΣ _ Conv _ _ _ step).2).
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) sorted)|exact step|exact rest].
  - discriminate.
Qed.

Theorem template_source_telescope_conversion tel : forall s T σ args τ C Γ,
  ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
  make_context_subst tel args σ = Some τ ->
  template_source_telescope tel s T σ args = Some C ->
  typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
    (tSort (it_sort_of_prod (List.rev tel) s)) ->
  cumulSpec0 typing Σ Γ Conv C (subst0 τ T) (tSort s).
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args τ C Γ instances complete computed sorted;
    destruct args as [|a args].
  all: try solve [
    cbn [template_source_telescope] in computed; injection computed as <-;
    rw (template_telescope_empty_sort _ _ _ _ complete) in sorted;
    exact (template_telescope_empty_conversion _ _ _ _ _ _ complete sorted)].
  all: try discriminate complete.
  - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
    rw template_telescope_product_cons in sorted. cbn [mkProd_or_LetIn subst] in sorted.
    destruct (annotated_let_body sorted) as [judge body_sorted].
    pose proof (residual := substitution_let body_sorted).
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in residual.
    rw -(subst_app_telescope [subst0 σ body] σ 0 tel) in instances.
    exact (ih s T (subst0 σ body :: σ) (a :: args) τ C Γ instances complete computed residual).
  - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
    rw template_telescope_product_cons in sorted. cbn [mkProd_or_LetIn subst] in sorted.
    pose proof (residual := substitution0 (inversion_Prod_codom sorted) t0).
    rw /subst1 -(subst_app_simpl [a] σ 0) in residual.
    rw -(subst_app_telescope [a] σ 0 tel) in instances.
    exact (ih s T (a :: σ) args τ C Γ instances complete computed residual).
Qed.
End TelescopeTyping.

Theorem template_apply_type_typed_with_result {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  declarations universes Γ tel s T args (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
  (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) :
  {C : term & cumulSpec0 typing Σ Γ Conv C (subst0 (ctx_inst_sub arguments) T) (tSort s) *
    ((template_source_telescope (List.rev tel) s T [] args = Some C) *
    {bound : nat & forall fuel, bound <= fuel ->
      template_apply_type (template_whnf declarations universes fuel) (trans_local Γ)
        (trans (it_mkProd_or_LetIn tel s T)) (map trans args) = Some (trans C)})}.
Proof.
  pose proof (made := ctx_inst_sub_spec arguments).
  destruct (template_source_telescope_total (List.rev tel) s T [] args _ made) as [C computed].
  exists C. split.
  - apply (template_source_telescope_conversion wfΣ (List.rev tel) s T [] args _ C Γ).
    + now rw subst_telescope_empty.
    + exact made.
    + exact computed.
    + now rw rev_involutive subst_empty.
  - split; [exact computed|]. exists (S #|tel|). intros fuel enough.
    pose proof (template_apply_type_telescope declarations universes (List.rev tel) s T [] args C fuel Γ
      computed ltac:(rw List.length_rev; lia)) as success.
    now rw rev_involutive subst_empty in success.
Qed.

Theorem template_apply_type_typed {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  declarations universes Γ tel s T args (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
  (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) :
  {C : term & cumulSpec0 typing Σ Γ Conv C (subst0 (ctx_inst_sub arguments) T) (tSort s) *
    {bound : nat & forall fuel, bound <= fuel ->
      template_apply_type (template_whnf declarations universes fuel) (trans_local Γ)
        (trans (it_mkProd_or_LetIn tel s T)) (map trans args) = Some (trans C)}}.
Proof.
  destruct (template_apply_type_typed_with_result wfΣ declarations universes Γ tel s T args arguments sorted)
    as [C [converted [computed bound]]].
  exists C. exact (converted, bound).
Qed.

(** Successful traversal at any budget has the same typed result as the
    complete telescope interpretation. *)
Theorem template_apply_type_typed_result {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  declarations universes fuel Γ tel s T args (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
  (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) raw
  (read : template_apply_type (template_whnf declarations universes fuel) (trans_local Γ)
    (trans (it_mkProd_or_LetIn tel s T)) (map trans args) = Some raw) :
  {C : term & (trans C = raw) *
    cumulSpec0 typing Σ Γ Conv C (subst0 (ctx_inst_sub arguments) T) (tSort s)}.
Proof.
  pose proof (made := ctx_inst_sub_spec arguments).
  destruct (template_source_telescope_total (List.rev tel) s T [] args _ made) as [C computed].
  exists C. split.
  - eapply (template_source_telescope_result declarations universes (List.rev tel)
      s T [] args C fuel fuel Γ raw computed).
    rw rev_involutive subst_empty template_apply_type_first_same. exact read.
  - apply (template_source_telescope_conversion wfΣ (List.rev tel) s T [] args _ C Γ).
    + now rw subst_telescope_empty.
    + exact made.
    + exact computed.
    + now rw rev_involutive subst_empty.
Qed.
End TemplateConversionTelescope.

(** * [TemplateConversionGlobalSoundness] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAnnotatedTypingUnique PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require TemplateMetadataCompleteness.
Module TemplateConversionGlobalSoundness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Sound and complete type reading for saturated global heads. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnvTyp.
Import PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionBlock TemplateConversionTelescope TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section GlobalReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_inductive_arity {ind md id inst}
  (declared : declared_inductive Σ ind md id) :
  subst_instance inst id.(ind_type) =
    it_mkProd_or_LetIn (ind_telescope md id inst) (Sort.super (subst_instance inst id.(ind_sort)))
      (tSort (subst_instance inst id.(ind_sort))).
Proof.
  destruct (on_declared_inductive (wfΣ := wfΣ) declared) as [block body].
  rw (ind_arity_eq body) -(it_mkProd_or_LetIn_app id.(ind_indices) md.(ind_params)
    (Sort.super id.(ind_sort)) (tSort id.(ind_sort))) subst_instance_it_mkProd_or_LetIn.
  f_equal. apply subst_instance_univ_super.
Qed.

Lemma template_constructor_arity {ind k md id cd inst}
  (declared : declared_constructor Σ (ind,k) md id cd) :
  subst_instance inst cd.(cstr_type) =
    it_mkProd_or_LetIn (cstr_telescope ind md cd inst) (subst_instance inst id.(ind_sort))
      (subst_instance inst (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)).
Proof.
  destruct (on_declared_constructor (wfΣ := wfΣ) declared) as [[block body] [sorts [shape constructor]]].
  rw (cstr_eq constructor) -(it_mkProd_or_LetIn_app cd.(cstr_args) md.(ind_params)
    id.(ind_sort) (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))
    subst_instance_it_mkProd_or_LetIn.
  unfold cstr_telescope, app_context. f_equal. apply map_app.
Qed.

(** Finite-budget soundness does not require the traversal to have enough
    fuel for every declared argument: any successful result is a valid type. *)
Theorem template_inductive_reader_sound universes n {Γ ind inst args A raw}
  (typed : typing Σ Γ (tInd ind inst args) A)
  (read : template_infer declarations universes (S (S n)) (trans_local Γ)
    (trans (tInd ind inst args)) = Some raw) :
  {C : term & (trans C = raw) * typing Σ Γ (tInd ind inst args) C}.
Proof.
  destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent)
    as [telescope_wf sort_wf].
  pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
    (subst_instance inst id.(ind_sort)) telescope_wf sort_wf).
  pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
  rw (template_infer_inductive_spine wfΣ translated universes n Γ ind inst args md id declared)
    (template_inductive_arity declared) in read.
  destruct (template_apply_type_typed_result wfΣ declarations universes (S n)
    Γ _ _ _ args instances arity_sorted raw read) as [C [erased types]].
  change (cumulSpec0 typing Σ Γ Conv C (tSort (subst_instance inst id.(ind_sort)))
    (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
  assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists C. split; [exact erased|].
  eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
  now apply cumul_Sym.
Qed.

Theorem template_constructor_reader_sound universes n {Γ ind k inst args A raw}
  (typed : typing Σ Γ (tConstruct ind k inst args) A)
  (read : template_infer declarations universes (S (S n)) (trans_local Γ)
    (trans (tConstruct ind k inst args)) = Some raw) :
  {C : term & (trans C = raw) * typing Σ Γ (tConstruct ind k inst args) C}.
Proof.
  destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
  pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
  pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
  rw (template_infer_constructor_arguments wfΣ translated universes n Γ ind k inst args md id cd
    declared consistent) (template_constructor_arity declared) in read.
  destruct (template_apply_type_typed_result wfΣ declarations universes (S n)
    Γ _ _ _ args instances arity_sorted raw read) as [C [erased types]].
  rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
  assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists C. split; [exact erased|].
  eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
  now apply cumul_Sym.
Qed.
(** A single reader step suffices for bare heads. A nonempty saturated
    spine needs another step to read its declaration before consuming it. *)
Theorem template_inductive_reader_result universes fuel {Γ ind inst args A raw}
  (typed : typing Σ Γ (tInd ind inst args) A)
  (read : template_infer declarations universes fuel (trans_local Γ)
    (trans (tInd ind inst args)) = Some raw) :
  {C : term & (trans C = raw) * typing Σ Γ (tInd ind inst args) C}.
Proof.
  destruct fuel as [|[|n]]; [discriminate read| |].
  - destruct args as [|a args]; [|discriminate read].
    exact (template_inductive_reader_sound universes 0 typed read).
  - exact (template_inductive_reader_sound universes n typed read).
Qed.

Theorem template_constructor_reader_result universes fuel {Γ ind k inst args A raw}
  (typed : typing Σ Γ (tConstruct ind k inst args) A)
  (read : template_infer declarations universes fuel (trans_local Γ)
    (trans (tConstruct ind k inst args)) = Some raw) :
  {C : term & (trans C = raw) * typing Σ Γ (tConstruct ind k inst args) C}.
Proof.
  destruct fuel as [|[|n]]; [discriminate read| |].
  - destruct args as [|a args]; [|discriminate read].
    exact (template_constructor_reader_sound universes 0 typed read).
  - exact (template_constructor_reader_sound universes n typed read).
Qed.

Theorem template_inductive_reader_shaped universes {Γ ind inst args A}
  (typed : typing Σ Γ (tInd ind inst args) A) :
  {C : term & typing Σ Γ (tInd ind inst args) C *
    ((template_type_head_shape false C = true) *
    eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
      (trans (tInd ind inst args)) = Some (trans C)))}.
Proof.
  destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent)
    as [telescope_wf sort_wf].
  pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
    (subst_instance inst id.(ind_sort)) telescope_wf sort_wf).
  pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
  destruct (template_apply_type_typed_with_result wfΣ declarations universes Γ _ _ _ args instances arity_sorted)
    as [C [types [computed [bound complete]]]].
  change (cumulSpec0 typing Σ Γ Conv C (tSort (subst_instance inst id.(ind_sort)))
    (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
  assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  assert (shape : template_type_head_shape false C = true).
  { refine (template_source_telescope_head_shape false _ _ _ _ _ _ C _ (ctx_inst_sub_spec instances) computed). reflexivity. }
  exists C. split.
  - eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
    now apply cumul_Sym.
  - split; [exact shape|]. exists (S (S bound)). intros [|[|fuel]] enough; try lia.
    rw (template_infer_inductive_spine wfΣ translated universes fuel Γ ind inst args md id declared).
    rw (template_inductive_arity declared). apply complete. lia.
Qed.

Theorem template_inductive_reader_complete universes {Γ ind inst args A}
  (typed : typing Σ Γ (tInd ind inst args) A) :
  template_reader_complete Σ declarations universes Γ (tInd ind inst args).
Proof.
  destruct (template_inductive_reader_shaped universes typed) as [C [inferred [shape complete]]].
  exists C. exact (inferred, complete).
Qed.

Theorem template_constructor_reader_shaped universes {Γ ind k inst args A}
  (typed : typing Σ Γ (tConstruct ind k inst args) A) :
  {C : term & typing Σ Γ (tConstruct ind k inst args) C *
    ((template_type_head_shape true C = true) *
    eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
      (trans (tConstruct ind k inst args)) = Some (trans C)))}.
Proof.
  destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
  pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
  pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
  destruct (template_apply_type_typed_with_result wfΣ declarations universes Γ _ _ _ args instances arity_sorted)
    as [C [types [computed [bound complete]]]].
  rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
  assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  assert (shape : template_type_head_shape true C = true).
  { refine (template_source_telescope_head_shape true _ _ _ _ _ _ C _ (ctx_inst_sub_spec instances) computed). reflexivity. }
  exists C. split.
  - eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|].
    now apply cumul_Sym.
  - split; [exact shape|]. exists (S (S bound)). intros [|[|fuel]] enough; try lia.
    rw (template_infer_constructor_arguments wfΣ translated universes fuel Γ ind k inst args md id cd
      declared consistent).
    rw (template_constructor_arity declared). apply complete. lia.
Qed.

Theorem template_constructor_reader_complete universes {Γ ind k inst args A}
  (typed : typing Σ Γ (tConstruct ind k inst args) A) :
  template_reader_complete Σ declarations universes Γ (tConstruct ind k inst args).
Proof.
  destruct (template_constructor_reader_shaped universes typed) as [C [inferred [shape complete]]].
  exists C. exact (inferred, complete).
Qed.
(** Sort reading of a saturated inductive needs only its declared arity,
    including any trailing local definitions. No normalization hypothesis is
    needed for the type reader's recursive calls in this case. *)
Theorem template_inductive_sort_complete universes {Γ ind inst args A}
 (typed : typing Σ Γ (tInd ind inst args) A) :
 template_sort_complete Σ declarations universes Γ (tInd ind inst args).
Proof.
 destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
 set (r := subst_instance inst id.(ind_sort)).
 pose proof (made := ctx_inst_sub_spec instances).
 destruct (template_source_telescope_total (List.rev (ind_telescope md id inst))
   (Sort.super r) (tSort r) [] args _ made) as [C computed].
 assert (read : eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
   (trans (tInd ind inst args)) = Some (trans C))).
 { exists (S (S (S #|ind_telescope md id inst|))). intros [|[|fuel]] enough; try lia.
   rw (template_infer_inductive_spine wfΣ translated universes fuel Γ ind inst args md id declared)
     (template_inductive_arity declared).
   pose proof (done := template_apply_type_telescope declarations universes
     (List.rev (ind_telescope md id inst)) (Sort.super r) (tSort r) [] args C (S fuel) Γ
     computed ltac:(rw List.length_rev; lia)).
   now rw rev_involutive subst_empty in done. }
 pose proof (head := template_source_telescope_sort_head declarations universes
   (List.rev (ind_telescope md id inst)) (Sort.super r) r [] args _ C Γ made computed).
 exists r. split.
 - eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor.
 - destruct (eventually_pair _ _ read head) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [inferred exposed].
   now rw template_sort_next inferred exposed.
Qed.
End GlobalReaders.
End TemplateConversionGlobalSoundness.

(** * [TemplateConversionProjection] *)
From MetaRocq.PCUIC Require PCUICCases PCUICEquality PCUICGlobalEnv PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.Template Require AstUtils.
From MetaRocq.SafeChecker Require TemplateProjectionCompleteness TemplateAnnotationSearch.
Module TemplateConversionProjection.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Projection type reading from translated declaration metadata. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases PCUICEquality PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICCtxInst PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedProjection PCUICConversionChain.
Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICUnivSubstitutionConv.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateMetadataCompleteness TemplateProjectionCompleteness TemplateAnnotationSearch.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_translated_projections kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_projs) = map trans_projection_body id.(ind_projs).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  intros computed. inversion computed. reflexivity.
Qed.

Section SourceTyping.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** The inferred instance and parameters may differ from the node's caches.
    Projection congruence transports the original subject to the read type. *)
Lemma template_projection_retyping {Γ p u pars s c T md id cd pd v args}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (declared : declared_projection Σ p md id cd pd)
  (exposed : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  (#|args| = md.(ind_npars)) *
  typing Σ Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]).
Proof.
  destruct (annotated_projection_inversion typed)
    as [md' [id' [cd' [pd' [declared' [cu [old [count [walk [sorted [sorts rest]]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [sold old_head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) exposed) as [snew new_head].
  pose proof (heads := ComputationalSoundness.chain_comparison_at_sort wfΣ
    (typing_unique wfΣ Γ c _ _ old exposed) old_head).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ old_head new_head heads)
    as [md0 [id0 [declared0 [old_instance [new_instance [instances arguments]]]]]].
  assert (same : md0 = md' /\ id0 = id').
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared')))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  pose proof (sizes := All2_length (cumul_ctx_inst_All2 arguments)).
  assert (count' : #|args| = md'.(ind_npars)) by lia.
  pose proof (new_walk := TemplateAnnotationSearch.typed_inductive_arguments wfΣ
    (proj1 (proj1 declared')) new_head).
  rw (projection_parameter_telescope wfΣ declared' v) in new_walk.
  rw (projection_parameter_telescope wfΣ declared' u) in arguments.
  pose proof (new_sorted := declared_projection_sorting (wfΣ := wfΣ) declared' exposed count' new_walk).
  assert (sorts' : compare_sort Σ Conv s pd'.(proj_sort)@[v]).
  { eapply compare_sort_trans; [symmetry; exact sorts|].
    apply (compare_sort_substu _ Conv). exact instances. }
  assert (compared : cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s c) (tProj p v args pd'.(proj_sort)@[v] c)
    (subst0 (c :: List.rev pars) pd'.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    - exact (typing_wf_sort wfΣ new_sorted).
    - exact (cumul_Refl typing Σ Γ Conv c _ old). }
  pose proof (right_old := (cumul_typing wfΣ _ Conv _ _ _ compared).2).
  pose proof (right_new := declared_projection_typing (wfΣ := wfΣ) declared' exposed count' new_walk).
  split; [exact count'|].
  eapply typing_along_cumul_path.
  - exact (typing_unique_path wfΣ _ _ _ _ right_old right_new).
  - eapply template_source_head_typing; [exact wfΣ|exact typed|].
    now econstructor.
Qed.
End SourceTyping.

Section ProjectionReader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

Lemma template_infer_trans_projection n {Γ p u pars s c C md id cd pd v args}
  (declared : declared_projection Σ p md id cd pd)
  (count : #|args| = md.(ind_npars))
  (read : template_infer declarations universes n (trans_local Γ) (trans c) = Some (trans C))
  (exposed : template_whnf declarations universes n (trans_local Γ) (trans C) =
    Some (trans (tInd p.(proj_ind) v args))) :
  template_infer declarations universes (S n) (trans_local Γ) (trans (tProj p u pars s c)) =
    Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])).
Proof.
  destruct (template_declared_inductive wfΣ translated (proj1 (proj1 declared)))
    as [rawmd [rawid [[block body] lookup]]].
  rw template_infer_next /template_infer_step /= read exposed.
  change ((let '(head,arguments) := AstUtils.decompose_app
      (Ast.mkApps (Ast.tInd p.(proj_ind) v) (map trans args)) in
    match head with
    | Ast.tInd ind inst => if eqb ind p.(proj_ind) then
        match template_inductive declarations ind with
        | Some (md,id) => match nth_error id.(Ast.Env.ind_projs) p.(proj_arg) with
          | Some pd => Some (template_projection_type inst pd (trans c) (firstn p.(proj_npars) arguments))
          | None => None end
        | None => None end
      else None
    | _ => None end) = Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
  rw (AstUtils.decompose_app_mkApps (Ast.tInd p.(proj_ind) v) _ eq_refl).
  rw ReflectEq.eqb_refl lookup (template_translated_projections _ _ _ _ _ _ body).
  rw nth_error_map (proj1 (proj2 declared)) /=.
  rw firstn_map -(proj2 (proj2 declared)) -count firstn_all.
  unfold template_projection_type. cbn [trans_projection_body].
  rw -trans_subst_instance trans_subst /= map_rev. reflexivity.
Qed.

Theorem template_projection_reader_complete (hInj : Property1 Σ)
  {Γ p u pars s c T md id cd pd C v args}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (declared : declared_projection Σ p md id cd pd)
  (scrutinee : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans c) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tInd p.(proj_ind) v args))) ->
  template_reader_complete Σ declarations universes Γ (tProj p u pars s c).
Proof.
  intros read exposed.
  destruct (template_projection_retyping wfΣ hInj typed declared scrutinee) as [count retyped].
  exists (subst0 (c :: List.rev args) pd.(proj_type)@[v]). split; [exact retyped|].
  destruct (eventually_pair _ _ read exposed) as [bound ready].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (ready fuel ltac:(lia)) as [read_c exposed_C].
  exact (template_infer_trans_projection fuel declared count read_c exposed_C).
Qed.
End ProjectionReader.
End TemplateConversionProjection.

(** * [TemplateConversionReduction] *)
From MetaRocq.PCUIC Require PCUICInduction.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionReduction.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Reduction simulation for the direct Template checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICInduction PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICClosedTyp.
Import PCUICComputationalNormalSound PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_flat_application (t : Ast.term) : Prop :=
  match t with
  | Ast.tApp h args => Ast.isApp h = false /\ args <> []
  | _ => True
  end.

Lemma template_flat_mkApps f args :
  template_flat_application f -> template_flat_application (Ast.mkApps f args).
Proof.
  intros flat. destruct args as [|a args]; [exact flat|].
  destruct f; cbn [Ast.mkApps template_flat_application Ast.isApp];
    try (split; [reflexivity|discriminate]).
  destruct flat as [head prefix]. split; [exact head|].
  intros empty. apply app_eq_nil in empty as [_ empty]. discriminate.
Qed.

Lemma template_flat_trans t : template_flat_application (trans t).
Proof.
  induction t using term_forall_list_ind; cbn [trans]; try exact I;
    try (apply template_flat_mkApps; exact I).
  - apply template_flat_mkApps. exact IHt3.
  - destruct p as [tag value]. destruct value; exact I.
Qed.

Lemma template_surface_append f a :
  template_flat_application f -> Ast.isLambda f = false ->
  template_surface_step (Ast.mkApps f [a]) =
    option_map (fun f' => Ast.mkApps f' [a]) (template_surface_step f).
Proof.
  intros flat not_lambda. destruct f; try reflexivity; try discriminate not_lambda.
  destruct flat as [flat nonempty]. destruct args as [|b args]; [contradiction|].
  change (template_surface_step (Ast.tApp f ((b :: args) ++ [a])) =
    option_map (fun f' => Ast.mkApps f' [a]) (template_surface_step (Ast.tApp f (b :: args)))).
  destruct f; try reflexivity; try discriminate flat.
  all: cbn [template_surface_step option_map app];
    f_equal; symmetry; apply AstUtils.mkApps_app.
Qed.

Fixpoint template_source_surface_step (t : term) : option term :=
  match t with
  | tLetIn _ _ b _ body _ => Some (subst0 [b] body)
  | tApp na sa sb A B f a =>
    match f with
    | tLambda _ _ _ _ _ body => Some (subst0 [a] body)
    | _ => option_map (fun f' => tApp na sa sb A B f' a) (template_source_surface_step f)
    end
  | _ => None
  end.

Lemma template_source_surface_step_app na sa sb A B f a : isLambda f = false ->
  template_source_surface_step (tApp na sa sb A B f a) =
    option_map (fun f' => tApp na sa sb A B f' a) (template_source_surface_step f).
Proof. destruct f; try reflexivity. discriminate. Qed.

Lemma template_trans_isLambda t : Ast.isLambda (trans t) = isLambda t.
Proof.
  destruct t; try reflexivity.
  - cbn [trans Ast.mkApps]. destruct (trans t3); reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; reflexivity end.
Qed.

Lemma template_surface_step_trans t :
  template_surface_step (trans t) = option_map trans (template_source_surface_step t).
Proof.
  induction t using term_forall_list_ind; try reflexivity.
  - cbn [trans template_surface_step template_source_surface_step option_map]. now rw trans_subst.
  - destruct (isLambda t3) eqn:head.
    + destruct t3; try discriminate head.
      cbn [trans template_surface_step template_source_surface_step Ast.mkApps option_map]. now rw trans_subst.
    + change (template_surface_step (Ast.mkApps (trans t3) [trans t4]) =
        option_map trans (template_source_surface_step (tApp n sA sB t1 t2 t3 t4))).
      assert (raw_head : Ast.isLambda (trans t3) = false) by now rw template_trans_isLambda.
      rw (template_surface_append _ _ (template_flat_trans t3) raw_head).
      rw IHt3 (template_source_surface_step_app _ _ _ _ _ _ _ head).
      destruct (template_source_surface_step t3); reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; reflexivity end.
Qed.

Section SurfaceSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Theorem template_source_surface_step_sound t :
  forall Γ A (typed : typing Σ Γ t A) u,
  template_source_surface_step t = Some u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  induction t using term_forall_list_ind; intros Γ T typed u0 computed;
    try (cbn [template_source_surface_step] in computed; discriminate).
  - cbn [template_source_surface_step] in computed. injection computed as <-.
    exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
  - destruct (isLambda t3) eqn:head.
    + destruct t3; try discriminate head.
      cbn [template_source_surface_step] in computed. injection computed as <-.
      exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj typed).
    + rw (template_source_surface_step_app _ _ _ _ _ _ _ head) in computed.
      destruct (template_source_surface_step t3) as [f'|] eqn:stepped; [|discriminate].
      injection computed as <-.
      apply (ComputationalSoundness.app_head_comparison_sound wfΣ typed).
      exact (IHt3 Γ _ (annotated_app_head typed) f' eq_refl).
Qed.

(** Every successful raw surface step from an erased typed term has a
    source witness, including contractions inside flattened applications. *)
Theorem template_surface_step_sound {Γ t A raw}
  (typed : typing Σ Γ t A) (computed : template_surface_step (trans t) = Some raw) :
  {u : term & (trans u = raw) * cumulSpec0 typing Σ Γ Conv t u A}.
Proof.
  rw template_surface_step_trans in computed.
  destruct (template_source_surface_step t) as [u|] eqn:stepped; [|discriminate].
  cbn in computed. injection computed as <-. exists u. split; [reflexivity|].
  exact (template_source_surface_step_sound t Γ A typed u stepped).
Qed.
End SurfaceSoundness.

(** Finite surface traces contain computation equations only. *)
Inductive template_surface_steps : Ast.term -> Ast.term -> Type :=
| template_surface_refl t : template_surface_steps t t
| template_surface_cons t u v :
    template_surface_step t = Some u -> template_surface_steps u v ->
    template_surface_steps t v.

Section SurfaceTraces.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Theorem template_surface_steps_sound raw result (steps : template_surface_steps raw result) :
  forall Γ t A (typed : typing Σ Γ t A), trans t = raw ->
  {u : term & (trans u = result) * cumulSpec0 typing Σ Γ Conv t u A}.
Proof.
  induction steps as [raw|raw middle result step steps ih]; intros Γ t A typed erased.
  - exists t. split; [exact erased|now apply cumul_Refl].
  - rw -erased in step.
    destruct (template_surface_step_sound wfΣ hInj typed step) as [middle_source [at_middle first]].
    destruct (ih Γ middle_source A (cumul_typing wfΣ _ Conv _ _ _ first).2 at_middle)
      as [last [at_last rest]].
    exists last. split; [exact at_last|]. eapply cumul_Trans.
    + exact (typing_closed_context (wfΣ := wfΣ) typed).
    + exact first.
    + exact rest.
Qed.
End SurfaceTraces.

Lemma template_syntax_equal_step_left fuel t t' u :
  template_surface_step t = Some t' ->
  TemplateSyntacticComparison.template_syntax_equal fuel t' u = true ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) t u = true.
Proof.
  intros stepped agrees.
  cbn [TemplateSyntacticComparison.template_syntax_equal].
  destruct (eqb_template_term t u); [reflexivity|]. now rw stepped.
Qed.

Lemma template_surface_steps_accepted raw result (steps : template_surface_steps raw result) :
  {bound : nat & forall fuel, bound <= fuel ->
    TemplateSyntacticComparison.template_syntax_equal fuel raw result = true}.
Proof.
  induction steps as [raw|raw middle result step steps [bound ih]].
  - exists 0. intros fuel enough. apply template_syntax_equal_refl.
  - exists (S bound). intros [|fuel] enough; [lia|].
    eapply template_syntax_equal_step_left; [exact step|]. apply ih. lia.
Qed.

Lemma template_syntax_equal_step_right fuel t u u' :
  template_surface_step t = None -> template_surface_step u = Some u' ->
  TemplateSyntacticComparison.template_syntax_equal fuel t u' = true ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) t u = true.
Proof.
  intros stopped stepped agrees.
  cbn [TemplateSyntacticComparison.template_syntax_equal].
  destruct (eqb_template_term t u); [reflexivity|]. now rw stopped stepped.
Qed.

Lemma template_surface_steps_accepted_right raw result
  (steps : template_surface_steps raw result) (stopped : template_surface_step result = None) :
  {bound : nat & forall fuel, bound <= fuel ->
    TemplateSyntacticComparison.template_syntax_equal fuel result raw = true}.
Proof.
  induction steps as [raw|raw middle result step steps ih].
  - exists 0. intros fuel enough. apply template_syntax_equal_refl.
  - destruct (ih stopped) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    eapply template_syntax_equal_step_right; [exact stopped|exact step|]. apply complete; lia.
Qed.

(** Left-prioritized reduction needs a common endpoint with no further
    surface step. No symmetry or monotonicity of the evaluator is assumed. *)
Theorem template_surface_join_accepted raw other result
  (left : template_surface_steps raw result) (right : template_surface_steps other result)
  (stopped : template_surface_step result = None) :
  {bound : nat & forall fuel, bound <= fuel ->
    TemplateSyntacticComparison.template_syntax_equal fuel raw other = true}.
Proof.
  induction left as [raw|raw middle result step steps ih].
  - exact (template_surface_steps_accepted_right _ _ right stopped).
  - destruct (ih right stopped) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    eapply template_syntax_equal_step_left; [exact step|]. apply complete; lia.
Qed.
End TemplateConversionReduction.

(** * [TemplateConversionSpine] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICDeepNormal PCUICNormalCertificate.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness.
From Equations Require Equations.
Module TemplateConversionSpine.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed origins and conversion of erased application spines. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst PCUICAlphaAdmissible PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICConversionChain PCUICCumulativitySpec PCUICEquality.
Import PCUICNormalInjectivity PCUICNormalSound PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalSound.
Import PCUICClosedTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateElaborationCompleteness TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionReduction.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Saturated inductive and constructor nodes contribute their own
    arguments to the flattened Template spine. Its bare raw head therefore
    need not itself be the erasure of a well-typed PCUIC term. *)
Definition template_origin_head (h : term) : Ast.term :=
  match h with
  | tInd ind inst _ => Ast.tInd ind inst
  | tConstruct ind k inst _ => Ast.tConstruct ind k inst
  | _ => trans h
  end.

Definition template_origin_prefix (h : term) : list term :=
  match h with
  | tInd _ _ args | tConstruct _ _ _ args => args
  | _ => []
  end.

Lemma template_origin_head_not_app h : isApp h = false ->
  Ast.isApp (template_origin_head h) = false.
Proof.
  destruct h; try reflexivity; try discriminate.
  destruct prim as [tag value]. destruct value; reflexivity.
Qed.

Lemma template_origin_trans h : isApp h = false ->
  trans h = Ast.mkApps (template_origin_head h) (map trans (template_origin_prefix h)).
Proof.
  destruct h; try reflexivity; try discriminate.
Qed.

Theorem template_decompose_trans {t h args}
  (decomposed : decompose_app t = (h, args)) :
  AstUtils.decompose_app (trans t) =
    (template_origin_head h,
      map trans (template_origin_prefix h) ++ map (fun a => trans a.(aa_arg)) args).
Proof.
  pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
  pose proof (rebuilt := decompose_app_inv decomposed).
  rw rebuilt trans_mkApps (template_origin_trans h not_app) AstUtils.mkApps_app.
  apply AstUtils.decompose_app_mkApps. now rw (template_origin_head_not_app h not_app).
Qed.

Lemma template_syntactic_identical_application_components fuel f g xs ys
  (identical : Ast.tApp f xs = Ast.tApp g ys) :
  TemplateSyntacticComparison.template_syntax_equal fuel f g = true /\
  forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys = true.
Proof.
  injection identical as <- <-. split; [apply template_syntax_equal_refl|].
  induction xs as [|x xs ih]; [reflexivity|].
  cbn [forallb2]. now rw template_syntax_equal_refl ih.
Qed.

(** Once surface contractions stop, an accepted raw application supplies
    the smaller comparisons used by structural congruence. This also covers
    the exact-syntax shortcut, which can accept before inspecting the fuel. *)
Lemma template_syntactic_application_components fuel f g xs ys
  (left_stopped : template_surface_step (Ast.tApp f xs) = None)
  (right_stopped : template_surface_step (Ast.tApp g ys) = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tApp f xs) (Ast.tApp g ys) = true) :
  TemplateSyntacticComparison.template_syntax_equal fuel f g = true /\
  forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tApp f xs) (Ast.tApp g ys) =
    if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      TemplateSyntacticComparison.template_syntax_equal fuel f g &&
      forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys).
  { change ((if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      match template_surface_step (Ast.tApp f xs) with
      | Some x => TemplateSyntacticComparison.template_syntax_equal fuel x (Ast.tApp g ys)
      | None => match template_surface_step (Ast.tApp g ys) with
        | Some y => TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tApp f xs) y
        | None => TemplateSyntacticComparison.template_syntax_equal fuel f g &&
          forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys
        end end) = if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      TemplateSyntacticComparison.template_syntax_equal fuel f g &&
      forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys).
    now rw left_stopped right_stopped. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    exact (template_syntactic_identical_application_components fuel _ _ _ _ identical).
  - now apply andb_true_iff in accepted.
Qed.

Lemma template_trans_application_spine f args
  (not_app : isApp f = false) (no_prefix : template_origin_prefix f = [])
  (nonempty : args <> []) :
  trans (mkApps f args) = Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args).
Proof.
  assert (raw_not_app : Ast.isApp (trans f) = false).
  { rw (template_origin_trans f not_app) no_prefix /=.
    exact (template_origin_head_not_app f not_app). }
  rw trans_mkApps. destruct args as [|a args]; [contradiction|].
  cbn [map]. unfold Ast.mkApps.
  destruct (trans f); try reflexivity; discriminate raw_not_app.
Qed.

Section TypedOrigins.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_context_arguments_typed {Γ args tel}
  (walk : ctx_inst (typing Σ) Γ args tel) :
  All (fun a => ∑ A, typing Σ Γ a A) args.
Proof.
  induction walk; [constructor| |assumption].
  constructor; [eexists; eassumption|assumption].
Qed.

Lemma template_mkApps_components_typed {Γ f args T}
  (typed : typing Σ Γ (mkApps f args) T) :
  (∑ F, typing Σ Γ f F) * All (fun a => ∑ A, typing Σ Γ a.(aa_arg) A) args.
Proof.
  induction args as [|a args ih] in f, T, typed |- *.
  - split; [now exists T|constructor].
  - destruct (ih _ _ typed) as [[F prefix] tail].
    split.
    + eexists. exact (annotated_app_head prefix).
    + constructor; [eexists; exact (annotated_app_argument prefix)|exact tail].
Qed.

Lemma template_origin_prefix_typed {Γ h T} (typed : typing Σ Γ h T) :
  All (fun a => ∑ A, typing Σ Γ a A) (template_origin_prefix h).
Proof.
  destruct h; try constructor.
  - destruct (inversion_tInd (wfΣ := wfΣ) typed) as [md [id [local [declared [instance walk]]]]].
    exact (template_context_arguments_typed walk).
  - destruct (inversion_tConstruct (wfΣ := wfΣ) typed) as [md [id [cd [local [declared [instance walk]]]]]].
    exact (template_context_arguments_typed walk).
Qed.

(** All arguments of the raw spine have typed source origins, including
    the prefix supplied by a saturated inductive or constructor head. *)
Theorem template_decomposed_origin_typed {Γ t T h args}
  (typed : typing Σ Γ t T) (decomposed : decompose_app t = (h, args)) :
  (∑ F, typing Σ Γ h F) *
  All (fun a => ∑ A, typing Σ Γ a A)
    (template_origin_prefix h ++ map aa_arg args).
Proof.
  pose proof (rebuilt := decompose_app_inv decomposed).
  rw rebuilt in typed.
  destruct (template_mkApps_components_typed typed) as [[F head] arguments].
  split; [now exists F|]. apply All_app_inv.
  - exact (template_origin_prefix_typed head).
  - apply All_map. exact arguments.
Qed.
End TypedOrigins.

(** The two subjects may initially have different assigned types. This is
    the invariant needed when annotations and intermediate types are erased. *)
Definition template_heterogeneous_conversion {cf : checker_flags} (Σ : global_env_ext)
  Γ t u : Prop :=
  forall A B, typing Σ Γ t A -> typing Σ Γ u B ->
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Section SpineCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** A genuine application cannot have a saturated inductive or constructor
    as its source head: its canonical result would have to be a product. *)
Lemma template_product_head_not_saturated {Γ f na sA sB A B}
  (typed : typing Σ Γ f (tProd na sA sB A B)) :
  match f with tInd _ _ _ | tConstruct _ _ _ _ => False | _ => True end.
Proof.
  destruct (typing_head_chain typed) as [C [canonical chain]].
  pose proof (canonical_typed := template_source_head_typing wfΣ typed canonical).
  destruct f; try exact I.
  all: depelim canonical; exfalso.
  all: destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s product].
  all: destruct (annotated_typing_boundary (wfΣ := wfΣ) canonical_typed) as [r result].
  all: pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ
    typed canonical_typed product).
  all: lazymatch type of result with
  | typing _ _ ?Y _ =>
    destruct (property1_product_left hInj Γ Conv na sA sB A B Y s r s
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) ltac:(first [apply TypingCertificates.dn_whnf_sort |
      apply TypingCertificates.dn_whnf_ind]) product result types)
    as [na' [sA' [sB' [A' [B' [impossible rest]]]]]]; discriminate impossible
  end.
Qed.

Lemma template_product_head_no_prefix {Γ f na sA sB A B}
  (typed : typing Σ Γ f (tProd na sA sB A B)) :
  template_origin_prefix f = [].
Proof.
  pose proof (not_saturated := template_product_head_not_saturated typed).
  destruct f; try reflexivity; contradiction.
Qed.

Lemma template_application_spine_no_prefix {Γ f args T}
  (nonempty : args <> []) (typed : typing Σ Γ (mkApps f args) T) :
  template_origin_prefix f = [].
Proof.
  destruct args as [|a args]; [contradiction|].
  change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
  destruct (template_mkApps_components_typed typed) as [[F head] tail].
  exact (template_product_head_no_prefix (annotated_app_head head)).
Qed.

Lemma template_application_heterogeneous_conversion {Γ f g a b}
  (heads : template_heterogeneous_conversion Σ Γ f g)
  (arguments : template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) :
  template_heterogeneous_conversion Σ Γ
    (mkApp a f) (mkApp b g).
Proof.
  intros T U left right.
  destruct (heads _ _ (annotated_app_head left) (annotated_app_head right)) as [head_conversion].
  destruct (arguments _ _ (annotated_app_argument left) (annotated_app_argument right)) as [argument_conversion].
  pose proof (converted := reconstructed_application_conversion wfΣ hInj
    head_conversion argument_conversion (annotated_app_head right)).
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_mkApps_heterogeneous_conversion {Γ f g args args'}
  (heads : template_heterogeneous_conversion Σ Γ f g)
  (arguments : All2 (fun a b =>
    template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) args args') :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  induction arguments in f, g, heads |- *; [exact heads|].
  apply IHarguments. exact (template_application_heterogeneous_conversion heads r).
Qed.

(** This is the structural application step of the syntactic-shortcut
    induction. Recursive soundness is needed only at the smaller budget. *)
Theorem template_syntactic_spines_sound fuel Γ f g args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (heads : TemplateSyntacticComparison.template_syntax_equal fuel (trans f) (trans g) = true)
  (arguments : forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel)
    (map (fun a => trans a.(aa_arg)) args)
    (map (fun a => trans a.(aa_arg)) args') = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  apply template_mkApps_heterogeneous_conversion; [exact (smaller Γ f g heads)|].
  induction args as [|a args ih] in args', arguments |- *;
    destruct args' as [|b args']; cbn in arguments; try discriminate; [constructor|].
  apply andb_true_iff in arguments as [head tail].
  constructor; [exact (smaller Γ a.(aa_arg) b.(aa_arg) head)|exact (ih _ tail)].
Qed.
(** Soundness of the actual structural shortcut on ordinary application
    spines. Saturated global heads retain their separate origin prefix above;
    their bare Template heads are not passed to the typed induction premise. *)
Theorem template_syntactic_stopped_application_sound fuel Γ f g args args'
  (left_head : isApp f = false) (right_head : isApp g = false)
  (left_nonempty : args <> []) (right_nonempty : args' <> [])
  (left_stopped : template_surface_step (trans (mkApps f args)) = None)
  (right_stopped : template_surface_step (trans (mkApps g args')) = None)
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (mkApps f args)) (trans (mkApps g args')) = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  intros T U left right.
  pose proof (left_prefix := template_application_spine_no_prefix left_nonempty left).
  pose proof (right_prefix := template_application_spine_no_prefix right_nonempty right).
  pose proof (left_shape := template_trans_application_spine f args left_head left_prefix left_nonempty).
  pose proof (right_shape := template_trans_application_spine g args' right_head right_prefix right_nonempty).
  rw left_shape in left_stopped. rw right_shape in right_stopped.
  rw left_shape right_shape in accepted.
  destruct (template_syntactic_application_components fuel _ _ _ _
    left_stopped right_stopped accepted) as [heads arguments].
  exact (template_syntactic_spines_sound fuel Γ f g args args' smaller heads arguments T U left right).
Qed.
(** For two source application spines, this step also covers surface
    contractions on either side. Every recursive comparison uses the
    predecessor budget. *)
Theorem template_syntactic_application_sound fuel Γ f g args args'
  (left_head : isApp f = false) (right_head : isApp g = false)
  (left_nonempty : args <> []) (right_nonempty : args' <> [])
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (mkApps f args)) (trans (mkApps g args')) = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  intros T U left right.
  destruct (eqb_template_term (trans (mkApps f args)) (trans (mkApps g args')))
    eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    pose proof (left_prefix := template_application_spine_no_prefix left_nonempty left).
    pose proof (right_prefix := template_application_spine_no_prefix right_nonempty right).
    rw (template_trans_application_spine f args left_head left_prefix left_nonempty)
      (template_trans_application_spine g args' right_head right_prefix right_nonempty) in identical.
    destruct (template_syntactic_identical_application_components fuel _ _ _ _ identical)
      as [heads arguments].
    exact (template_syntactic_spines_sound fuel Γ f g args args'
      smaller heads arguments T U left right).
  - pose proof (checked := accepted).
    cbn [TemplateSyntacticComparison.template_syntax_equal] in checked.
    rw identical in checked.
    destruct (template_surface_step (trans (mkApps f args))) as [raw_left|] eqn:left_step.
    + destruct (template_surface_step_sound wfΣ hInj left left_step)
        as [v [erased converted]].
      rw -erased in checked.
      destruct (smaller Γ v (mkApps g args') checked T U
        (cumul_typing wfΣ _ Conv _ _ _ converted).2 right) as [rest].
      apply sq. eapply cumul_Trans.
      * exact (typing_closed_context (wfΣ := wfΣ) left).
      * exact converted.
      * exact rest.
    + destruct (template_surface_step (trans (mkApps g args'))) as [raw_right|] eqn:right_step.
      * destruct (template_surface_step_sound wfΣ hInj right right_step)
          as [v [erased converted]].
        rw -erased in checked.
        destruct (smaller Γ (mkApps f args) v checked T U left
          (cumul_typing wfΣ _ Conv _ _ _ converted).2) as [rest].
        pose proof (back := conversion_retype wfΣ
          (cumul_Sym typing Σ Γ Conv _ _ _ converted)
          (cumul_typing wfΣ _ Conv _ _ _ rest).2).
        apply sq. eapply cumul_Trans.
        -- exact (typing_closed_context (wfΣ := wfΣ) left).
        -- exact rest.
        -- exact back.
      * exact (template_syntactic_stopped_application_sound fuel Γ f g args args'
          left_head right_head left_nonempty right_nonempty left_step right_step
          smaller accepted T U left right).
Qed.
End SpineCongruence.

Section GlobalCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Each argument is compared at the type obtained from the left telescope.
    The right-hand typing supplies an independent type for the recursive
    premise; its original dependent telescope need not be identical. *)
Lemma template_heterogeneous_telescope {Γ args args' tel}
  (walk : ctx_inst (typing Σ) Γ args tel)
  (right_arguments : All (fun b => ∑ B, typing Σ Γ b B) args')
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  ∥ cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    Γ args args' tel ∥.
Proof.
  induction walk as [|na sd t a args tel typed walk ih|na sd b t args tel walk ih]
    in args', right_arguments, pairs |- *.
  - depelim pairs. apply sq. constructor.
  - depelim pairs. depelim right_arguments.
    match goal with witness : ∑ B, typing Σ Γ _ B |- _ =>
      destruct witness as [B right] end.
    destruct (t0 _ _ typed right) as [converted].
    destruct (ih _ right_arguments pairs) as [tail].
    apply sq. econstructor; eassumption.
  - destruct (ih _ right_arguments pairs) as [tail].
    apply sq. now constructor.
Qed.

Theorem template_inductive_heterogeneous_conversion {Γ ind inst args args'}
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  template_heterogeneous_conversion Σ Γ
    (tInd ind inst args) (tInd ind inst args').
Proof.
  intros A B left right.
  pose proof (right_arguments := template_origin_prefix_typed wfΣ right).
  destruct (inversion_tInd (wfΣ := wfΣ) left)
    as [md [id [local [declared [instance walk]]]]].
  destruct (template_heterogeneous_telescope walk right_arguments pairs) as [arguments].
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tInd ind inst args) (tInd ind inst args') (tSort (subst_instance inst id.(ind_sort)))).
  { eapply cumul_Ind; try eassumption.
    apply cmp_universe_instance_refl. intro z. reflexivity. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_constructor_heterogeneous_conversion {Γ ind k inst args args'}
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  template_heterogeneous_conversion Σ Γ
    (tConstruct ind k inst args) (tConstruct ind k inst args').
Proof.
  intros A B left right.
  pose proof (right_arguments := template_origin_prefix_typed wfΣ right).
  destruct (inversion_tConstruct (wfΣ := wfΣ) left)
    as [md [id [cd [local [declared [instance walk]]]]]].
  destruct (template_heterogeneous_telescope walk right_arguments pairs) as [arguments].
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tConstruct ind k inst args) (tConstruct ind k inst args')
    (cstr_node_type ind md cd inst args)).
  { eapply cumul_Construct; try eassumption.
    apply cmp_universe_instance_refl. intro z. reflexivity. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.
End GlobalCongruence.

(** Only bare symbols are used here. Their saturation arguments are handled
    separately and are the only recursive comparisons on these heads. *)
Definition template_global_head (h : Ast.term) : bool :=
  match h with
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
  | _ => false
  end.

Lemma template_global_syntax_equal fuel h g
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel h g = true) :
  h = g.
Proof.
  destruct h; cbn [template_global_head] in left_global; try discriminate.
  all: destruct g; cbn [template_global_head] in right_global; try discriminate.
  all: destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [now apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical].
  all: cbn [template_surface_step] in accepted; try discriminate.
  all: repeat rw andb_true_iff in accepted;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with h : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in h end;
    congruence.
Qed.

Lemma template_global_mkApps h a args
  (global : template_global_head h = true) :
  Ast.mkApps h (a :: args) = Ast.tApp h (a :: args).
Proof. destruct h; try discriminate global; reflexivity. Qed.

Lemma template_global_spine_stopped h args
  (global : template_global_head h = true) :
  template_surface_step (Ast.mkApps h args) = None.
Proof. destruct h; try discriminate global; destruct args; reflexivity. Qed.

Lemma template_global_spine_mismatch fuel h g a args
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true) :
  TemplateSyntacticComparison.template_syntax_equal fuel h (Ast.tApp g (a :: args)) = false /\
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tApp h (a :: args)) g = false.
Proof.
  destruct h; try discriminate left_global.
  all: destruct g; try discriminate right_global.
  all: destruct fuel; split; reflexivity.
Qed.

Lemma template_syntactic_global_components fuel h g args args'
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.mkApps h args) (Ast.mkApps g args') = true) :
  h = g /\ forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) args args' = true.
Proof.
  destruct args as [|a args], args' as [|b args'].
  - split; [exact (template_global_syntax_equal _ _ _ left_global right_global accepted)|reflexivity].
  - rw (template_global_mkApps g b args' right_global) in accepted.
    cbn [Ast.mkApps] in accepted.
    rw (proj1 (template_global_spine_mismatch _ _ _ _ _ left_global right_global)) in accepted.
    discriminate.
  - rw (template_global_mkApps h a args left_global) in accepted.
    cbn [Ast.mkApps] in accepted.
    rw (proj2 (template_global_spine_mismatch _ _ _ _ _ left_global right_global)) in accepted.
    discriminate.
  - pose proof (left_stopped := template_global_spine_stopped h (a :: args) left_global).
    pose proof (right_stopped := template_global_spine_stopped g (b :: args') right_global).
    rw (template_global_mkApps h a args left_global) in left_stopped.
    rw (template_global_mkApps g b args' right_global) in right_stopped.
    rw (template_global_mkApps h a args left_global)
      (template_global_mkApps g b args' right_global) in accepted.
    destruct (template_syntactic_application_components _ _ _ _ _
      left_stopped right_stopped accepted) as [heads arguments].
    split; [exact (template_global_syntax_equal _ _ _ left_global right_global heads)|exact arguments].
Qed.

Section GlobalSyntax.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_syntactic_arguments_sound fuel Γ args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel)
    (map trans args) (map trans args') = true) :
  All2 (template_heterogeneous_conversion Σ Γ) args args'.
Proof.
  induction args as [|a args ih] in args', accepted |- *;
    destruct args' as [|b args']; cbn in accepted; try discriminate; [constructor|].
  apply andb_true_iff in accepted as [head tail].
  constructor; [exact (smaller Γ a b head)|exact (ih _ tail)].
Qed.

Theorem template_syntactic_inductive_sound fuel Γ ind ind' inst inst' args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tInd ind inst args)) (trans (tInd ind' inst' args')) = true) :
  template_heterogeneous_conversion Σ Γ (tInd ind inst args) (tInd ind' inst' args').
Proof.
  destruct (template_syntactic_global_components fuel (Ast.tInd ind inst) (Ast.tInd ind' inst')
    (map trans args) (map trans args') eq_refl eq_refl accepted)
    as [heads arguments].
  injection heads as <- <-.
  apply (template_inductive_heterogeneous_conversion wfΣ).
  exact (template_syntactic_arguments_sound fuel Γ args args' smaller arguments).
Qed.

Theorem template_syntactic_constructor_sound fuel Γ ind ind' k k' inst inst' args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tConstruct ind k inst args) (tConstruct ind' k' inst' args').
Proof.
  destruct (template_syntactic_global_components fuel (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst')
    (map trans args) (map trans args') eq_refl eq_refl accepted)
    as [heads arguments].
  injection heads as <- <- <-.
  apply (template_constructor_heterogeneous_conversion wfΣ).
  exact (template_syntactic_arguments_sound fuel Γ args args' smaller arguments).
Qed.
End GlobalSyntax.
End TemplateConversionSpine.

(** * [TemplateConversionBinders] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
Module TemplateConversionBinders.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Soundness of the syntactic shortcut under dependent binders. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSpine TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality PCUICConversionCongruence.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The exact-syntax shortcut also supplies smaller-budget comparisons of
    the domain and body. Binder names are ignored; relevance must agree. *)
Lemma template_syntactic_binder_components fuel is_lambda na na' A A' b b'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
    (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b') = true) :
  eq_binder_annot na na' /\
  TemplateSyntacticComparison.template_syntax_equal fuel A A' = true /\
  TemplateSyntacticComparison.template_syntax_equal fuel b b' = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
    (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b') =
    if eqb_template_term
      (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
      (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b')
    then true else eqb na.(binder_relevance) na'.(binder_relevance) &&
      TemplateSyntacticComparison.template_syntax_equal fuel A A' &&
      TemplateSyntacticComparison.template_syntax_equal fuel b b').
  { destruct is_lambda; reflexivity. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    destruct is_lambda; injection identical as <- <- <-;
      split; [reflexivity|split; apply template_syntax_equal_refl
             |reflexivity|split; apply template_syntax_equal_refl].
  - repeat rw andb_true_iff in accepted. destruct accepted as [[annots domains] bodies].
    apply ReflectEq.eqb_eq in annots. exact (conj annots (conj domains bodies)).
Qed.

Section BinderCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Domain acceptance transports the right codomain into the left context
    before the heterogeneous recursive comparison is used. *)
Theorem template_product_heterogeneous_conversion {Γ na na' sa sa' sb sb' A A' B B'}
  (annots : eq_binder_annot na na')
  (domains : template_heterogeneous_conversion Σ Γ A A')
  (codomains : template_heterogeneous_conversion Σ (Γ ,, vass na sa A) B B') :
  template_heterogeneous_conversion Σ Γ
    (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  intros T U left right.
  pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  destruct (domains _ _ domain_left domain_right) as [converted_domains].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_domains).2 domain_right).
  destruct (carry_binder (sq wfΣ) annots sorts (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2)) as [right_codom].
  destruct (codomains _ _ inv_left.2 right_codom) as [converted_codomains].
  apply (proj2 (template_products_conversion_iff wfΣ hInj hNorm left right)).
  exact (conj annots (conj (sq converted_domains) (sq converted_codomains))).
Qed.

(** The lambda's erased codomain cache is recovered from the two typings of
    the right body, after comparing that body at the left codomain. *)
Theorem template_lambda_heterogeneous_conversion {Γ na na' sa sa' sb sb' A A' B B' b b'}
  (annots : eq_binder_annot na na')
  (domains : template_heterogeneous_conversion Σ Γ A A')
  (bodies : template_heterogeneous_conversion Σ (Γ ,, vass na sa A) b b') :
  template_heterogeneous_conversion Σ Γ
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  intros T U left right.
  pose proof (inv_left := inversion_tLambda (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tLambda (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  destruct (domains _ _ domain_left domain_right) as [converted_domains].
  pose proof (sortsA := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_domains).2 domain_right).
  destruct (carry_binder (sq wfΣ) annots sortsA (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2.1)) as [right_codom].
  destruct (carry_binder (sq wfΣ) annots sortsA (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2.2)) as [right_body].
  destruct (bodies _ _ inv_left.2.2 right_body) as [converted_bodies].
  pose proof (converted_codomains := ComputationalSoundness.typing_types_comparison wfΣ
    (cumul_typing wfΣ _ Conv _ _ _ converted_bodies).2 right_body inv_left.2.1).
  pose proof (sortsB := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_codomains).2 right_codom).
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b') (tProd na sa sb A B)).
  { eapply cumul_Lambda; try eassumption.
    - exact (typing_wf_sort wfΣ domain_right).
    - exact (typing_wf_sort wfΣ inv_right.2.1).
    - exact inv_left.1. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_syntactic_product_sound fuel Γ na na' sa sa' sb sb' A A' B B'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tProd na sa sb A B)) (trans (tProd na' sa' sb' A' B')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  destruct (template_syntactic_binder_components fuel false na na'
    (trans A) (trans A') (trans B) (trans B') accepted) as [annots [domains bodies]].
  apply template_product_heterogeneous_conversion; [exact annots| |].
  - exact (smaller Γ A A' domains).
  - exact (smaller (Γ ,, vass na sa A) B B' bodies).
Qed.

Theorem template_syntactic_lambda_sound fuel Γ na na' sa sa' sb sb' A A' B B' b b'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tLambda na sa sb A B b)) (trans (tLambda na' sa' sb' A' B' b')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  destruct (template_syntactic_binder_components fuel true na na'
    (trans A) (trans A') (trans b) (trans b') accepted) as [annots [domains bodies]].
  apply template_lambda_heterogeneous_conversion; [exact annots| |].
  - exact (smaller Γ A A' domains).
  - exact (smaller (Γ ,, vass na sa A) b b' bodies).
Qed.
End BinderCongruence.
End TemplateConversionBinders.

(** * [TemplateConversionCoherence] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateAnnotationRecovery TemplateFixpointCompleteness PCUICSafeConversionComplete.
Module TemplateConversionCoherence.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Erasing annotations does not identify nonconvertible well-typed terms.

    Recovery is used only in the proofs: its determinism provides a common
    intermediate term. The direct Template comparison does not call recovery.
    The hypotheses below are the existing annotation-recovery hypotheses,
    including explicit annotation invariance of the abstract guard. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain.
Import PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound.
Import PCUICToTemplate.
Import TemplateAnnotationRecovery TemplateFixpointCompleteness TemplateMetadataCompleteness PCUICSafeConversionComplete TemplateConversion TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionReduction.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Coherence.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf).

(** A common successful inference run provides the same subject even
    when the two sources were assigned different types. This is a proof-only
    reconstruction: the executable direct comparator does not call it. *)
Theorem typed_erasure_common_reconstruction {Γ t u A B}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u B) (erased : trans t = trans u) :
  ∥ {v : term & cumulSpec0 typing Σ Γ Conv t v A * cumulSpec0 typing Σ Γ Conv u v B} ∥.
Proof.
  pose (hwΓ := sq (typing_wf_local ht)).
  destruct (infer_typed_template_annotations_complete wfΣ hInj hNorm hComparison
    guards compatible ht hwΓ) as [nt complete_t].
  destruct (infer_typed_template_annotations_complete wfΣ hInj hNorm hComparison
    guards compatible hu hwΓ) as [nu complete_u].
  destruct (complete_t (Nat.max nt nu) (Nat.le_max_l nt nu))
    as [left [found_left conv_left]].
  destruct (complete_u (Nat.max nt nu) (Nat.le_max_r nt nu))
    as [right [found_right conv_right]].
  pose (subject := fun raw => option_map (fun r => r.π1)
    (infer_template_annotations wfΣ hInj hNorm hComparison guards
      (Nat.max nt nu) Γ hwΓ raw)).
  assert (left_subject : subject (trans t) = Some left.π1).
  { unfold subject. now rw found_left. }
  assert (right_subject : subject (trans u) = Some right.π1).
  { unfold subject. now rw found_right. }
  pose proof (eq_trans (eq_sym left_subject)
    (eq_trans (f_equal subject erased) right_subject)) as common.
  injection common as same. rw -same in conv_right.
  destruct conv_left as [conv_left], conv_right as [conv_right].
  apply sq. exists left.π1. exact (conv_left, conv_right).
Qed.

(** Exact erasure also gives conversion when the sources initially have
    different assigned types. The common reconstruction can be retyped at
    the left source's type before joining the two conversions. *)
Theorem typed_erasure_heterogeneous_conversion {Γ t u A B}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u B) (erased : trans t = trans u) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  destruct (typed_erasure_common_reconstruction ht hu erased) as [[v [left right]]].
  pose proof (at_A := (cumul_typing wfΣ _ Conv _ _ _ left).2).
  pose proof (back := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv u v B right) at_A).
  apply sq. eapply cumul_Trans.
  - exact (typing_closed_context (wfΣ := wfΣ) ht).
  - exact left.
  - exact back.
Qed.

(** Any type assigned to one well-typed annotation of a raw term can be
    assigned to every other well-typed annotation of that same raw term. *)
Theorem typed_erasure_retyping {Γ t u A B}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u B) (erased : trans t = trans u) :
  ∥ typing Σ Γ t B ∥.
Proof.
  destruct (typed_erasure_heterogeneous_conversion hu ht (eq_sym erased)) as [converted].
  exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2).
Qed.

Theorem typed_erasure_conversion {Γ t u A s}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
  (hAs : typing Σ Γ A (tSort s)) (erased : trans t = trans u) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. exact (typed_erasure_heterogeneous_conversion ht hu erased).
Qed.

(** The certified checker must accept equal erasures when the source typing
    premises are established. This rules out the synthetic regression's
    erased-annotation rejection in the well-typed domain. *)
Theorem certified_view_equal_erasure {Γ t u A s}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥) (erased : trans t = trans u) :
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht hu hAs) = true.
Proof.
  apply isconv_term_view_iff.
  destruct ht as [ht], hu as [hu], hAs as [hAs].
  exact (typed_erasure_conversion ht hu hAs erased).
Qed.

(** Conversion itself is independent of the chosen well-typed annotation
    sources on both sides, not only when the two compared erasures are equal. *)
Theorem typed_erasure_conversion_invariant {Γ t t' u u' A s}
  (ht : typing Σ Γ t A) (ht' : typing Σ Γ t' A)
  (hu : typing Σ Γ u A) (hu' : typing Σ Γ u' A)
  (hAs : typing Σ Γ A (tSort s))
  (left_erased : trans t = trans t') (right_erased : trans u = trans u') :
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ <->
   ∥ cumulSpec0 typing Σ Γ Conv t' u' A ∥).
Proof.
  destruct (typed_erasure_conversion ht ht' hAs left_erased) as [left].
  destruct (typed_erasure_conversion hu hu' hAs right_erased) as [right].
  pose proof (closed := typing_closed_context (wfΣ := wfΣ) ht).
  split; intros [converted]; apply sq.
  - eapply cumul_Trans; [exact closed|apply cumul_Sym; exact left|].
    eapply cumul_Trans; [exact closed|exact converted|exact right].
  - eapply cumul_Trans; [exact closed|exact left|].
    eapply cumul_Trans; [exact closed|exact converted|now apply cumul_Sym].
Qed.

Theorem certified_view_erasure_invariant {Γ t t' u u' A s}
  (ht : ∥ typing Σ Γ t A ∥) (ht' : ∥ typing Σ Γ t' A ∥)
  (hu : ∥ typing Σ Γ u A ∥) (hu' : ∥ typing Σ Γ u' A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥)
  (left_erased : trans t = trans t') (right_erased : trans u = trans u') :
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht hu hAs) =
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht' hu' hAs).
Proof.
  assert (invariant : ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ <->
    ∥ cumulSpec0 typing Σ Γ Conv t' u' A ∥).
  { destruct ht as [ht0], ht' as [ht0'], hu as [hu0], hu' as [hu0'], hAs as [hAs0].
    exact (typed_erasure_conversion_invariant ht0 ht0' hu0 hu0' hAs0 left_erased right_erased). }
  destruct invariant as [forward backward].
  destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
      (sq hComparison) ht hu hAs) as [converted|error rejected];
    destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
      (sq hComparison) ht' hu' hAs) as [converted'|error' rejected'];
    cbn; try reflexivity.
  - exfalso. exact (rejected' (forward converted)).
  - exfalso. exact (rejected (backward converted')).
Qed.

(** Direct reflexivity is sound even when the annotated sources differ.
    No budget is needed, and recovery is absent from the executable side. *)
Theorem template_equal_erasure_agrees declarations universes fuel {Γ t u A s}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥) (erased : trans t = trans u) :
  isconv_template_direct declarations universes fuel (trans_local Γ)
    (trans A) s (trans t) (trans u) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
    (sq hComparison) ht hu hAs)).
Proof.
  rw (certified_view_equal_erasure ht hu hAs erased).
  rw -erased. apply template_compare_reflexive.
Qed.

(** Both sources may take different numbers of contractions and reach
    different annotations of the same raw endpoint. *)
Theorem template_surface_join_conversion {Γ t u A s raw}
  (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
  (hAs : typing Σ Γ A (tSort s))
  (left : template_surface_steps (trans t) raw)
  (right : template_surface_steps (trans u) raw) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  destruct (template_surface_steps_sound wfΣ hInj _ _ left _ _ _ ht eq_refl)
    as [t' [erased_t converted_t]].
  destruct (template_surface_steps_sound wfΣ hInj _ _ right _ _ _ hu eq_refl)
    as [u' [erased_u converted_u]].
  destruct (typed_erasure_conversion
    (cumul_typing wfΣ _ Conv _ _ _ converted_t).2
    (cumul_typing wfΣ _ Conv _ _ _ converted_u).2 hAs
    (eq_trans erased_t (eq_sym erased_u))) as [middle].
  pose proof (closed := typing_closed_context (wfΣ := wfΣ) ht).
  apply sq. eapply cumul_Trans; [exact closed|exact converted_t|].
  eapply cumul_Trans; [exact closed|exact middle|now apply cumul_Sym].
Qed.

Theorem template_surface_join_agrees declarations universes {Γ t u A s raw}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥)
  (left : template_surface_steps (trans t) raw)
  (right : template_surface_steps (trans u) raw)
  (stopped : template_surface_step raw = None) :
  eventually (fun fuel =>
    isconv_template_direct declarations universes fuel (trans_local Γ)
      (trans A) s (trans t) (trans u) =
    Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm)
      (sq hComparison) ht hu hAs))).
Proof.
  assert (certified : conversion_answer (isconv_term_view (sq wfΣ) (sq hInj)
      (sq hNorm) (sq hComparison) ht hu hAs) = true).
  { apply isconv_term_view_iff.
    destruct ht as [ht], hu as [hu], hAs as [hAs].
    exact (template_surface_join_conversion ht hu hAs left right). }
  destruct (template_surface_join_accepted _ _ _ left right stopped) as [bound complete].
  exists bound. intros fuel enough. rw certified.
  unfold isconv_template_direct, template_compare, template_compare_with.
  now rw (complete fuel enough).
Qed.

End Coherence.
End TemplateConversionCoherence.

(** * [TemplateConversionSyntactic] *)
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require TemplateBidirectional.
Module TemplateConversionSyntactic.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Soundness of the direct Template syntactic shortcut. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICAnnotatedSpine PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICCases PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICConversionBoundary PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICCtxInst PCUICEquality PCUICWfUniverses.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalSound PCUICNormalComplete PCUICUnivSubstitutionConv PCUICAlphaCase PCUICComputationalNormalSound PCUICNormalComparisonInduction.
Import PCUICContextConversionTyp PCUICClosedTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSpine TemplateConversionBinders TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality TemplateElaborationCompleteness TemplateProjectionCompleteness PCUICConversionCongruence TemplateConversionReduction TemplateConversionCoherence TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete TemplateMetadataCompleteness.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_syntactic_projection_components fuel p p' c c'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tProj p c) (Ast.tProj p' c') = true) :
  p = p' /\ TemplateSyntacticComparison.template_syntax_equal fuel c c' = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tProj p c) (Ast.tProj p' c') =
    if eqb_template_term (Ast.tProj p c) (Ast.tProj p' c') then true else
      eqb p p' && TemplateSyntacticComparison.template_syntax_equal fuel c c').
  { reflexivity. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    injection identical as <- <-. split; [reflexivity|apply template_syntax_equal_refl].
  - apply andb_true_iff in accepted as [projections scrutinees].
    apply ReflectEq.eqb_eq in projections. exact (conj projections scrutinees).
Qed.

Section ProjectionSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Type uniqueness recovers the erased universe instances and parameter
    comparisons from the scrutinees, including dependent parameter lets. *)
Theorem template_projection_heterogeneous_conversion {Γ p u u' pars pars' s s' c c'}
  (scrutinees : template_heterogeneous_conversion Σ Γ c c') :
  template_heterogeneous_conversion Σ Γ
    (tProj p u pars s c) (tProj p u' pars' s' c').
Proof.
  intros T U left right.
  destruct (annotated_projection_inversion left)
    as [md [id [cd [pd [declared [cu [hc [count [walk [sorted [compat retarget]]]]]]]]]]].
  destruct (annotated_projection_inversion right)
    as [md' [id' [cd' [pd' [declared' [cu' [hc' [count' [walk' [sorted' [compat' retarget']]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (scrutinees _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  destruct (reconstructed_type_conversion wfΣ converted_scrutinees hc') as [q compared_types].
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [md0 [id0 [declared0 [instance [instance' [instances arguments]]]]]].
  assert (same : md0 = md' /\ id0 = id').
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared')))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  rw (projection_parameter_telescope wfΣ declared' u) in arguments.
  assert (sorts : compare_sort Σ Conv s s').
  { eapply compare_sort_trans; [symmetry; exact compat|].
    eapply compare_sort_trans; [|exact compat'].
    apply (compare_sort_substu _ Conv). exact instances. }
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s c) (tProj p u' pars' s' c')
    (subst0 (c :: List.rev pars) pd'.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    exact (typing_wf_sort wfΣ sorted'). }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_syntactic_projection_sound fuel Γ p p' u u' pars pars' s s' c c'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tProj p u pars s c)) (trans (tProj p' u' pars' s' c')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tProj p u pars s c) (tProj p' u' pars' s' c').
Proof.
  destruct (template_syntactic_projection_components fuel p p' (trans c) (trans c') accepted)
    as [<- compared].
  apply template_projection_heterogeneous_conversion. exact (smaller Γ c c' compared).
Qed.
End ProjectionSoundness.

Lemma template_syntactic_case_components fuel ci ci' p p' c c' brs brs'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') = true) :
  ci = ci' /\
  TemplateSyntacticComparison.template_syntax_equal fuel c c' = true /\
  TemplateSyntacticComparison.template_syntax_equal fuel p.(Ast.preturn) p'.(Ast.preturn) = true /\
  forallb2 (fun b b' => TemplateSyntacticComparison.template_syntax_equal fuel
    b.(Ast.bbody) b'.(Ast.bbody)) brs brs' = true.
Proof.
  cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted.
  destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    injection identical as <- <- <- <-. split; [reflexivity|].
    split; [apply template_syntax_equal_refl|].
    split; [apply template_syntax_equal_refl|].
    induction brs as [|b brs ih]; [reflexivity|].
    cbn [forallb2]. now rw template_syntax_equal_refl ih.
  - cbn [template_surface_step] in accepted.
    repeat rw andb_true_iff in accepted.
    destruct accepted as [[[[[[info params] instances] contexts] returns] scrutinees] branches].
    apply ReflectEq.eqb_eq in info.
    split; [exact info|]. split; [exact scrutinees|]. split; [exact returns|].
    induction brs as [|b brs ih] in brs', branches |- *;
      destruct brs' as [|b' brs']; cbn in branches; try discriminate; [reflexivity|].
    repeat rw andb_true_iff in branches.
    destruct branches as [[branch_contexts body] tail].
    cbn [forallb2]. rw body. cbn. exact (ih _ tail).
Qed.

Section CaseSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_case_branch_heterogeneous {Γ ci md id p p' c c' brs brs' T U k cd br br'}
  (left : typing Σ Γ (tCase ci p c brs) T)
  (right : typing Σ Γ (tCase ci p' c' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))
  (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
  (judge_left : branch_judgement (Σ := Σ) Γ ci md id p p.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd br)
  (judge_right : branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd br')
  (bodies : forall Δ, template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) :
  ∥ cumul_branch (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p br br'
    (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 ∥.
Proof.
  destruct (case_branch_ctx_conv (sq wfΣ) instances declared
    (sq judge_left.1) (sq judge_right.1) (sq judge_left.2.1) (sq judge_right.2.1)
    (sq left) (sq right) (sq arguments)) as [contexts].
  pose proof (moved := context_conversion_typing (wfΣ := wfΣ)
    contexts judge_left.2.1 judge_right.2.2.1).
  pose proof (compared := bodies _ _ _ judge_left.2.2.1 moved).
  exact (branch_comparison_alpha compared (sq judge_left.1) (sq judge_right.1)).
Qed.

Lemma template_case_branches_heterogeneous {Γ ci md id p p' c c' brs brs' T U}
  (left : typing Σ Γ (tCase ci p c brs) T)
  (right : typing Σ Γ (tCase ci p' c' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (bodies : All2 (fun br br' => forall Δ,
    template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) brs brs') :
  ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    Γ p brs brs' typs ∥.
Proof.
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
  destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
  destruct (case_branches_judgements (sq branches')) as [judges'].
  assert (walk : forall n ctors bs bs',
    All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) n ctors bs ->
    All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) n ctors bs' ->
    All2 (fun br br' => forall Δ,
      template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) bs bs' ->
    ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
      Γ p bs bs' typs ∥).
  { intros n ctors bs bs' jl.
    induction jl as [|n cd br ctors bs judge tail ih] in bs' |- *; intros jr pairs.
    - depelim jr. apply sq. exists []. constructor.
    - depelim jr. depelim pairs.
      destruct judge as [hd jleft].
      destruct (template_case_branch_heterogeneous left right instances arguments
        hd jleft b t) as [compared].
      destruct (ih _ jr pairs) as [[typs compared_tail]].
      apply sq. exists ((case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n cd).2 :: typs).
      constructor; assumption. }
  exact (walk _ _ _ _ judges judges' bodies).
Qed.

Theorem template_case_heterogeneous_conversion {Γ ci p p' c c' brs brs'}
  (scrutinees : template_heterogeneous_conversion Σ Γ c c')
  (returns : forall Δ, template_heterogeneous_conversion Σ Δ p.(preturn) p'.(preturn))
  (branches : All2 (fun br br' => forall Δ,
    template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) brs brs') :
  template_heterogeneous_conversion Σ Γ (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
  intros T U left right.
  destruct (inversion_tCase (wfΣ := wfΣ) left)
    as [md [id [indices [ps [declared rest]]]]].
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
  destruct (scrutinees _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  pose proof (compared_types := ComputationalSoundness.typing_types_comparison wfΣ
    (cumul_typing wfΣ _ Conv _ _ _ converted_scrutinees).2 hc' head).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [md0 [id0 [declared0 [instance [instance' [instances arguments]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  assert (typed_arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact arguments|]. intros a b A compared.
    exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
  destruct (case_predicate_ctx_conv (sq wfΣ) instances declared
    (sq left) (sq right) (sq typed_arguments)) as [contexts].
  pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
    contexts (typing_wf_local hret) hret').
  destruct (returns _ _ _ hret right_return) as [converted_returns].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
  pose proof (converted_branches := template_case_branches_heterogeneous
    left right instances typed_arguments declared branches).
  exact (case_frame_conversion (sq wfΣ) instances sorts declared (sq left) (sq right)
    (sq typed_arguments) (sq converted_scrutinees) (sq converted_returns) converted_branches).
Qed.

Theorem template_syntactic_case_sound fuel Γ ci ci' p p' c c' brs brs'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = true) :
  template_heterogeneous_conversion Σ Γ (tCase ci p c brs) (tCase ci' p' c' brs').
Proof.
  destruct (template_syntactic_case_components fuel ci ci' _ _ _ _ _ _ accepted)
    as [<- [scrutinees [returns branches]]].
  apply template_case_heterogeneous_conversion.
  - exact (smaller Γ c c' scrutinees).
  - intro Δ. exact (smaller Δ p.(preturn) p'.(preturn) returns).
  - induction brs as [|br brs ih] in brs', branches |- *;
      destruct brs' as [|br' brs']; cbn in branches; try discriminate; [constructor|].
    apply andb_true_iff in branches as [body tail].
    constructor; [intro Δ; exact (smaller Δ br.(bbody) br'.(bbody) body)|exact (ih _ tail)].
Qed.
End CaseSoundness.

Section RecursiveSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Definition template_recursive_components Γ (d e : def sort term) : Prop :=
  d.(rarg) = e.(rarg) /\ eq_binder_annot d.(dname) e.(dname) /\
  template_heterogeneous_conversion Σ Γ d.(dtype) e.(dtype) /\
  forall Δ, template_heterogeneous_conversion Σ Δ d.(dbody) e.(dbody).

Lemma template_recursive_block_heterogeneous {Γ ds es}
  (left_context : wf_local Σ (Γ ,,, fix_context ds))
  (left_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
  (right_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) es)
  (left_bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
  (right_bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es)
  (components : All2 (template_recursive_components Γ) ds es) :
  ∥ cumul_mfixpoint (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    (compare_sort Σ Conv) Γ ds es ∥.
Proof.
  assert (type_relations : ∥ All2 (fun d e =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) e.(dtype) (tSort d.(dsort)) *
    (typing Σ Γ e.(dtype) (tSort d.(dsort)) *
    (eq_binder_annot d.(dname) e.(dname) * compare_sort Σ Conv d.(dsort) e.(dsort)))) ds es ∥).
  { apply All2_sq.
    eapply All2_impl; [exact (All2_All_mix_right right_types (All2_All_mix_left left_types components))|].
    intros d e [[typed_left [rarg [annots [types bodies]]]] typed_right].
    destruct (def_type_typing (sq typed_left)) as [tl].
    destruct (def_type_typing (sq typed_right)) as [tr].
    destruct (types _ _ tl tr) as [compared].
    pose proof (right_at_left := (cumul_typing wfΣ _ Conv _ _ _ compared).2).
    apply sq. exact (compared, (right_at_left, (annots,
      sort_of_type_unique wfΣ hNorm hInj right_at_left tr))). }
  destruct type_relations as [type_relations].
  destruct (recursive_contexts_conv (sq wfΣ) (sq left_context) (sq type_relations)) as [contexts].
  apply All2_sq.
  eapply All2_impl; [exact (All2_All_mix_right right_bodies
    (All2_All_mix_left left_bodies (All2_prod _ _ _ _ type_relations components)))|].
  intros d e [[typed_left [types [rarg [annots [heads bodies]]]]] typed_right].
  destruct (def_body_typing (sq typed_left)) as [bl].
  destruct (def_body_typing (sq typed_right)) as [br].
  pose proof (moved := context_conversion_typing (wfΣ := wfΣ) contexts left_context br).
  destruct (bodies _ _ _ bl moved) as [compared].
  apply sq. exact (types.1, (compared, (rarg, (annots, types.2.2.2)))).
Qed.

Theorem template_recursive_heterogeneous_conversion {Γ ds es k} is_cofix
  (components : All2 (template_recursive_components Γ) ds es) :
  template_heterogeneous_conversion Σ Γ
    (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es k).
Proof.
  intros T U left right.
  assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
  { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|
      exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
  assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|
      exact (fix_block_data (sq wfΣ) (sq left))]. }
  assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|
      exact (fix_block_data (sq wfΣ) (sq right))]. }
  destruct left_context as [left_context], left_data as [[lt lb]], right_data as [[rt rb]].
  destruct (template_recursive_block_heterogeneous left_context lt rt lb rb components) as [block].
  apply sq. destruct is_cofix.
  - destruct (inversion_tCoFix (wfΣ := wfΣ) left)
      as [decl [local [guard [selected [types [bodies wf_block]]]]]].
    destruct (inversion_tCoFix (wfΣ := wfΣ) right)
      as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
    eapply conversion_retype; [exact wfΣ| |exact left].
    eapply cumul_CoFix; eassumption.
  - destruct (inversion_tFix (wfΣ := wfΣ) left)
      as [decl [local [guard [selected [types [bodies wf_block]]]]]].
    destruct (inversion_tFix (wfΣ := wfΣ) right)
      as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
    eapply conversion_retype; [exact wfΣ| |exact left].
    eapply cumul_Fix; eassumption.
Qed.

Lemma template_syntactic_recursive_components fuel Γ ds es
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : forallb2 (template_definition_syntax fuel)
    (map template_erased_definition ds) (map template_erased_definition es) = true) :
  All2 (template_recursive_components Γ) ds es.
Proof.
  induction ds as [|d ds ih] in es, accepted |- *;
    destruct es as [|e es]; cbn [map forallb2] in accepted; try discriminate; [constructor|].
  apply andb_true_iff in accepted as [definition tail].
  change (TemplateSyntacticComparison.template_syntax_equal fuel (trans d.(dtype)) (trans e.(dtype)) &&
    TemplateSyntacticComparison.template_syntax_equal fuel (trans d.(dbody)) (trans e.(dbody)) &&
    eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) = true) in definition.
  apply andb_true_iff in definition as [prefix names].
  apply andb_true_iff in prefix as [prefix recursive_arguments].
  apply andb_true_iff in prefix as [types bodies].
  apply ReflectEq.eqb_eq in recursive_arguments. apply ReflectEq.eqb_eq in names.
  constructor; [|exact (ih _ tail)].
  split; [exact recursive_arguments|]. split; [exact names|].
  split; [exact (smaller Γ d.(dtype) e.(dtype) types)|].
  intro Δ. exact (smaller Δ d.(dbody) e.(dbody) bodies).
Qed.

Theorem template_syntactic_recursive_sound fuel Γ is_cofix ds es k l
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = true) :
  template_heterogeneous_conversion Σ Γ
    (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es l).
Proof.
  assert (raw : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix (map template_erased_definition ds) k
     else Ast.tFix (map template_erased_definition ds) k)
    (if is_cofix then Ast.tCoFix (map template_erased_definition es) l
     else Ast.tFix (map template_erased_definition es) l) = true).
  { destruct is_cofix; exact accepted. }
  destruct (template_recursive_syntax_components fuel is_cofix _ _ _ _ raw) as [<- definitions].
  apply template_recursive_heterogeneous_conversion.
  exact (template_syntactic_recursive_components fuel Γ ds es smaller definitions).
Qed.
End RecursiveSoundness.

(** Stopped comparisons preserve the outer constructor. Flattened global
    spines need the finer distinction below between ordinary and global apps. *)
Definition template_syntactic_tag (t : Ast.term) : nat :=
  match t with
  | Ast.tRel _ => 0 | Ast.tVar _ => 1 | Ast.tEvar _ _ => 2 | Ast.tSort _ => 3
  | Ast.tCast _ _ _ => 4 | Ast.tProd _ _ _ => 5 | Ast.tLambda _ _ _ => 6
  | Ast.tLetIn _ _ _ _ => 7 | Ast.tApp _ _ => 8 | Ast.tConst _ _ => 9
  | Ast.tInd _ _ => 10 | Ast.tConstruct _ _ _ => 11 | Ast.tCase _ _ _ _ => 12
  | Ast.tProj _ _ => 13 | Ast.tFix _ _ => 14 | Ast.tCoFix _ _ => 15
  | Ast.tInt _ => 16 | Ast.tFloat _ => 17 | Ast.tString _ => 18 | Ast.tArray _ _ _ _ => 19
  end.

Lemma template_syntactic_stopped_tag fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_syntactic_tag x = template_syntactic_tag y.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical;
    now subst y].
  rw left_stopped right_stopped in accepted.
  destruct x, y; cbn in accepted; try discriminate; reflexivity.
Qed.

Lemma template_syntactic_stopped_global fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_global_head x = template_global_head y.
Proof.
  pose proof (same := template_syntactic_stopped_tag _ _ _ left_stopped right_stopped accepted).
  destruct x, y; cbn in same; try discriminate; reflexivity.
Qed.

Lemma template_surface_application_head_stopped h args :
  template_surface_step (Ast.tApp h args) = None -> template_surface_step h = None.
Proof.
  destruct h; try reflexivity; cbn [template_surface_step]; try discriminate.
Qed.

Definition template_ordinary_application (t : Ast.term) : bool :=
  match t with Ast.tApp h _ => negb (template_global_head h) | _ => false end.

Lemma template_syntactic_stopped_application_origin fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_ordinary_application x = template_ordinary_application y.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical; now subst y].
  rw left_stopped right_stopped in accepted.
  destruct x, y; try discriminate accepted; try reflexivity.
  apply andb_true_iff in accepted as [heads arguments].
  unfold template_ordinary_application.
  rw (template_syntactic_stopped_global _ _ _
    (template_surface_application_head_stopped _ _ left_stopped)
    (template_surface_application_head_stopped _ _ right_stopped) heads).
  reflexivity.
Qed.

Section SourceShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_product_head_not_raw_global {Γ f na sa sb A B}
  (typed : typing Σ Γ f (tProd na sa sb A B)) :
  template_global_head (trans f) = false.
Proof.
  pose proof (not_saturated := template_product_head_not_saturated wfΣ hInj typed).
  destruct f; try reflexivity; try contradiction.
  - cbn [trans Ast.mkApps]. destruct (trans f3); reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.

(** Typing rules out applying a saturated global node. Consequently the
    raw ordinary-application test recovers the source application shape. *)
Lemma template_source_application_origin {Γ t T} (typed : typing Σ Γ t T) :
  template_ordinary_application (trans t) = isApp t.
Proof.
  destruct t; try reflexivity.
  - lazymatch type of typed with typing _ _ ?subject _ =>
      change (template_ordinary_application (trans subject) = true);
      remember subject as app eqn:source end.
    destruct (decompose_app app) as [f args] eqn:decomposed.
    pose proof (head_not_app := decompose_app_notApp _ _ _ decomposed).
    pose proof (rebuilt := decompose_app_inv decomposed).
    assert (nonempty : args <> []).
    { intro empty. subst args. cbn in rebuilt.
      rw -rebuilt source in head_not_app. discriminate. }
    rw rebuilt in typed |- *.
    pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
    rw (template_trans_application_spine f args head_not_app no_prefix nonempty).
    destruct args as [|a args]; [contradiction|].
    change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
    destruct (template_mkApps_components_typed typed) as [[F head] tail].
    cbn [template_ordinary_application].
    rw (template_product_head_not_raw_global (annotated_app_head head)).
    reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.
End SourceShape.

Definition template_syntactic_leaf (t : Ast.term) : bool :=
  match t with Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ => true | _ => false end.

Lemma template_syntactic_leaf_equal fuel x y
  (left_leaf : template_syntactic_leaf x = true)
  (right_leaf : template_syntactic_leaf y = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) : x = y.
Proof.
  destruct x; try discriminate left_leaf.
  all: destruct y; try discriminate right_leaf.
  all: destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [now apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical].
  all: cbn [template_surface_step] in accepted; try discriminate;
    repeat rw andb_true_iff in accepted;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with h : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in h end;
    congruence.
Qed.

Section StoppedSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_source_supported {Γ t T} (typed : typing Σ Γ t T) :
  match t with tVar _ | tEvar _ _ | tPrim _ => False | _ => True end.
Proof.
  destruct (typing_head_chain typed) as [C [canonical chain]].
  destruct t; try exact I; depelim canonical.
Qed.

Lemma template_syntactic_source_application_sound fuel Γ t u
  (left_app : isApp t = true) (right_app : isApp u = true)
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel) (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  destruct (decompose_app t) as [f args] eqn:decomposed.
  destruct (decompose_app u) as [g args'] eqn:decomposed'.
  pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
  pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
  pose proof (left_rebuilt := decompose_app_inv decomposed).
  pose proof (right_rebuilt := decompose_app_inv decomposed').
  assert (left_nonempty : args <> []).
  { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
  assert (right_nonempty : args' <> []).
  { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
  rw left_rebuilt right_rebuilt in accepted |- *.
  exact (template_syntactic_application_sound wfΣ hInj fuel Γ f g args args'
    left_head right_head left_nonempty right_nonempty smaller accepted).
Qed.

(** Assemble all structural families under one predecessor-budget premise.
    Surface contractions and exact erasure are handled by the outer induction. *)
Theorem template_syntactic_stopped_sound fuel Γ t u
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (left_stopped : template_surface_step (trans t) = None)
  (right_stopped : template_surface_step (trans u) = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel) (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  intros T U left right.
  pose proof (origins := template_syntactic_stopped_application_origin _ _ _ left_stopped right_stopped accepted).
  rw (template_source_application_origin wfΣ hInj left)
    (template_source_application_origin wfΣ hInj right) in origins.
  destruct (isApp t) eqn:left_app.
  - assert (right_app : isApp u = true) by congruence.
    exact (template_syntactic_source_application_sound fuel Γ t u left_app right_app
      smaller accepted T U left right).
  - assert (right_app : isApp u = false) by congruence.
    pose proof (supported_left := template_source_supported left).
    pose proof (supported_right := template_source_supported right).
    pose proof (tags := template_syntactic_stopped_tag _ _ _ left_stopped right_stopped accepted).
    destruct t; try discriminate left_app; try contradiction.
    all: destruct u; try discriminate right_app; try contradiction.
    all: try solve [eapply (template_syntactic_product_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_lambda_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_projection_sound wfΣ hInj); eassumption].
    all: try solve [eapply (template_syntactic_case_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_inductive_sound wfΣ); eassumption].
    all: try solve [eapply (template_syntactic_constructor_sound wfΣ); eassumption].
    all: try solve [eapply (template_syntactic_recursive_sound wfΣ hInj hNorm fuel Γ false); eassumption].
    all: try solve [eapply (template_syntactic_recursive_sound wfΣ hInj hNorm fuel Γ true); eassumption].
    all: try discriminate left_stopped; try discriminate right_stopped.
    all: cbn [trans template_syntactic_tag Ast.mkApps] in tags; try discriminate tags.
    all: try solve [
      lazymatch type of accepted with
      | TemplateSyntacticComparison.template_syntax_equal ?n ?x ?y = true =>
        pose proof (same := template_syntactic_leaf_equal n x y eq_refl eq_refl accepted)
      end; injection same; intros; subst; apply sq; now apply cumul_Refl].
    all: try solve [
      lazymatch type of left with typing _ _ ?x _ =>
      lazymatch type of right with typing _ _ ?y _ =>
        destruct (template_syntactic_global_components fuel
          (template_origin_head x) (template_origin_head y)
          (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
          eq_refl eq_refl accepted) as [impossible _]; discriminate impossible
      end end].
    all: repeat match type of tags with
      | context [map trans ?args] => destruct args; cbn [trans Ast.mkApps map template_syntactic_tag] in tags
      end.
    all: discriminate tags.
Qed.
End StoppedSoundness.

Lemma template_forallb2_mono {X Y} (p q : X -> Y -> bool) xs ys
  (related : forall x y, p x y = true -> q x y = true) :
  forallb2 p xs ys = true -> forallb2 q xs ys = true.
Proof.
  intro checked. apply All2_forallb2.
  eapply All2_impl; [exact (forallb2_All2 checked)|].
  intros x y h. exact (related x y h).
Qed.

Local Ltac template_promote_syntax ih :=
  repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end;
  first [assumption | apply ih; assumption |
    apply andb_true_iff; split; [template_promote_syntax ih | template_promote_syntax ih] |
    match goal with
    | h : forallb2 ?p ?xs ?ys = true |- forallb2 ?q ?xs ?ys = true =>
      eapply (template_forallb2_mono p q xs ys); [intros a b checked; cbn in checked |- *; template_promote_syntax ih |exact h]
    end].

Lemma template_syntax_equal_incr fuel x y :
  TemplateSyntacticComparison.template_syntax_equal fuel x y = true ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) x y = true.
Proof.
  induction fuel as [|fuel ih] in x, y |- *.
  - cbn [TemplateSyntacticComparison.template_syntax_equal].
    fold TemplateSyntacticComparison.template_syntax_equal.
    destruct (eqb_template_term x y); [reflexivity|discriminate].
  - cbn [TemplateSyntacticComparison.template_syntax_equal].
    fold TemplateSyntacticComparison.template_syntax_equal.
    destruct (eqb_template_term x y); [reflexivity|].
    destruct (template_surface_step x) as [x'|] eqn:left_step; [exact (ih x' y)|].
    destruct (template_surface_step y) as [y'|] eqn:right_step.
    + pose proof (ih x y') as enough.
      cbn [TemplateSyntacticComparison.template_syntax_equal] in enough.
      rw left_step in enough. exact enough.
    + destruct x, y; cbn -[TemplateSyntacticComparison.template_syntax_equal];
      intro checked; try discriminate; template_promote_syntax ih.
Qed.

Lemma template_syntax_equal_monotone lower upper x y (enough : lower <= upper) :
  TemplateSyntacticComparison.template_syntax_equal lower x y = true ->
  TemplateSyntacticComparison.template_syntax_equal upper x y = true.
Proof.
  induction enough; [trivial|]. intro accepted.
  apply template_syntax_equal_incr. exact (IHenough accepted).
Qed.

Lemma template_syntax_equal_eventually fuel x y
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  eventually (fun budget => TemplateSyntacticComparison.template_syntax_equal budget x y = true).
Proof.
  exists fuel. intros budget enough.
  exact (template_syntax_equal_monotone fuel budget x y enough accepted).
Qed.

Section SyntacticSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf).

(** Every successful syntactic shortcut is sound. Normalization remains a
    logical hypothesis; guard annotation invariance supports exact erasure
    coherence. The executable shortcut constructs no annotations. *)
Theorem template_syntactic_sound fuel Γ t u
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  induction fuel as [|fuel smaller] in Γ, t, u, accepted |- *.
  - intros A B left right.
    cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted.
    destruct (eqb_template_term _ _) eqn:identical; [|discriminate].
    apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    exact (typed_erasure_heterogeneous_conversion wfΣ hInj hNorm hComparison
      guards compatible left right identical).
  - intros A B left right.
    pose proof (checked := accepted).
    cbn [TemplateSyntacticComparison.template_syntax_equal] in checked.
    destruct (eqb_template_term _ _) eqn:identical.
    + apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
      exact (typed_erasure_heterogeneous_conversion wfΣ hInj hNorm hComparison
        guards compatible left right identical).
    + destruct (template_surface_step (trans t)) as [raw_left|] eqn:left_step.
      * destruct (template_surface_step_sound wfΣ hInj left left_step) as [v [erased converted]].
        rw -erased in checked.
        destruct (smaller Γ v u checked A B (cumul_typing wfΣ _ Conv _ _ _ converted).2 right) as [rest].
        apply sq. eapply cumul_Trans.
        -- exact (typing_closed_context (wfΣ := wfΣ) left).
        -- exact converted.
        -- exact rest.
      * destruct (template_surface_step (trans u)) as [raw_right|] eqn:right_step.
        -- destruct (template_surface_step_sound wfΣ hInj right right_step) as [v [erased converted]].
           rw -erased in checked.
           destruct (smaller Γ t v checked A B left (cumul_typing wfΣ _ Conv _ _ _ converted).2) as [rest].
           pose proof (back := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ converted)
             (cumul_typing wfΣ _ Conv _ _ _ rest).2).
           apply sq. eapply cumul_Trans.
           ++ exact (typing_closed_context (wfΣ := wfΣ) left).
           ++ exact rest.
           ++ exact back.
        -- exact (template_syntactic_stopped_sound wfΣ hInj hNorm fuel Γ t u
             smaller left_step right_step accepted A B left right).
Qed.

Theorem template_syntactic_certified_agreement declarations universes fuel {Γ t u A s}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
  isconv_template_direct declarations universes fuel (trans_local Γ) (trans A) s
    (trans t) (trans u) = Some true /\
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    left right sorted) = true.
Proof.
  split.
  - unfold isconv_template_direct, template_compare, template_compare_with. now rw accepted.
  - apply isconv_term_view_iff. destruct left as [left], right as [right].
    exact (template_syntactic_sound fuel Γ t u accepted A A left right).
Qed.

(** The fast wrapper adds no remaining shortcut obligation to the worker's
    induction premise. In SProp the common typing justifies irrelevance. *)
Theorem template_compare_with_correct fuel later {Γ A s t u answer}
  (left : typing Σ Γ t A) (right : typing Σ Γ u A)
  (sorted : typing Σ Γ A (tSort s))
  (worker : forall b,
    later (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
    template_verdict Σ Γ A t u b)
  (computed : template_compare_with fuel later
    (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) :
  template_verdict Σ Γ A t u answer.
Proof.
  unfold template_compare_with in computed.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
  - injection computed as <-. split; [intro|intros; reflexivity].
    exact (template_syntactic_sound fuel Γ t u syntactic A A left right).
  - destruct (Sort.is_sprop s) eqn:irrelevant.
    + injection computed as <-. split; [intro|intros; reflexivity].
      apply sq. apply cumul_PI; [exact left|exact right|].
      exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity.
    + exact (worker answer computed).
Qed.

(** Type-directed recursive comparison can use syntactic acceptance even
    before the two inferred types have been compared. The independently
    established input typings suffice for this shortcut. *)
Theorem template_compare_typed_syntactic_correct fuel infer sort_of compare
  {Γ t u T A B s answer}
  (atT : typing Σ Γ t T)
  (left_type : typing Σ Γ t A) (right_type : typing Σ Γ u B)
  (sorted : typing Σ Γ A (tSort s))
  (inferred_left : infer (trans_local Γ) (trans t) = Some (trans A))
  (inferred_right : infer (trans_local Γ) (trans u) = Some (trans B))
  (read_sort : sort_of (trans_local Γ) (trans A) = Some s)
  (types : forall b,
    compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans A) (trans B) = Some b ->
    template_verdict Σ Γ (tSort s) A B b)
  (terms : typing Σ Γ u A -> forall b,
    compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
    template_verdict Σ Γ A t u b)
  (computed : template_compare_typed fuel infer sort_of compare
    (trans_local Γ) (trans t) (trans u) = Some answer) :
  template_verdict Σ Γ T t u answer.
Proof.
  refine (template_compare_typed_correct wfΣ fuel infer sort_of compare atT left_type right_type
    sorted inferred_left inferred_right read_sort _ types terms computed).
  intro syntactic. exact (template_syntactic_sound fuel Γ t u syntactic T B atT right_type).
Qed.

(** An accepted shortcut supplies a stable budget for actual agreement with
    the certified checker. No bound for the recursive worker is required. *)
Theorem template_syntactic_eventual_agreement declarations universes fuel {Γ t u A s}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
  eventually (fun budget =>
    isconv_template_direct declarations universes budget (trans_local Γ) (trans A) s
      (trans t) (trans u) =
    Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      left right sorted))).
Proof.
  exists fuel. intros budget enough.
  destruct (template_syntactic_certified_agreement declarations universes budget left right sorted
    (template_syntax_equal_monotone fuel budget (trans t) (trans u) enough accepted))
    as [direct certified]. now rw direct certified.
Qed.
End SyntacticSoundness.
End TemplateConversionSyntactic.

(** * [TemplateConversionSimulation] *)
From MetaRocq.Template Require TemplateBasicAst.
Module TemplateConversionSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed origins for the mutually recursive Template evaluator and reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionProjection TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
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
   as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 destruct (template_case_motive_sound wfΣ declared returned scrutinee side block body)
   as [R [computed converted]].
 rw template_infer_next /template_infer_step /= in read.
 try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in read.
 rw lookup computed in read. injection read as <-.
 pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared returned side scrutinee).
 sq. exists R. split; [reflexivity|].
 eapply type_Cumul.
 - exact (type_Case Σ Γ ci p c brs p.(pindices) ps md id declared returned scrutinee side branches sorted).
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
End TemplateConversionSimulation.

(** * [TemplateConversionApplication] *)
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
Module TemplateConversionApplication.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Simulation of direct Template application evaluation, including guarded fix unfolding. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionProjection TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction PCUICFixArgumentRelevance.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulation.

Definition template_application_step
 (reduce : Ast.Env.context -> Ast.term -> option Ast.term) Γ f args : option Ast.term :=
 match f, args with
 | Ast.tLambda _ _ body, a :: rest => reduce Γ (Ast.mkApps (Ast.subst0 [a] body) rest)
 | Ast.tFix ds idx, _ =>
   match template_unfold false ds idx with
   | Some (rarg, body) => match nth_error args rarg with
     | None => Some (Ast.mkApps f args)
     | Some arg => match template_fix_relevance ds idx with
       | Some Relevant =>
           match reduce Γ arg with
           | Some arg' => let '(h, _) := AstUtils.decompose_app arg' in
             let args' := firstn rarg args ++ arg' :: skipn (S rarg) args in
             match h with
             | Ast.tConstruct _ _ _ => reduce Γ (Ast.mkApps body args')
             | _ => Some (Ast.mkApps f args') end
           | None => None end
       | Some Irrelevant => Some (Ast.mkApps f args)
       | None => None end
     end
   | None => None end
 | _, _ => Some (Ast.mkApps f args)
 end.

Lemma template_whnf_application_next declarations universes n Γ f args :
 template_whnf declarations universes (S n) Γ (Ast.tApp f args) =
 match template_whnf declarations universes n Γ f with
 | Some h => let '(f', prefix) := AstUtils.decompose_app h in
   template_application_step (template_whnf declarations universes n) Γ f' (prefix ++ args)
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
 (read : template_application_step head (trans_local Γ)
   (trans (tFix ds idx)) (map (fun a => trans a.(aa_arg)) args) = Some raw) :
 ∥ template_head_origin Σ Γ (mkApps (tFix ds idx) args) T raw ∥.
Proof.
 change (template_application_step head (trans_local Γ)
   (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) args) = Some raw) in read.
 cbn [template_application_step] in read. rw trans_unfold_fix in read.
 destruct (unfold_fix ds idx) as [[narg body]|] eqn:unfolded; [|discriminate].
 cbn [option_map fst snd] in read. rw nth_error_map in read.
 destruct (nth_error args narg) as [a|] eqn:selected.
 2: { cbn [option_map fst snd] in read. rw -(trans_mkApps (tFix ds idx) args) in read. injection read as <-.
      now apply template_head_origin_self. }
 cbn [option_map fst snd] in read.
 assert (declared : ∑ d, nth_error ds idx = Some d × d.(rarg) = narg).
 { unfold unfold_fix in unfolded. destruct (nth_error ds idx) as [d|]; [|discriminate].
   injection unfolded as same _. exists d. split; [reflexivity|exact same]. }
 destruct declared as [d [declared same_rarg]].
 rw trans_fix_relevance declared in read. cbv beta iota in read.
 destruct (telescope_binder d.(rarg) d.(dtype)) as [na|] eqn:binder; [|discriminate].
 cbn [option_map] in read.
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [at_domain domain].
 rw -same_rarg in selected.
 destruct (fix_argument_relevance wfΣ hInj typed declared binder selected at_domain)
   as [sA [sortedA relevance]].
 destruct (binder_relevance na) eqn:irrelevant.
 2: { rw -(trans_mkApps (tFix ds idx) args) in read. injection read as <-. now apply template_head_origin_self. }
 - destruct (head (trans_local Γ) (trans a.(aa_arg))) as [rawarg|] eqn:read_arg; [|discriminate].
   destruct (heads _ _ _ _ at_domain read_arg) as [[value [erased_value converted]]].
   pose proof (atA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   rw same_rarg in selected.
   pose proof (replaced := template_replace_spine_conversion wfΣ typed selected converted).
   pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ replaced).2).
   pose proof (selected' := template_replace_spine_selected args narg a value selected).
   rw -erased_value in read.
   rw -(template_replace_spine_trans args narg a value) in read.
   destruct (AstUtils.decompose_app (trans value)) as [h values] eqn:decomposed.
   destruct h; try (
     rw -(trans_mkApps (tFix ds idx) _) in read; injection read as <-;
     sq; eexists; split; [reflexivity|exact replaced]).
   destruct (template_trans_constructor_inv wfΣ hInj atA decomposed)
     as [fields [shape arguments]]. subst value.
   assert (relevant : is_relevant typing Σ Γ a.(aa_dom)).
   { exists sA. split; [exact sortedA|exact relevance]. }
   assert (constructor : is_constructor narg
       (map aa_arg (template_replace_spine args narg a (tConstruct ind idx0 u fields))) = true).
   { unfold is_constructor. rw nth_error_map selected'. reflexivity. }
   pose proof (unfolding := cumul_fix typing Σ Γ Conv ds idx
     (template_replace_spine args narg a (tConstruct ind idx0 u fields)) narg body
     (template_replace_argument a (tConstruct ind idx0 u fields)) a.(aa_dom) T
     typed' unfolded constructor selected' atA relevant).
   rw -(trans_mkApps body _) in read.
   assert (to_body : cumulSpec0 typing Σ Γ Conv (mkApps (tFix ds idx) args)
       (mkApps body (template_replace_spine args narg a (tConstruct ind idx0 u fields))) T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact replaced|exact unfolding]. }
   exact (template_head_origin_continue wfΣ universes n heads typed to_body read).
Qed.

Lemma template_application_spine_origin_step {Γ f args T raw}
 (typed : typing Σ Γ (mkApps f args) T) (nonempty : args <> [])
 (not_app : isApp f = false)
 (read : template_application_step head (trans_local Γ)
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
End TemplateConversionApplication.

(** * [TemplateConversionReadiness] *)
Module TemplateConversionReadiness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Syntactic invariants of successful direct weak-head evaluation. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionApplication TemplateConversionReduction TemplateSyntaxEquality.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Only heads inspected recursively by neutral comparison are constrained.
    Case scrutinees may be retained when a singleton guard rejects. *)
Fixpoint template_head_ready (t : Ast.term) : Prop :=
 match t with
 | Ast.tCast _ _ _ | Ast.tLetIn _ _ _ _ => False
 | Ast.tApp f args => Ast.isApp f = false /\ args <> [] /\
     template_head_ready f /\ Ast.isLambda f = false
 | Ast.tProj _ c => template_head_ready c
 | _ => True
 end.

Lemma template_head_ready_decompose t f args
 (ready : template_head_ready t) (decomposed : AstUtils.decompose_app t = (f,args)) :
 template_head_ready f /\ Ast.isApp f = false.
Proof.
 destruct t; cbn [AstUtils.decompose_app] in decomposed;
   injection decomposed as <- <-; try (split; [exact ready|reflexivity]).
 cbn [template_head_ready] in ready. tauto.
Qed.

Lemma template_head_ready_mkApps f args
 (ready : template_head_ready f) (not_app : Ast.isApp f = false)
 (not_lambda : Ast.isLambda f = false) :
 template_head_ready (Ast.mkApps f args).
Proof.
 destruct args as [|a args]; [exact ready|].
 destruct f; cbn [Ast.mkApps template_head_ready Ast.isApp Ast.isLambda] in *;
   try contradiction; try discriminate; repeat split; try assumption; discriminate.
Qed.

Lemma template_head_ready_surface t (ready : template_head_ready t) :
 template_surface_step t = None.
Proof.
 destruct t; try reflexivity; try contradiction.
 destruct ready as [not_app [nonempty [ready not_lambda]]].
 destruct t; cbn [Ast.isApp Ast.isLambda template_head_ready] in *;
   try contradiction; try discriminate; reflexivity.
Qed.

Section Application.
Context (reduce : Ast.Env.context -> Ast.term -> option Ast.term).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_ready result.

Lemma template_application_step_ready Γ f args result
 (ready : template_head_ready f) (not_app : Ast.isApp f = false)
 (computed : template_application_step reduce Γ f args = Some result) :
 template_head_ready result.
Proof.
 destruct f; try contradiction ready; try discriminate not_app;
   try (match type of ready with template_head_ready ?f =>
     change (Some (Ast.mkApps f args) = Some result) in computed;
     injection computed as <-; apply template_head_ready_mkApps; [exact ready|reflexivity|reflexivity] end).
 - destruct args as [|a args]; [injection computed as <-; exact I|].
   exact (reductions _ _ _ computed).
 - cbn [template_application_step] in computed.
   destruct (template_unfold false mfix idx) as [[rarg body]|]; [|discriminate].
   destruct (nth_error args rarg) as [arg|].
   2: { injection computed as <-. apply template_head_ready_mkApps; reflexivity || exact I. }
   destruct (template_fix_relevance mfix idx) as [[]|]; [|injection computed as <-; (apply template_head_ready_mkApps; reflexivity || exact I)|discriminate].
   destruct (reduce Γ arg) as [arg'|]; [|discriminate].
   destruct (AstUtils.decompose_app arg') as [h values].
   destruct h; try (injection computed as <-; apply template_head_ready_mkApps; reflexivity || exact I).
   exact (reductions _ _ _ computed).
Qed.
End Application.

Section Case.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (reduce : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_ready result.

Lemma template_case_step_ready Γ ci p c brs result
 (computed : template_case_step declarations universes reduce sort_of compare Γ ci p c brs = Some result) :
 template_head_ready result.
Proof.
 unfold template_case_step in computed.
 repeat match type of computed with
 | context [match ?value with _ => _ end] =>
   destruct value eqn:?; cbn beta iota zeta in computed; try discriminate
 end.
 all: first [eapply reductions; exact computed | injection computed as <-; exact I].
Qed.
End Case.

Import TemplateConversionFoundations.TemplateConversionHeadReduction.

Theorem template_whnf_head_ready declarations universes fuel :
 forall Γ t result, template_whnf declarations universes fuel Γ t = Some result ->
 template_head_ready result.
Proof.
 induction fuel as [|n ih]; intros Γ t result computed; [discriminate|].
 destruct t; try (injection computed as <-; exact I).
 - change (match nth_error Γ n0 with
     | Some d => match d.(TemplateBasicAst.decl_body) with
       | Some body => template_whnf declarations universes n Γ (Ast.lift (S n0) 0 body)
       | None => Some (Ast.tRel n0) end
     | None => None end = Some result) in computed.
   destruct (nth_error Γ n0) as [d|]; [|discriminate].
   destruct d.(TemplateBasicAst.decl_body) as [body|].
   + exact (ih _ _ _ computed).
   + injection computed as <-. exact I.
 - exact (ih _ _ _ computed).
 - exact (ih _ _ _ computed).
 - rw template_whnf_application_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [h|] eqn:exposed; [|discriminate].
   destruct (AstUtils.decompose_app h) as [f prefix] eqn:decomposed.
   destruct (template_head_ready_decompose h f prefix (ih _ _ _ exposed) decomposed) as [ready not_app].
   exact (template_application_step_ready _ ih Γ f (prefix ++ args) result ready not_app computed).
 - change (match template_lookup declarations c with
     | Some (Ast.Env.ConstantDecl cb) => match cb.(Ast.Env.cst_body) with
       | Some body => template_whnf declarations universes n Γ (subst_instance u body)
       | None => Some (Ast.tConst c u) end
     | _ => None end = Some result) in computed.
   destruct (template_lookup declarations c) as [[cb|md]|]; try discriminate.
   destruct cb.(Ast.Env.cst_body) as [body|].
   + exact (ih _ _ _ computed).
   + injection computed as <-. exact I.
 - rw template_whnf_case_next in computed.
   exact (template_case_step_ready _ _ _ _ _ ih _ _ _ _ _ _ computed).
 - rw template_whnf_projection_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [c|] eqn:exposed; [|discriminate].
   pose proof (ready := ih _ _ _ exposed).
   destruct (AstUtils.decompose_app c) as [h args].
   destruct h; try (injection computed as <-; exact ready).
   + destruct (eqb ind proj.(proj_ind)); [|discriminate].
     destruct (nth_error args (proj.(proj_npars) + proj.(proj_arg))); [exact (ih _ _ _ computed)|discriminate].
   + destruct (template_unfold true mfix idx) as [[rarg body]|]; [exact (ih _ _ _ computed)|discriminate].
Qed.

Import TemplateConversionSyntactic TemplateConversionSpine.

Lemma template_neutral_ready_tag declarations universes fuel Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : template_compare_neutral declarations universes fuel Γ t u = Some true) :
 template_syntactic_tag t = template_syntactic_tag u.
Proof.
 destruct fuel as [|n]; cbn [template_compare_neutral] in computed;
   fold template_compare_neutral template_compare_worker template_whnf template_infer template_sort in computed.
 - destruct (TemplateSyntacticComparison.template_syntax_equal 0 t u) eqn:shortcut; [|discriminate].
   exact (template_syntactic_stopped_tag _ _ _
     (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
 - destruct (TemplateSyntacticComparison.template_syntax_equal (S n) t u) eqn:shortcut.
   + exact (template_syntactic_stopped_tag _ _ _
       (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
   + destruct t, u; try reflexivity; discriminate computed.
Qed.

Lemma template_neutral_ready_global declarations universes fuel Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : template_compare_neutral declarations universes fuel Γ t u = Some true) :
 template_global_head t = template_global_head u.
Proof.
 pose proof (tags := template_neutral_ready_tag _ _ _ _ _ _ left right computed).
 destruct t,u; cbn [template_syntactic_tag template_global_head] in *; try discriminate; reflexivity.
Qed.

Lemma template_neutral_ready_application_origin declarations universes fuel Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : template_compare_neutral declarations universes fuel Γ t u = Some true) :
 template_ordinary_application t = template_ordinary_application u.
Proof.
 destruct fuel as [|n]; cbn [template_compare_neutral] in computed;
   fold template_compare_neutral template_compare_worker template_whnf template_infer template_sort in computed.
 - destruct (TemplateSyntacticComparison.template_syntax_equal 0 t u) eqn:shortcut; [|discriminate].
   exact (template_syntactic_stopped_application_origin _ _ _
     (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
 - destruct (TemplateSyntacticComparison.template_syntax_equal (S n) t u) eqn:shortcut.
   + exact (template_syntactic_stopped_application_origin _ _ _
       (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
   + destruct t,u; try reflexivity; try discriminate computed.
     match type of computed with
     | context [template_compare_neutral declarations universes n Γ ?f ?g] =>
       destruct (template_compare_neutral declarations universes n Γ f g) as [accepted|] eqn:heads
     end; [|discriminate].
     destruct accepted; [|discriminate].
     cbn [template_head_ready] in left, right.
     unfold template_ordinary_application.
     now rw (template_neutral_ready_global _ _ _ _ _ _ (proj1 (proj2 (proj2 left))) (proj1 (proj2 (proj2 right))) heads).
Qed.
End TemplateConversionReadiness.

Export TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionProjection TemplateConversionReduction TemplateConversionSpine TemplateConversionBinders TemplateConversionCoherence TemplateConversionSyntactic TemplateConversionSimulation TemplateConversionApplication TemplateConversionReadiness.
