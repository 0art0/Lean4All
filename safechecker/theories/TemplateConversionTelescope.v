(* Distributed under the terms of the MIT license. *)
(** Interpreting declared telescopes in the direct reader. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICSubstitution PCUICClosedTyp PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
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
