(* Distributed under the terms of the MIT license. *)
(** Sound and complete type reading for saturated global heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedTypingUnique
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary PCUICCtxInst
  PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionBlock
  TemplateConversionTelescope TemplateConversionEnvironment TemplateConversionInferenceSoundness
  TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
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
