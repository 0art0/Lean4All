(* Distributed under the terms of the MIT license. *)
(** Saturated inductive and constructor applications retain their original
    head. Read the actual reference telescope and check its arguments in
    order, substituting both arguments and telescope definitions. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCumulativitySpec PCUICContextSubst PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionAgreements
  TemplateConversionTwoContexts TemplateDirectCheck TemplateDirectCheckApplication
  TemplateDirectConversionModel TemplateStaged.
From Partial Require Import Partial.
Import ListNotations.

Module TemplateLNSaturated.

Section Algorithm.
Context {M : Type -> Type} {monad : Monad M}.
Import MRMonadNotation.
Local Open Scope monad_scope.

Fixpoint check_arguments_with (check : Ast.term -> Ast.term -> M bool)
    (telescope : Ast.Env.context) (substitution arguments : list Ast.term) : M bool :=
  match telescope with
  | [] => ret (match arguments with [] => true | _ => false end)
  | declaration :: rest =>
      match TemplateBasicAst.decl_body declaration with
      | Some value =>
          check_arguments_with check rest
            (TemplateSyntaxSharing.shared_subst0 substitution value :: substitution) arguments
      | None =>
          match arguments with
          | [] => ret false
          | argument :: tail =>
              accepted <- check argument
                (TemplateSyntaxSharing.shared_subst0 substitution (TemplateBasicAst.decl_type declaration));;
              if (accepted : bool) then check_arguments_with check rest (argument :: substitution) tail
              else ret false
          end
      end
  end.

Definition infer_with declarations (valid_instance : universes_decl -> Instance.t -> bool)
    check head (arguments : list Ast.term) : M (option Ast.term) :=
  match head with
  | Ast.tInd ind instance =>
      match @direct_signature_lookup declarations (completed_direct_signatures declarations) ind with
      | Some (block, signature) =>
          if valid_instance block.(signature_universes) instance then
            accepted <- check_arguments_with check (direct_signature_telescope instance block signature) [] arguments;;
            ret (if (accepted : bool) then Some (Ast.tSort (subst_instance_sort instance signature.(signature_sort)))
                 else None)
          else ret None
      | None => ret None
      end
  | Ast.tConstruct ind index instance =>
      match template_constructor declarations ind index with
      | Some (block, constructor_body) =>
          if valid_instance block.(Ast.Env.ind_universes) instance then
            let telescope := template_constructor_telescope ind instance block constructor_body in
            accepted <- check_arguments_with check telescope [] arguments;;
            ret (if (accepted : bool) then Some (direct_constructor_result ind instance block constructor_body
              (List.rev telescope) arguments) else None)
          else ret None
      | None => ret None
      end
  | _ => ret None
  end.
End Algorithm.

Definition check_arguments := @check_arguments_with (fun X => X) id_monad.
Definition infer := @infer_with (fun X => X) id_monad.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Sigma : global_env_ext} (wfSigma : wf Sigma).
Context (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations).
Local Abbreviation universes := (template_universes Sigma).
Local Abbreviation backend := (template_completed_backend declarations universes).
Local Abbreviation signatures := (completed_direct_signatures declarations).

Context (Gamma : context) (local : wf_local Sigma Gamma)
  (check : Ast.term -> Ast.term -> bool)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (instance_sound : forall u inst,
    valid_instance u inst = true -> consistent_instance_ext Sigma u inst).

Definition argument_check (raw : Ast.term) (expected : Ast.term) : partial (option unit) :=
  p_ret (if check raw expected then Some tt else None).

Lemma check_arguments_reference telescope substitution arguments :
  check_arguments check telescope substitution arguments = true ->
  @direct_arguments declarations universes backend (trans_local Gamma)
    telescope substitution (map (fun raw => (raw, argument_check raw)) arguments)
  ↦ Some tt.
Proof.
  revert substitution arguments.
  induction telescope as [|declaration rest IH]; intros substitution arguments accepted.
  - destruct arguments; [apply hasdef_ret|discriminate].
  - cbn [check_arguments check_arguments_with direct_arguments bind ret id_monad] in *.
    destruct (TemplateBasicAst.decl_body declaration) as [value|].
    + now apply IH.
    + destruct arguments as [|argument tail]; [discriminate|].
      cbn [map direct_arguments].
      destruct (check argument (TemplateSyntaxSharing.shared_subst0 substitution (TemplateBasicAst.decl_type declaration)))
        eqn:checked; [|discriminate].
      eapply direct_bind_some; [|now apply IH].
      unfold argument_check. rewrite checked. apply hasdef_ret.
Qed.

Lemma check_arguments_sound telescope arguments :
  wf_local Sigma (Gamma ,,, List.rev telescope) ->
  (forall raw, In raw arguments -> forall A s,
     Sigma ⨾ Gamma ⊢ A : tSort s -> check raw (trans A) = true ->
     ∥ { source : term & (Sigma ⨾ Gamma ⊢ source : A) * (trans source = raw) } ∥) ->
  check_arguments check (trans_local telescope) [] arguments = true ->
  ∥ { sources : list term & ctx_inst (typing Sigma) Gamma sources telescope *
      (map trans sources = arguments) } ∥.
Proof.
  intros sorted sound accepted.
  set (inputs := map (fun raw => (raw, argument_check raw)) arguments).
  assert (contracts : All (fun input =>
    direct_check_contract (Σ := Sigma) Gamma (fst input) (snd input)) inputs).
  { unfold inputs. apply All_map.
    eapply (@Forall_All Ast.term (fun raw => In raw arguments)).
    2: now apply Forall_forall.
    intros raw present A s typed.
    cbn. unfold argument_check.
    destruct (check raw (trans A)) eqn:verdict;
      eexists; split; try apply hasdef_ret.
    - exact (sound raw present A s typed verdict).
    - exact I. }
  assert (wellformed : wf_local Sigma (Gamma ,,, List.rev (subst_telescope [] 0 telescope)))
    by now rewrite subst_telescope_empty.
  destruct (@direct_arguments_correct cf gc pc pst gcc Sigma wfSigma declarations backend
    Gamma telescope [] inputs wellformed contracts) as [result [computed spec]].
  pose proof (observed := check_arguments_reference _ _ _ accepted).
  change (@direct_arguments declarations universes backend (trans_local Gamma)
    (trans_local telescope) [] inputs ↦ Some tt) in observed.
  pose proof (equal := direct_hasdef_unique _ _ _ computed observed). subst result.
  destruct spec as [[sources [typed erased]]].
  rewrite subst_telescope_empty in typed.
  unfold inputs in erased. rewrite map_map, map_id in erased.
  constructor. exists sources. auto.
Qed.

Theorem infer_sound head arguments result :
  (forall raw, In raw arguments -> forall A s,
     Sigma ⨾ Gamma ⊢ A : tSort s -> check raw (trans A) = true ->
     ∥ { source : term & (Sigma ⨾ Gamma ⊢ source : A) * (trans source = raw) } ∥) ->
  infer declarations valid_instance check head arguments = Some result ->
  direct_inference_spec (Σ := Sigma) Gamma (Ast.mkApps head arguments) (Some result).
Proof.
  intros sound.
  pose proof (contract := completed_direct_environment_contract wfSigma declarations translated).
  destruct head; cbn [infer infer_with bind ret id_monad]; fold check_arguments; try discriminate.
  - destruct (@direct_signature_lookup declarations signatures ind) as [[sm sb]|] eqn:lookup;
      [|discriminate].
    destruct (valid_instance sm.(signature_universes) u) eqn:valid; [|discriminate].
    destruct (@direct_signature_reflection cf Sigma declarations signatures contract _ _ _ lookup)
      as [md [id [declared [-> ->]]]].
    apply instance_sound in valid.
    rewrite direct_signature_telescope_trans.
    destruct (check_arguments check (trans_local (List.rev (ind_telescope md id u))) [] arguments)
      eqn:accepted; [|discriminate].
    intros [= <-].
    pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfSigma) local declared valid).1).
    destruct (check_arguments_sound (List.rev (ind_telescope md id u)) arguments
      ltac:(now rewrite List.rev_involutive) sound accepted) as [[sources [typed erased]]].
    constructor. exists (tInd ind u sources), (tSort (subst_instance_sort u id.(ind_sort))).
    split; [split|].
    + eapply type_Ind; eauto using wf_local_c_of_wf_local.
    + cbn [trans]. now rewrite erased.
    + reflexivity.
  - destruct (template_constructor declarations ind idx) as [[rmd rcd]|] eqn:lookup;
      [|discriminate].
    destruct (valid_instance rmd.(Ast.Env.ind_universes) u) eqn:valid; [|discriminate].
    destruct (direct_constructor_lookup contract _ _ _ _ lookup)
      as [md [id [cd [[declared block] body]]]].
    rewrite (direct_translated_universes _ _ _ block) in valid.
    apply instance_sound in valid. subst rcd.
    rewrite (template_constructor_telescope_trans ind md cd rmd u block valid).
    destruct (check_arguments check (trans_local (List.rev (cstr_telescope ind md cd u))) [] arguments)
      eqn:accepted; [|discriminate].
    intros [= <-].
    pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfSigma) local declared valid).
    destruct (check_arguments_sound (List.rev (cstr_telescope ind md cd u)) arguments
      ltac:(now rewrite List.rev_involutive) sound accepted) as [[sources [typed erased]]].
    constructor. exists (tConstruct ind idx u sources), (cstr_node_type ind md cd u sources).
    split; [split|].
    + eapply type_Construct; eauto using wf_local_c_of_wf_local.
    + cbn [trans]. now rewrite erased.
    + rewrite direct_telescope_trans, <- erased.
      symmetry. exact (direct_constructor_result_trans ind u md rmd cd sources block valid).
Qed.

End Correctness.
End TemplateLNSaturated.
