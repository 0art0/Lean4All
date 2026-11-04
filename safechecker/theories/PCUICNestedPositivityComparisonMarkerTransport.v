(* Distributed under the terms of the MIT license. *)
(** Positivity is equivariant under swapping two undeclared inductive names.
    The proof includes nested containers and their universally fresh constructor
    witnesses. It uses closedness, never typing of a symbolic marker head. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification PCUICAnnotationSkeleton PCUICPositivityReduction.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton PCUICPositivityReduce
 PCUICNestedPositivityRenaming PCUICNestedPositivityMarkerContexts
 PCUICNestedPositivityMarkerReduction PCUICNestedPositivityMarkerConditions
 PCUICNestedPositivityAbstractionAnnotations PCUICNestedPositivityAbstractionRenaming
 PCUICNestedPositivityAnnotations PCUICNestedPositivityComparisonAnnotations
 PCUICNestedPositivityComparisonAbstractionMarkers PCUICNestedPositivityComparisonInvariants PCUICNestedPositivitySourceTyping PCUICNestedPositivityFreshness
 TemplateNestedPositivityInstantiation TemplateNestedPositivityAbstractionReflection.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityContextTransport.
From Stdlib Require Import Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section CheckedSwap.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (left right : kername)
 (left_missing : lookup_env Σ left = None) (right_missing : lookup_env Σ right = None)
 (cmp:global_env_ext->context->conv_pb->term->term->term->Type)
 (kn : kername) (md : mutual_inductive_body).
Let f := nested_swap_name left right.
Let map_head (h:nesting_head) : nesting_head := (nested_map_inductive f h.1,h.2).
Hypothesis fixed : f kn = kn.
(** Swapping two undeclared names keeps declaredness, hence the recursive
    flags of a renamed binder. *)
Lemma nested_swap_declared name : nested_declared Σ (f name) = nested_declared Σ name.
Proof.
 unfold f, nested_swap_name, nested_declared.
 destruct (eqb_spec name left) as [e|ne].
 - subst name. rewrite left_missing, right_missing. reflexivity.
 - destruct (eqb_spec name right) as [e|ne'].
   + subst name. rewrite left_missing, right_missing. reflexivity.
   + reflexivity.
Qed.
Lemma nested_swap_recursive_decl na sA A :
 nested_recursive_decl Σ (vass na sA (nested_map_names f A)) = nested_recursive_decl Σ (vass na sA A).
Proof.
 unfold nested_recursive_decl. cbn. rewrite nested_map_names_all_occ. f_equal.
 apply all_ind_occ_ext. intro name. apply nested_swap_declared.
Qed.
Lemma nested_swap_twice name : f (f name) = name.
Proof. apply nested_swap_name_involutive. Qed.
Lemma nested_swap_head_twice ind : nested_map_inductive f (nested_map_inductive f ind) = ind.
Proof. apply nested_swap_head_involutive. Qed.
Lemma nested_swap_arg_absence name t : no_ind_occ name (nested_map_names f t) = no_ind_occ (f name) t.
Proof. apply nested_swap_absence_inverse. Qed.
Lemma nested_swap_block_occurrence Γ Γ' t : #|Γ'| = #|Γ| ->
 no_block_occ kn Γ' (nested_map_names f t) = no_block_occ kn Γ t.
Proof.
 intro lengths. unfold no_block_occ. rewrite nested_map_names_closed, lengths.
 pose proof (nested_map_names_occurrence f (nested_swap_name_injective left right) kn t) as equal.
 now rewrite fixed in equal; rewrite equal.
Qed.
Lemma nested_swap_block_arguments Γ Γ' args : #|Γ'| = #|Γ| ->
 All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args -> All (fun occurrence_term => Box (no_block_occ kn Γ' occurrence_term)) (map (nested_map_names f) args).
Proof.
 intros lengths checked. apply All_map. eapply All_impl; [exact checked|].
 intros t present. now rewrite (nested_swap_block_occurrence Γ Γ' t lengths).
Qed.
Lemma nested_swap_current_head ind : ind.(inductive_mind) = kn -> nested_map_inductive f ind = ind.
Proof. destruct ind as [name idx]; cbn. intro same; subst name. unfold nested_map_inductive; cbn. now rewrite fixed. Qed.
Lemma nested_swap_declared_head ind container body :
 declared_inductive Σ ind container body -> nested_map_inductive f ind = ind.
Proof.
 intro declared. eapply (nested_fresh_swap_declared_head left right left_missing right_missing).
 apply declared_inductive_lookup_gen. now apply (declared_inductive_to_gen (wfΣ:=wfΣ)).
Qed.
Lemma nested_swap_source_fixed ind container body cd T :
 typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
   (nested_constructor_source ind.(inductive_mind) container body cd) T ->
 same_computational_annotations
   (nested_map_names f (nested_constructor_source ind.(inductive_mind) container body cd))
   (nested_constructor_source ind.(inductive_mind) container body cd).
Proof.
 intro typed. apply nested_swap_fresh_skeleton;
 eapply (typing_undeclared_inductive_absent (Σ := (Σ.1,container.(ind_universes)))); [exact wfΣ|exact left_missing|exact typed|exact wfΣ|exact right_missing|exact typed].
Qed.

Lemma nested_swap_capture_free Γ Γ' t (flags : nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ) :
 nested_capture_free Σ Γ t -> nested_capture_free Σ Γ' (nested_map_names f t).
Proof.
 unfold nested_capture_free. rewrite flags. intro h.
 rewrite <- (nested_capture_free_flags_congr _ _ _ _ (fun k n => eq_sym (nested_map_names_noccur f t k n))). exact h.
Qed.
Fixpoint comparison_positive_argument_swap heads Γ t
 (positive : comparison_positive_argument cmp Σ kn md heads Γ t) {struct positive} :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_argument cmp Σ kn md (map map_head heads) Γ' (nested_map_names f t)
with comparison_positive_container_swap heads Γ marker u t
 (positive : comparison_positive_container cmp Σ kn md heads Γ marker u t) {struct positive} :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_container cmp Σ kn md (map map_head heads) Γ'
   (nested_map_inductive f marker) u (nested_map_names f t).
Proof.
 - intros closed Γ' lengths flags. destruct positive as
    [heads Γ t absent
    |heads Γ args ind body arity absent selected
    |heads Γ na sa sb A B absent positive
    |heads Γ na s b A B T positive
    |heads Γ t reduct red positive
    |heads Γ ind u args member absent
    |heads Γ ind u args container body nrec declared single independent index foreign
      npars bounded arity absent original_closed captures constructors].
   + apply cpa_closed. now rewrite (nested_swap_block_occurrence Γ Γ' _ lengths).
   + cbn. rewrite nested_swap_current_head by exact (proj1 selected).
     eapply cpa_recursive; [now rewrite length_map|eapply nested_swap_block_arguments; eassumption|exact selected].
   + cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed].
     apply cpa_product.
     * now rewrite (nested_swap_block_occurrence Γ Γ' _ lengths).
     * eapply comparison_positive_argument_swap; [exact positive|exact bodyclosed|cbn; now rewrite lengths|].
       cbn. f_equal; [apply nested_swap_recursive_decl|exact flags].
   + cbn. apply cpa_let. pose proof (nested_map_names_subst f B [b] 0) as substituted. cbn [map] in substituted. rewrite <- substituted. eapply comparison_positive_argument_swap; [exact positive| |exact lengths|exact flags].
     cbn in closed. apply andb_true_iff in closed as [closed cache].
     apply andb_true_iff in closed as [closed bodyclosed].
     apply andb_true_iff in closed as [value typeclosed].
     apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
   + destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t reduct red)
       as [next [reduces same]].
     eapply cpa_reduction; [eapply positivity_reduction_context; exact reduces|].
     eapply comparison_positive_argument_annotation_transport.
     * eapply comparison_positive_argument_swap; [exact positive| |exact lengths|exact flags].
       eapply positivity_reduction_closed; eassumption.
     * exact same.
     * eapply positivity_reduction_closed; [exact reduces|].
       rewrite nested_map_names_closed. now rewrite lengths.
     * reflexivity.
   + cbn. apply cpa_head.
     * change (In (map_head (ind,u)) (map map_head heads)). now apply in_map.
     * eapply nested_swap_block_arguments; eassumption.
   + cbn. rewrite (nested_swap_declared_head ind container body declared).
     eapply cpa_nested with (container:=container) (body:=body) (nrec:=nrec).
     * exact declared.
     * exact single.
     * rewrite firstn_map. rewrite (nested_swap_index_guard wfΣ left right left_missing right_missing kn ind container body u _ fixed declared). exact independent.
     * exact index.
     * exact foreign.
     * exact npars.
     * exact bounded.
     * now rewrite length_map.
     * rewrite skipn_map. eapply nested_swap_block_arguments; eassumption.
     * cbn. rewrite forallb_map. eapply forallb_impl; [|exact original_closed].
       intros term present. now rewrite nested_map_names_closed, lengths.
     * unfold nested_capture_free.
       rewrite (nested_capture_free_flags_congr _ _ _ (nested_map_names f (tInd ind u args)));
         [exact (nested_swap_capture_free _ _ (tInd ind u args) flags captures)|intros; reflexivity].
     * intros marker missing different zero fresh_heads fresh_args fresh_sources.
       set (oldmarker := nested_map_inductive f marker).
       assert (old_missing : lookup_env Σ oldmarker.(inductive_mind) = None).
       { apply (nested_swap_missing left right left_missing right_missing). exact missing. }
       assert (old_different : oldmarker.(inductive_mind) <> kn).
       { intro equal. apply different. change (f marker.(inductive_mind) = kn) in equal.
         apply (f_equal f) in equal. change (f (f marker.(inductive_mind)) = f kn) in equal.
         rewrite nested_swap_twice, fixed in equal. exact equal. }
       assert (old_heads : All (fun h => Box (oldmarker.(inductive_mind) <> h.1.(inductive_mind))) heads).
       { apply All_map_inv in fresh_heads. eapply All_impl; [exact fresh_heads|].
         intros [h hu] [excludes]. constructor. intro equal. apply excludes. cbn in equal |- *.
         apply (f_equal f) in equal. change (f (f marker.(inductive_mind)) = f h.(inductive_mind)) in equal.
         now rewrite nested_swap_twice in equal. }
       assert (old_args : All (fun occurrence_term => Box (no_ind_occ oldmarker.(inductive_mind) occurrence_term)) args).
       { apply All_map_inv in fresh_args. eapply All_impl; [exact fresh_args|].
         intros term present. cbn beta in present. now rewrite nested_swap_arg_absence in present. }
       assert (typed_sources : All (fun cd => ∑ T,
         typing (Σ.1,container.(ind_universes)) (smash_context [] container.(ind_params))
           (nested_constructor_source ind.(inductive_mind) container body cd) T) body.(ind_ctors)).
       { destruct ind as [name idx]. cbn in index. subst idx.
         exact (nested_declared_body_sources_typed (wfΣ:=wfΣ) _ _ _ declared). }
       assert (old_sources : All (fun cd => Box (no_ind_occ oldmarker.(inductive_mind)
          (nested_constructor_source ind.(inductive_mind) container body cd))) body.(ind_ctors)).
       { pose proof (All_mix typed_sources fresh_sources) as together.
         eapply All_impl; [exact together|]. intros cd [[T typed] [present]]. constructor.
         apply nested_swap_absence_fresh; [| |exact present];
         eapply (typing_undeclared_inductive_absent (Σ := (Σ.1,container.(ind_universes)))); [exact wfΣ|exact left_missing|exact typed|exact wfΣ|exact right_missing|exact typed]. }
       specialize (constructors oldmarker old_missing old_different zero old_heads old_args old_sources).
       assert (container_fixed : f ind.(inductive_mind) = ind.(inductive_mind)).
       { pose proof (nested_swap_declared_head ind container body declared) as equal.
         exact (f_equal inductive_mind equal). }
       set (variables := firstn nrec (List.rev (List.seq 0 container.(ind_npars)))).
       assert (formals : firstn nrec (to_extended_list (smash_context [] container.(ind_params))) = map tRel variables).
       { apply nested_constructor_formal_parameters. symmetry; exact npars. }
       assert (count : #|firstn container.(ind_npars) args| = #|smash_context [] container.(ind_params)|).
       { rewrite length_firstn, smash_context_length, <- npars. apply Nat.min_l.
         rewrite arity, (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared), <- npars. cbn. lia. }
       revert constructors typed_sources. generalize body.(ind_ctors). fix fields 2.
       intros cds constructors typed_sources. destruct constructors as [|cd cds [abstracted [abstracts positive]] rest].
       -- constructor.
       -- destruct (nested_all_uncons typed_sources) as [[T typed] rest_typed].
          assert(source_left:no_ind_occ left (nested_constructor_source ind.(inductive_mind) container body cd)).
          { eapply(typing_undeclared_inductive_absent (Σ:=(Σ.1,container.(ind_universes))));eassumption. }
          assert(source_right:no_ind_occ right (nested_constructor_source ind.(inductive_mind) container body cd)).
          { eapply(typing_undeclared_inductive_absent (Σ:=(Σ.1,container.(ind_universes))));eassumption. }
          destruct(comparison_abstraction_swap (Σ:=(Σ.1,container.(ind_universes)))
            wfΣ left right left_missing right_missing cmp ind oldmarker (abstract_ind_instance container) nrec
            _ _ _ _ abstracts source_left source_right)as [final [abstract_final same_final]].
          change (comparison_abstract_nested_constructor cmp (Σ.1,container.(ind_universes)) ind
            (nested_map_inductive f (nested_map_inductive f marker)) (abstract_ind_instance container) nrec
            (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
            (smash_context [] container.(ind_params))
            (nested_constructor_source ind.(inductive_mind) container body cd) final) in abstract_final.
          rewrite nested_swap_head_twice in abstract_final.
          constructor; [exists final; split; [exact abstract_final|]|now apply fields].
          assert (source_closed : closedn #|firstn container.(ind_npars) args|
            (nested_constructor_source ind.(inductive_mind) container body cd)).
          { rewrite count. exact (subject_closed (Σ := (Σ.1,container.(ind_universes))) (wfΣ:=wfΣ) typed). }
          assert (instance_closed : closedn #|Γ| (nested_constructor_instance u
            (firstn container.(ind_npars) args) abstracted)).
          { eapply nested_comparison_constructor_instance_closed; [exact abstracts|exact source_closed|].
            apply All_forallb, All_firstn, forallb_All. exact original_closed. }
          pose proof (comparison_positive_container_swap _ _ _ _ _ positive instance_closed Γ' lengths flags) as swapped.
          change (comparison_positive_container cmp Σ kn md
            ((nested_map_inductive f (nested_map_inductive f marker),u)::map map_head heads) Γ'
            (nested_map_inductive f (nested_map_inductive f marker)) u
            (nested_map_names f (nested_constructor_instance u (firstn container.(ind_npars) args) abstracted))) in swapped.
          rewrite nested_swap_head_twice in swapped.
          rewrite firstn_map. eapply comparison_positive_container_annotation_transport; [exact swapped| | |reflexivity].
          ++ apply nested_map_instance_annotations. exact same_final.
          ++ eapply nested_comparison_constructor_instance_closed; [exact abstract_final| |].
             ** rewrite length_map. exact source_closed.
             ** rewrite forallb_map. apply All_forallb. eapply All_impl.
                --- apply All_firstn, forallb_All. exact original_closed.
                --- intros term present. now rewrite nested_map_names_closed, lengths.
 - intros closed Γ' lengths flags. destruct positive as
    [heads Γ marker u args absent
    |heads Γ marker u na sa sb A B argument body
    |heads Γ marker u na s b A B T positive
    |heads Γ marker u t reduct red positive].
   + cbn. apply cpc_conclusion. eapply nested_swap_block_arguments; eassumption.
   + cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed]. apply cpc_product.
     * eapply comparison_positive_argument_swap; [exact argument|exact domain|exact lengths|exact flags].
     * eapply comparison_positive_container_swap; [exact body|exact bodyclosed|cbn; now rewrite lengths|].
       cbn. f_equal; [apply nested_swap_recursive_decl|exact flags].
   + cbn. apply cpc_let. pose proof (nested_map_names_subst f B [b] 0) as substituted. cbn [map] in substituted. rewrite <- substituted. eapply comparison_positive_container_swap; [exact positive| |exact lengths|exact flags].
     cbn in closed. apply andb_true_iff in closed as [closed cache].
     apply andb_true_iff in closed as [closed bodyclosed].
     apply andb_true_iff in closed as [value typeclosed].
     apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
   + destruct (nested_fresh_swap_reduction wfΣ left right left_missing right_missing Γ t reduct red)
       as [next [reduces same]].
     eapply cpc_reduction; [eapply positivity_reduction_context; exact reduces|].
     eapply comparison_positive_container_annotation_transport.
     * eapply comparison_positive_container_swap; [exact positive| |exact lengths|exact flags].
       eapply positivity_reduction_closed; eassumption.
     * exact same.
     * eapply positivity_reduction_closed; [exact reduces|].
       rewrite nested_map_names_closed. now rewrite lengths.
     * reflexivity.
Defined.
Theorem comparison_positive_constructor_swap i Γ t
 (positive : comparison_positive_constructor cmp Σ kn md i Γ t) :
 closedn #|Γ| t -> forall Γ', #|Γ'| = #|Γ| -> nested_rec_flags Σ Γ' = nested_rec_flags Σ Γ ->
 comparison_positive_constructor cmp Σ kn md i Γ' (nested_map_names f t).
Proof.
 induction positive; intros closed Γ' lengths flags.
 - cbn. rewrite nested_swap_current_head by reflexivity. apply cpc_outer_conclusion.
   eapply nested_swap_block_arguments; eassumption.
 - cbn in closed |- *. apply andb_true_iff in closed as [domain bodyclosed]. apply cpc_outer_product.
   + eapply (comparison_positive_argument_swap []); eassumption.
   + apply IHpositive; [exact bodyclosed|cbn; now rewrite lengths|].
     cbn. f_equal; [apply nested_swap_recursive_decl|exact flags].
 - cbn. apply cpc_outer_let.
   pose proof (nested_map_names_subst f B [b] 0) as substituted.
   cbn [map] in substituted. rewrite <- substituted. apply IHpositive; [|exact lengths|exact flags].
   cbn in closed. apply andb_true_iff in closed as [closed cache].
   apply andb_true_iff in closed as [closed bodyclosed].
   apply andb_true_iff in closed as [value typeclosed].
   apply closedn_subst0; [cbn; now rewrite value|cbn; now rewrite Nat.add_1_r].
Qed.
End CheckedSwap.
