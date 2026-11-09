(* Distributed under the terms of the MIT license. *)
(** Derive joint covariance from the catalog's structural compilation theorem,
    without asking a second positivity checker to certify emitted syntax. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedJointPositivity
 NestedCatalogCompilation NestedCompositionalShape NestedExpansionNumbering NestedNumberedCompilation.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nullary_head_references t := match t with tInd ind u _ => [(ind,u)] | _ => [] end.
Fixpoint nullary_constructor_references t :=
 match t with tProd _ _ _ A B => nullary_head_references A ++ nullary_constructor_references B | _ => [] end.
Definition nullary_source_references sources := flat_map nullary_constructor_references sources.
Lemma nullary_references_telescope Γ : forall s t t', nullary_constructor_references t = nullary_constructor_references t' ->
 nullary_constructor_references (it_mkProd_or_LetIn Γ s t) = nullary_constructor_references (it_mkProd_or_LetIn Γ s t').
Proof.
 induction Γ as [|[na body A sa] Γ IH]; intros s t t' same; [exact same|].
 change (nullary_constructor_references (it_mkProd_or_LetIn Γ
   (sort_of_prod_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s)
   (mkProd_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s t)) =
   nullary_constructor_references (it_mkProd_or_LetIn Γ
   (sort_of_prod_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s)
   (mkProd_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s t'))).
 apply IH. destruct body; cbn; [reflexivity|now rw same].
Qed.
Definition nullary_body_references body := flat_map (fun cd =>
 nullary_constructor_references (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (tRel 0))) body.(ind_ctors).
Definition nullary_block_references md := flat_map nullary_body_references md.(ind_bodies).
Lemma members_All {A} {P : A -> Type} (xs : list A) : (forall x, In x xs -> P x) -> All P xs.
Proof. induction xs as [|x xs IH]; intro covered; constructor; [apply covered; now left|apply IH; intros y inside; apply covered; now right]. Qed.
Module ModelNestedCatalogCompilation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivity Z C.
Import L.
Lemma nullary_head_joint prefix heads t : nullary_head t -> incl (nullary_head_references t) heads ->
 forall k, joint_positive prefix heads k t.
Proof.
 destruct t; cbn; try discriminate. destruct args; [|discriminate].
 intros shape covered k. apply jp_head; [apply covered; now left|constructor].
Qed.
Lemma nullary_constructor_joint prefix heads t : nullary_constructor t ->
 incl (nullary_constructor_references t) heads -> forall k, joint_constructor prefix heads k t.
Proof.
 induction t; cbn; try discriminate.
 - move=> /andP [field rest] covered k. apply jc_field.
   + apply nullary_head_joint; [exact field|]. intros h inside. apply covered. apply in_or_app. now left.
   + apply IHt2; [exact rest|]. intros h inside. apply covered. apply in_or_app. now right.
 - destruct args; [|discriminate]. intros shape covered k. apply jc_result. constructor.
Qed.
Lemma nullary_sources_joint prefix sources k : forallb nullary_constructor sources ->
 All (joint_constructor prefix (nullary_source_references sources) k) sources.
Proof.
 intro shapes.
 assert (build : forall remaining, (forall source, In source remaining -> joint_constructor prefix (nullary_source_references sources) k source) ->
   All (joint_constructor prefix (nullary_source_references sources) k) remaining).
 { induction remaining as [|source rest IH]; intro covered; constructor.
   - apply covered. now left.
   - apply IH. intros t inside. apply covered. now right. }
 apply build. intros source inside. apply nullary_constructor_joint.
 - exact ((proj1 (forallb_forall _ _) shapes) source inside).
 - intros head member. unfold nullary_source_references. apply in_flat_map. exists source. now split.
Qed.
Theorem nullary_sources_covariant prefix sources g g' :
 forallb nullary_constructor sources -> genv_agree prefix g g' ->
 (forall ind u, In (ind,u) (nullary_source_references sources) -> forall v args,
    g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall v E result x, joint_observed_values g v E sources result x -> joint_observed_values g' v E sources result x.
Proof.
 intros shapes agree growth. apply (joint_observed_values_mono prefix (nullary_source_references sources) g g' sources 0);
 [exact agree|exact growth|now apply nullary_sources_joint].
Qed.
Theorem numbered_nullary_constructor_joint prefix target u originals table bindings numbering_bindings next source numbered result ui emitted k :
 nested_constructor_numbering numbering_bindings next source numbered -> nullary_expanded_constructor source ->
 empty_head_prefixes bindings -> nullary_call_table table ->
 nested_compile_numbered_constructor target u originals table bindings result ui numbered = Some emitted ->
 joint_constructor prefix (nullary_constructor_references emitted) k emitted.
Proof.
 intros numbering shape empty calls compilation. apply nullary_constructor_joint; [|intros x inside; exact inside].
 eapply nullary_compile_constructor; [eapply nullary_numbering_constructor; eassumption|exact calls|exact empty|exact compilation].
Qed.
Theorem numbered_nullary_observations_covariant prefix target u originals table bindings numbering_bindings next source numbered result ui emitted g g' :
 nested_constructor_numbering numbering_bindings next source numbered -> nullary_expanded_constructor source ->
 empty_head_prefixes bindings -> nullary_call_table table ->
 nested_compile_numbered_constructor target u originals table bindings result ui numbered = Some emitted ->
 genv_agree prefix g g' ->
 (forall ind v, In (ind,v) (nullary_constructor_references emitted) -> forall w args,
    g.(g_ind) ind v w args ⊂ g'.(g_ind) ind v w args) ->
 forall w E values indices, nested_constructor_observation g w E emitted values indices ->
 nested_constructor_observation g' w E emitted values indices.
Proof.
 intros numbering shape empty calls compilation agree growth.
 eapply (joint_constructor_observation_mono prefix (nullary_constructor_references emitted) g g' agree growth 0 emitted).
 eapply numbered_nullary_constructor_joint; eassumption.
Qed.
Theorem nullary_block_operator_monotone g0 kn md
 (parameters : tclosed (fun c => negb (kn == c)) 0 (ptel md))
 (shapes : forall j body, nth_error md.(ind_bodies) j = Some body ->
   forallb (fun cd => nullary_constructor (joint_constructor_source (mkInd kn j) (abstract_ind_instance md) body cd)) body.(ind_ctors)) :
 forall R S, vfam_le R S -> vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S).
Proof.
 apply (joint_block_monotone g0 kn md (nullary_block_references md) parameters).
 intros j body found. apply members_All. intros cd inside. apply nullary_constructor_joint.
 - exact ((proj1 (forallb_forall _ _) (shapes j body found)) cd inside).
 - intros head present. unfold nullary_block_references. apply in_flat_map. exists body. split.
   + now apply (nth_error_In _ j).
   + unfold nullary_body_references. apply in_flat_map. exists cd. split; [exact inside|].
     unfold joint_constructor_source in present.
     rw (nullary_references_telescope cd.(cstr_args) body.(ind_sort)
       (tInd (mkInd kn j) (abstract_ind_instance md) cd.(cstr_indices)) (tRel 0) eq_refl) in present.
     exact present.
Qed.
End ModelNestedCatalogCompilation.
