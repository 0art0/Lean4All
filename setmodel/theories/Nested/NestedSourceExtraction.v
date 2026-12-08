(* Distributed under the terms of the MIT license. *)
(** Extract the paper's structural views from original constructor sources.
    This reader covers the one-parameter, unindexed compositional fragment.
    Failure means that this reader cannot supply a view, not that the source
    declaration fails the production positivity criterion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompositionalOpening NestedGenericPositivity.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Fixpoint source_recipe_original recipe self depth :=
 match recipe with
 | nsr_parameter => tRel depth
 | nsr_self => tInd self [] [tRel depth]
 | nsr_apply ind u _ child => tInd ind u [source_recipe_original child self depth]
 end.
Fixpoint source_recipe_abstracted recipe marker depth :=
 match recipe with
 | nsr_parameter => tRel depth
 | nsr_self => tInd marker [] []
 | nsr_apply ind u _ child => tInd ind u [source_recipe_abstracted child marker depth]
 end.
Fixpoint source_constructor_original fields self depth :=
 match fields with
 | [] => tInd self [] [tRel depth]
 | field::rest => tProd field.(nsf_name) field.(nsf_sort) field.(nsf_result_sort)
   (source_recipe_original field.(nsf_recipe) self depth)
   (source_constructor_original rest self (S depth))
 end.
Fixpoint source_constructor_abstracted fields marker depth :=
 match fields with
 | [] => tInd marker [] []
 | field::rest => tProd field.(nsf_name) field.(nsf_sort) field.(nsf_result_sort)
   (source_recipe_abstracted field.(nsf_recipe) marker depth)
   (source_constructor_abstracted rest marker (S depth))
 end.
Lemma source_recipe_substitute recipe marker actual depth :
 subst [actual] depth (source_recipe_abstracted recipe marker depth) =
 source_recipe_term recipe marker [] actual depth.
Proof.
 induction recipe; cbn; [now rw Nat.leb_refl Nat.sub_diag|reflexivity|now rw IHrecipe].
Qed.
Lemma source_constructor_substitute fields marker actual : forall depth,
 subst [actual] depth (source_constructor_abstracted fields marker depth) =
 source_constructor_term fields marker [] actual depth.
Proof. induction fields; intro depth; cbn; [reflexivity|now rw source_recipe_substitute IHfields]. Qed.
Lemma source_recipe_universes recipe self marker depth :
 closedu 0 (source_recipe_abstracted recipe marker depth) = closedu 0 (source_recipe_original recipe self depth).
Proof. induction recipe; cbn; congruence. Qed.
Lemma source_constructor_universes fields self marker : forall depth,
 closedu 0 (source_constructor_abstracted fields marker depth) = closedu 0 (source_constructor_original fields self depth).
Proof. induction fields; intro depth; cbn; [reflexivity|now rw (source_recipe_universes _ self) IHfields]. Qed.

Section Abstraction.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Lemma source_recipe_abstraction recipe self marker depth Γ :
 source_recipe_foreign self.(inductive_mind) recipe ->
 abstract_nested_constructor Σ self marker [] 1 [tRel depth] Γ
   (source_recipe_original recipe self depth) (source_recipe_abstracted recipe marker depth).
Proof.
 intro foreign. induction recipe; cbn in *.
 - apply anc_closed. reflexivity.
 - apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
 - move/andP: foreign=> [name child]. apply anc_inductive.
   + intro same. rw same eqb_refl in name. discriminate.
   + constructor; [now apply IHrecipe|constructor].
Qed.
Lemma source_constructor_abstraction fields self marker : forall depth Γ,
 source_constructor_foreign self.(inductive_mind) fields ->
 abstract_nested_constructor Σ self marker [] 1 [tRel depth] Γ
   (source_constructor_original fields self depth) (source_constructor_abstracted fields marker depth).
Proof.
 induction fields as [|field rest IH]; intros depth Γ foreign; cbn.
 - apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
 - move/andP: foreign=> [first tail]. apply anc_product.
   + now apply source_recipe_abstraction.
   + change (abstract_nested_constructor Σ self marker [] 1 [tRel (S depth)]
       (vass (nsf_name field) (nsf_sort field) (source_recipe_original (nsf_recipe field) self depth)::Γ)
       (source_constructor_original rest self (S depth)) (source_constructor_abstracted rest marker (S depth))).
     now apply IH.
Qed.
End Abstraction.

(** The recursive head must use the recorded parameter unchanged. Foreign
    applications keep their structural actual view and require recorded count 1. *)
Fixpoint read_source_recipe (recorded : inductive -> option nat) self depth t : option nested_source_recipe :=
 match t with
 | tRel i => if i == depth then Some nsr_parameter else None
 | tInd ind u [actual] =>
   if ind == self then
     match actual with tRel i => if (u == []) && (i == depth) then Some nsr_self else None | _ => None end
   else if ind.(inductive_mind) == self.(inductive_mind) then None
   else match recorded ind with
     | Some 1 => option_map (nsr_apply ind u 1) (read_source_recipe recorded self depth actual)
     | _ => None end
 | _ => None
 end.
Lemma read_source_recipe_sound recorded self : forall t depth recipe,
 read_source_recipe recorded self depth t = Some recipe ->
 t = source_recipe_original recipe self depth /\ source_recipe_foreign self.(inductive_mind) recipe = true.
Proof.
 fix IH 1. intros t depth recipe found. destruct t; cbn in found; try discriminate.
 - destruct (eqb_spec n depth); [subst|discriminate]. inversion found; subst. split; reflexivity.
 - destruct args as [|actual [|other rest]]; try discriminate.
   destruct (eqb_spec ind self) as [same|different].
   + subst ind. destruct actual; try discriminate.
     destruct (eqb_spec ui []) as [same|different]; cbn in found; [subst ui|discriminate].
     destruct (eqb_spec n depth); [subst|discriminate]. inversion found; subst. split; reflexivity.
   + destruct (eqb_spec (inductive_mind ind) (inductive_mind self)) as [same|foreign]; [discriminate|].
     destruct (recorded ind) as [[|[|n]]|]; try discriminate.
     destruct (read_source_recipe recorded self depth actual) as [child|] eqn:parsed; [|discriminate].
     inversion found; subst recipe. destruct (IH actual depth child parsed) as [same valid].
     split; cbn; [now rw same|]. rw valid andb_true_r.
     destruct (eqb_spec (inductive_mind self) (inductive_mind ind)); [congruence|reflexivity].
Qed.
Fixpoint read_source_constructor recorded self depth t : option (list nested_source_field) :=
 match t with
 | tProd na sA sB A B =>
   match read_source_recipe recorded self depth A, read_source_constructor recorded self (S depth) B with
   | Some recipe, Some rest => Some ({|nsf_name:=na; nsf_sort:=sA; nsf_result_sort:=sB; nsf_recipe:=recipe|}::rest)
   | _,_ => None end
 | _ => match read_source_recipe recorded self depth t with Some nsr_self => Some [] | _ => None end
 end.
Lemma read_source_result_sound recorded self t depth fields :
 (match read_source_recipe recorded self depth t with Some nsr_self => Some [] | _ => None end) = Some fields ->
 t = source_constructor_original fields self depth /\ source_constructor_foreign self.(inductive_mind) fields = true.
Proof.
 destruct (read_source_recipe recorded self depth t) as [[| |ind u uniform child]|] eqn:parsed; try discriminate.
 intro found. inversion found; subst. split; [exact (proj1 (read_source_recipe_sound _ _ _ _ _ parsed))|reflexivity].
Qed.
Lemma read_source_constructor_sound recorded self t : forall depth fields,
 read_source_constructor recorded self depth t = Some fields ->
 t = source_constructor_original fields self depth /\ source_constructor_foreign self.(inductive_mind) fields = true.
Proof.
 induction t; intros depth fields found; cbn [read_source_constructor] in found;
 try solve [eapply (read_source_result_sound recorded); exact found].
 destruct (read_source_recipe recorded self depth t1) as [recipe|] eqn:parsed; [|discriminate].
 destruct (read_source_constructor recorded self (S depth) t2) as [rest|] eqn:tail; [|discriminate].
 inversion found; subst. destruct (read_source_recipe_sound _ _ _ _ _ parsed) as [field_eq foreign].
 destruct (IHt2 _ _ tail) as [rest_eq rest_foreign]. split; cbn; [now rw field_eq rest_eq|unfold source_constructor_foreign in rest_foreign; now rw foreign rest_foreign].
Qed.

Fixpoint read_source_templates recorded owner ind container body (ctors : list constructor_body) :=
 match ctors with
 | [] => Some []
 | cd::rest =>
   let source := nested_constructor_source ind.(inductive_mind) container body cd in
   match read_source_constructor recorded ind 0 source, read_source_templates recorded owner ind container body rest with
   | Some fields, Some templates =>
       if closedu 0 source && source_constructor_foreign owner fields then Some (fields::templates) else None
   | _,_ => None end
 end.
Lemma read_source_templates_parsed recorded owner ind container body ctors templates :
 read_source_templates recorded owner ind container body ctors = Some templates ->
 All2 (fun cd fields => closedu 0 (nested_constructor_source ind.(inductive_mind) container body cd) /\
   read_source_constructor recorded ind 0 (nested_constructor_source ind.(inductive_mind) container body cd) = Some fields /\ source_constructor_foreign owner fields = true)
 ctors templates.
Proof.
 revert templates. induction ctors as [|cd rest IH]; intros templates found; cbn in found.
 - inversion found; constructor.
 - destruct (read_source_constructor recorded ind 0 (nested_constructor_source ind.(inductive_mind) container body cd))
     as [fields|] eqn:parsed; [|discriminate].
   destruct (read_source_templates recorded owner ind container body rest) as [tail|] eqn:more; [|discriminate].
   destruct (closedu 0 (nested_constructor_source ind.(inductive_mind) container body cd) &&
     source_constructor_foreign owner fields) eqn:valid; [|discriminate].
   inversion found; subst. move/andP: valid=> [closed foreign]. constructor.
   + split; [exact closed|split; assumption].
   + now apply IH.
Qed.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Lemma read_source_constructor_certificate recorded ind container body cd fields :
 container.(ind_npars) = 1 -> abstract_ind_instance container = [] ->
 firstn 1 (to_extended_list (smash_context [] container.(ind_params))) = [tRel 0] ->
 closedu 0 (nested_constructor_source ind.(inductive_mind) container body cd) ->
 read_source_constructor recorded ind 0 (nested_constructor_source ind.(inductive_mind) container body cd) = Some fields ->
 forall marker actual, ∑ abstracted,
   generic_reduction_abstraction Σ ind marker container body cd 1 abstracted *
   (nested_generic_constructor_instance [] 1 [actual] container body abstracted =
    source_constructor_term fields marker [] actual 0).
Proof.
 intros count instance parameters closed parsed marker actual.
 destruct (read_source_constructor_sound _ _ _ _ _ parsed) as [source foreign].
 exists (source_constructor_abstracted fields marker 0). split.
 - unfold generic_reduction_abstraction. rw instance parameters source.
   now apply source_constructor_abstraction.
 - replace 1 with container.(ind_npars) at 1 by congruence.
   rw (nested_generic_constructor_instance_all [] [actual] container body _ ltac:(cbn; lia)).
   rw count. unfold nested_constructor_instance. cbn [firstn List.rev].
   assert (template_closed : closedu 0 (source_constructor_abstracted fields marker 0)).
   { rw (source_constructor_universes _ ind) -source. exact closed. }
   rw (closedu_subst_instance [] _ template_closed). apply source_constructor_substitute.
Qed.
Lemma read_source_templates_certificates recorded owner ind container body ctors templates :
 container.(ind_npars) = 1 -> abstract_ind_instance container = [] ->
 firstn 1 (to_extended_list (smash_context [] container.(ind_params))) = [tRel 0] ->
 read_source_templates recorded owner ind container body ctors = Some templates ->
 All2 (fun cd fields => (is_true (source_constructor_foreign owner fields) *
   (forall marker actual, ∑ abstracted,
     generic_reduction_abstraction Σ ind marker container body cd 1 abstracted *
     (nested_generic_constructor_instance [] 1 [actual] container body abstracted =
       source_constructor_term fields marker [] actual 0)))%type) ctors templates.
Proof.
 intros count instance parameters. revert templates. induction ctors as [|cd rest IH]; intros templates found; cbn in found.
 - inversion found; constructor.
 - destruct (read_source_constructor recorded ind 0 (nested_constructor_source (inductive_mind ind) container body cd))
     as [fields|] eqn:parsed; [|discriminate].
   destruct (read_source_templates recorded owner ind container body rest) as [tail|] eqn:more; [|discriminate].
   destruct (closedu 0 (nested_constructor_source (inductive_mind ind) container body cd) &&
     source_constructor_foreign owner fields) eqn:valid; [|discriminate].
   inversion found; subst. move/andP: valid=> [closed foreign]. constructor.
   + split; [exact foreign|]. now apply (read_source_constructor_certificate recorded).
   + now apply IH.
Qed.

(** Metadata and extraction success suffice; clients no longer provide one
    abstraction/substitution proof per constructor, marker and actual. *)
Definition extracted_compositional_source recorded owner ind container body templates
 (declared : declared_inductive Σ ind container body)
 (single : container.(ind_bodies) = [body]) (index : ind.(inductive_ind) = 0)
 (foreign : ind.(inductive_mind) <> owner)
 (count : container.(ind_npars) = 1)
 (parameters : container.(ind_npars) = context_assumptions container.(ind_params))
 (instance : abstract_ind_instance container = [])
 (formal : firstn 1 (to_extended_list (smash_context [] container.(ind_params))) = [tRel 0])
 (arity : ind_realargs body = 1)
 (independent : forall actual, nested_indices_nonrecursive owner [] container.(ind_params)
   (firstn container.(ind_npars) [actual]) body)
 (extracted : read_source_templates recorded owner ind container body body.(ind_ctors) = Some templates) :
 compositional_parameter_source generic_reduction_abstraction Σ owner ind [] 1.
Proof.
 refine {| cps_container:=container; cps_body:=body; cps_templates:=templates;
   cps_declared:=declared; cps_single:=single; cps_index:=index; cps_foreign:=foreign;
   cps_parameters:=parameters; cps_recorded:=eq_refl; cps_prefix:=_; cps_arity:=arity;
   cps_independent:=independent; cps_sources:=_ |}.
 - lia.
 - now apply (read_source_templates_certificates recorded).
Defined.
Definition read_compositional_source (recorded : inductive -> option nat) owner ind (uniform : nat) container body
 (declared : declared_inductive Σ ind container body)
 (single : container.(ind_bodies) = [body]) (index : ind.(inductive_ind) = 0)
 (foreign : ind.(inductive_mind) <> owner)
 (count : container.(ind_npars) = 1)
 (parameters : container.(ind_npars) = context_assumptions container.(ind_params))
 (instance : abstract_ind_instance container = [])
 (formal : firstn 1 (to_extended_list (smash_context [] container.(ind_params))) = [tRel 0])
 (arity : ind_realargs body = 1)
 (independent : forall actual, nested_indices_nonrecursive owner [] container.(ind_params)
   (firstn container.(ind_npars) [actual]) body)
 :
 option (compositional_parameter_source generic_reduction_abstraction Σ owner ind [] uniform).
Proof.
 destruct uniform as [|[|uniform]]; [exact None| |exact None].
 destruct (read_source_templates recorded owner ind container body body.(ind_ctors)) as [templates|] eqn:found; [|exact None].
 exact (Some (extracted_compositional_source recorded owner ind container body templates declared single index foreign
   count parameters instance formal arity independent found)).
Defined.
End Certificates.
