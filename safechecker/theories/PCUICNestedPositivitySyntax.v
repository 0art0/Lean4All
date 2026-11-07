(* Distributed under the terms of the MIT license. *)

(** * PCUICNestedPositivitySaturation *)

From Equations.Prop Require Import DepElim.
(** Structural full-application invariant for computational inductive and
    constructor nodes. Signatures may include symbolic heads; they need not be
    typing environments. Typing supplies the invariant for declared heads,
    and substitution and signature extension preserve it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICClosed PCUICTyping PCUICGlobalEnv.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICSize PCUICCases PCUICPositivityReduction PCUICAnnotationSkeleton PCUICWeakeningEnvTyp PCUICCompletion PCUICGuardSpecification PCUICContextSubst PCUICEquality PCUICWeakeningEnv PCUICNestedPositivity PCUICSigmaCalculus PCUICSubstitution PCUICSubslet PCUICTelescopeWf PCUICPositivityDefault.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.SafeChecker Require PCUICConstructorType.
From MetaRocq.PCUIC.Conversion Require PCUICNormalFormEquality PCUICNormalSyntax PCUICDeepNormal PCUICDeepNormalDeterminism.
From MetaRocq.PCUIC.Conversion Require PCUICInstConv.
From MetaRocq.PCUIC.Typing Require PCUICCompletion PCUICWeakeningEnvTyp.
From Equations Require Equations.
Local Open Scope type_scope.
Definition nested_head_signature := inductive -> option nat -> option nat.
Definition nested_head_count (signature:nested_head_signature) ind constructor nargs :=
 match signature ind constructor with Some expected => Nat.eqb nargs expected | None => false end.
Fixpoint nested_head_saturated (signature:nested_head_signature) (t:term) : bool :=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ => true
 | tEvar _ args => forallb (nested_head_saturated signature) args
 | tProd _ _ _ A B => nested_head_saturated signature A && nested_head_saturated signature B
 | tLambda _ _ _ A _ body => nested_head_saturated signature A && nested_head_saturated signature body
 | tLetIn _ _ value A body _ => nested_head_saturated signature value && nested_head_saturated signature A && nested_head_saturated signature body
 | tApp _ _ _ _ _ f a => nested_head_saturated signature f && nested_head_saturated signature a
 | tInd ind _ args => nested_head_count signature ind None #|args| && forallb (nested_head_saturated signature) args
 | tConstruct ind c _ args => nested_head_count signature ind (Some c) #|args| && forallb (nested_head_saturated signature) args
 | tCase _ p c branches => forallb (nested_head_saturated signature) p.(pparams) && nested_head_saturated signature p.(preturn) && nested_head_saturated signature c && forallb (fun b=>nested_head_saturated signature b.(bbody)) branches
 | tProj _ _ _ _ c => nested_head_saturated signature c
 | tFix defs _ | tCoFix defs _ => forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs
 | tPrim p => test_prim (nested_head_saturated signature) p
 end.
Lemma nested_head_saturated_lift signature t n k :
 nested_head_saturated signature (lift n k t) = nested_head_saturated signature t.
Proof.
 revert k; induction t using term_forall_list_ind; intro k; cbn in *;
 autorewrite with map; try rewrite ?length_map; unfold shiftf,map_def,test_def in *; cbn in *; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.
Lemma nested_head_saturated_instance signature t u :
 nested_head_saturated signature (subst_instance u t) = nested_head_saturated signature t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; try rewrite ?length_map; unfold map_def,map_def_su,test_def in *;
 cbn in *; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.
Lemma nested_head_saturated_subst signature t values k :
 nested_head_saturated signature t -> forallb (nested_head_saturated signature) values ->
 nested_head_saturated signature (subst values k t).
Proof.
 intros original replacements. induction t in k, original |- * using term_forall_list_ind;
 cbn in *; autorewrite with map; try rewrite ?length_map;
 unfold shiftf,map_def,test_def in *;
 repeat (rtoProp; cbn in *; solve_all); try easy.
 - destruct (Nat.leb k n); [|reflexivity]. destruct (nth_error values (n-k)) eqn:selected; [|reflexivity].
   rewrite nested_head_saturated_lift. exact (nth_error_all selected replacements).
Qed.
Definition nested_signature_models (Σ:global_env_ext) (signature:nested_head_signature) :=
 (forall ind md body u, declared_inductive Σ ind md body ->
   signature ind None = Some (context_assumptions (List.rev (ind_telescope md body u)))) *
 (forall ind c md body cd u, declared_constructor Σ (ind,c) md body cd ->
   signature ind (Some c) = Some (context_assumptions (List.rev (cstr_telescope ind md cd u)))).
Lemma nested_ctx_inst_saturated {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext}
 signature Γ args Δ (models:nested_signature_models Σ signature)
 (inputs:ctx_inst (Prop_conj typing
   (fun Σ Γ t T => forall signature, nested_signature_models Σ signature -> nested_head_saturated signature t) Σ) Γ args Δ) :
 forallb (nested_head_saturated signature) args.
Proof.
 induction inputs as [|na s A a args Δ [typed saturated] inputs ih|na s b A args Δ inputs ih];
 cbn; [reflexivity| |exact ih]. now rewrite (saturated signature models), ih.
Qed.
Lemma nested_local_env_saturated {Σ:global_env_ext} signature Γ (models:nested_signature_models Σ signature)
 (local:All_local_env (fun Γ j=>forall signature, nested_signature_models Σ signature ->
    lift_wfb_term (nested_head_saturated signature) j) Γ) : test_context (nested_head_saturated signature) Γ.
Proof.
 induction local as [|Γ na s A local ih data|Γ na s b A local ih data];
 cbn; [reflexivity| |]; rewrite ih; exact (data signature models).
Qed.
Lemma typing_head_saturation {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} :
 env_prop (fun Σ Γ t T => forall signature, nested_signature_models Σ signature -> nested_head_saturated signature t)
  (fun Σ Γ j=>forall signature, nested_signature_models Σ signature -> lift_wfb_term (nested_head_saturated signature) j)
  (fun Σ Γ=>forall signature, nested_signature_models Σ signature -> test_context (nested_head_saturated signature) Γ).
Proof.
 apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros;
 unfold lift_wfb_term in *; cbn in *;
 repeat match goal with
 | h:forall signature, nested_signature_models ?env signature -> _, ready:nested_signature_models ?env ?signature |- _ =>
   specialize (h signature ready)
 end; try solve [repeat (rtoProp; cbn in *; solve_all); intuition auto].
 - destruct X as (term_conj & s & [typed_ty saturated_ty] & conditions).
   specialize (saturated_ty signature H). apply andb_true_iff; split; [|exact saturated_ty].
   destruct j_term as [tm|]; cbn in term_conj |- *; [exact (term_conj.2 signature H)|reflexivity].
 - eapply nested_local_env_saturated; eassumption.
 - apply andb_true_iff; split.
   + unfold nested_head_count. rewrite (H1.1 _ _ _ u isdecl).
     apply Nat.eqb_eq. exact (ctx_inst_length X0).
   + eapply nested_ctx_inst_saturated; eassumption.
 - apply andb_true_iff; split.
   + unfold nested_head_count. rewrite (H1.2 _ _ _ _ _ u isdecl).
     apply Nat.eqb_eq. exact (ctx_inst_length X0).
   + eapply nested_ctx_inst_saturated; eassumption.
 - pose proof (arguments:=nested_ctx_inst_saturated signature Γ _ _ H14 X2).
   rewrite forallb_app in arguments. apply andb_true_iff in arguments as [parameters indices_saturated].
   assert (branches:forallb (fun br=>nested_head_saturated signature br.(bbody)) brs).
   { apply All_forallb. eapply All2i_All_right; [exact X4|].
     intros idx cd br [alpha [context [[typed_body saturated_body] typed_result]]].
     exact (saturated_body signature H14). }
   now rewrite parameters, branches, H7, H3.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
   specialize (a0 signature H3); specialize (b signature H3); cbn in a0,b;
   apply andb_true_iff in b as [body ty]; unfold test_def; apply andb_true_iff; split; assumption.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
   specialize (a0 signature H3); specialize (b signature H3); cbn in a0,b;
   apply andb_true_iff in b as [body ty]; unfold test_def; apply andb_true_iff; split; assumption.
 - destruct p as [tag []]; cbn in *; try reflexivity.
   depelim X0. rewrite (hty signature H3), (hdef signature H3), !andb_true_r.
   apply All_forallb. eapply All_impl; [exact hvalue|].
   intros x saturated. exact (saturated signature H3).
Qed.

Definition nested_declared_signature (Σ:global_env) : nested_head_signature :=
 fun ind constructor =>
 match constructor with
 | None => match lookup_inductive Σ ind with
   | Some (md,body) => Some (context_assumptions (ind_telescope md body Instance.empty))
   | None => None end
 | Some c => match lookup_constructor Σ ind c with
   | Some (md,body,cd) => Some (context_assumptions (cstr_telescope ind md cd Instance.empty))
   | None => None end
 end.
Lemma nested_declared_signature_models {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext} (wfΣ:wf Σ) :
 nested_signature_models Σ (nested_declared_signature Σ.1).
Proof.
 split; intros; unfold nested_declared_signature, lookup_inductive, lookup_constructor.
 - pose proof (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ:=wfΣ) H)) as found.
   change (lookup_inductive Σ.1 ind = Some (md,body)) in found.
   unfold lookup_inductive in found. rewrite found.
   f_equal. rewrite context_assumptions_rev. unfold ind_telescope.
   repeat rewrite context_assumptions_app; repeat rewrite context_assumptions_subst_instance; reflexivity.
 - pose proof (declared_constructor_lookup_gen (declared_constructor_to_gen (wfΣ:=wfΣ) H)) as found.
   change (lookup_constructor Σ.1 ind c = Some (md,body,cd)) in found.
   unfold lookup_constructor in found. rewrite found.
   f_equal. rewrite context_assumptions_rev. unfold cstr_telescope, app_context.
   repeat rewrite context_assumptions_app; repeat rewrite context_assumptions_subst_instance; reflexivity.
Qed.
Lemma nested_typed_head_saturated {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ:global_env_ext} {Γ t T} :
 wf Σ -> typing Σ Γ t T -> nested_head_saturated (nested_declared_signature Σ.1) t.
Proof.
 intros wfΣ typed. exact (env_prop_typing typing_head_saturation Σ wfΣ Γ t T typed _ (nested_declared_signature_models wfΣ)).
Qed.

Definition nested_signature_extension (source target:nested_head_signature) :=
 forall ind constructor n, source ind constructor = Some n -> target ind constructor = Some n.
Lemma nested_head_count_extension source target (extends:nested_signature_extension source target) ind constructor n :
 nested_head_count source ind constructor n -> nested_head_count target ind constructor n.
Proof.
 unfold nested_head_count. destruct (source ind constructor) eqn:found; [|discriminate].
 now rewrite (extends _ _ _ found).
Qed.
Lemma nested_head_saturated_extension source target (extends:nested_signature_extension source target) t :
 nested_head_saturated source t -> nested_head_saturated target t.
Proof.
 induction t using term_forall_list_ind; intro saturated; cbn in *; unfold test_def in *;
 repeat (rtoProp; cbn in *; solve_all); try easy;
 eapply nested_head_count_extension; eassumption.
Qed.
Lemma nested_signature_models_extension Σ source target :
 nested_signature_models Σ source -> nested_signature_extension source target -> nested_signature_models Σ target.
Proof.
 intros [inds ctors] extends. split; intros; apply extends; [eapply inds|eapply ctors]; eassumption.
Qed.
Definition nested_signature_add (signature:nested_head_signature) marker arity : nested_head_signature :=
 fun ind constructor => if eqb ind marker && match constructor with None=>true|Some _=>false end
 then Some arity else signature ind constructor.
Lemma nested_signature_add_extends signature marker arity : signature marker None=None ->
 nested_signature_extension signature (nested_signature_add signature marker arity).
Proof.
 intros missing ind constructor n found. unfold nested_signature_add.
 destruct constructor; cbn; [now rewrite andb_false_r|].
 rewrite andb_true_r. destruct (eqb_spec ind marker); [subst; congruence|exact found].
Qed.
Lemma nested_signature_added signature marker arity : nested_signature_add signature marker arity marker None = Some arity.
Proof. unfold nested_signature_add. now rewrite eqb_refl. Qed.

Lemma nested_head_saturated_spine signature head args :
 nested_head_saturated signature (mkApps head args) =
 (nested_head_saturated signature head && forallb (fun a=>nested_head_saturated signature a.(aa_arg)) args).
Proof.
 induction args as [|a args ih] in head |- *; cbn; [now rewrite andb_true_r|].
 rewrite ih. cbn. now rewrite andb_assoc.
Qed.

(** * PCUICPositivityReduce *)

(** * Shared syntactic helpers for positivity reduction.

    The direct positivity worker is in [TemplateDirectPositivity]. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICSize PCUICTyping.

Module PCUICPositivityReduce.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nth_error_split_at {A} (l : list A) n (a : A) :
  nth_error l n = Some a -> l = firstn n l ++ a :: skipn (S n) l /\ #|firstn n l| = n.
Proof.
  induction l in n |- *; destruct n; cbn; try discriminate.
  - intros [= ->]. split; reflexivity.
  - intro found. destruct (IHl n found) as [decomposed count]. split.
    + now rw -decomposed.
    + now rw count.
Qed.

(** The head of a spine does not depend on the arguments already read. *)
Lemma decompose_app_rec_head t l :
  fst (decompose_app_rec t l) = fst (decompose_app t).
Proof.
  induction t in l |- *; try reflexivity.
  cbn [decompose_app_rec]. unfold decompose_app. cbn [decompose_app_rec].
  now rw !IHt3.
Qed.

Lemma fix_spine_app na sA sB A B f a :
  fix_spine (tApp na sA sB A B f a) = fix_spine f.
Proof.
  unfold fix_spine, decompose_app. cbn [decompose_app_rec].
  now rw decompose_app_rec_head.
Qed.

(** ** Determinism, and completeness of the search

    The checker computes one reduct.  It decides positivity because the
    relation has at most one reduct, and because [head_reduct] finds it
    whenever there is one. *)

Lemma mkApps_cons_isApp f a l : isApp (mkApps f (a :: l)) = true.
Proof. induction l in f, a |- *; [destruct a; reflexivity|]. exact (IHl _ _). Qed.

(** A spine equal to a term that is not an application has no arguments. *)
Lemma mkApps_nonapp f args t : mkApps f args = t -> isApp t = false -> (args = []) * (f = t).
Proof.
  destruct args as [|a args]; [intros e _; exact (eq_refl, e)|].
  intros <- h. now rw mkApps_cons_isApp in h.
Qed.

Ltac spine_absurd h :=
  let nil := fresh "nil" in let head := fresh "head" in
  first [destruct (mkApps_nonapp _ _ _ h eq_refl) as [nil head]
        |symmetry in h; destruct (mkApps_nonapp _ _ _ h eq_refl) as [nil head]];
  try subst; try discriminate;
  first [match goal with hn : nth_error [] _ = Some _ |- _ => destruct _; discriminate hn end
        |match goal with hl : _ ++ _ :: _ = [] |- _ => destruct (app_cons_not_nil _ _ _ hl) end].

Lemma fix_spine_fix mfix idx args : fix_spine (mkApps (tFix mfix idx) args) = true.
Proof. unfold fix_spine. now rw decompose_app_mkApps. Qed.

Section Determinism.
Context (Σ : global_env_ext) (Γ : context).

Lemma step_shape t u : positivity_step Σ Γ t u ->
  match t with
  | tLetIn _ _ _ _ _ _ | tConst _ _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _
  | tProj _ _ _ _ _ => True
  | _ => False
  end.
Proof.
  intro step. destruct step; cbn; try exact I.
  - destruct args as [|a0 args]; [destruct narg; discriminate|].
    pose proof (mkApps_cons_isApp (tFix mfix idx) a0 args) as h.
    destruct (mkApps _ _); try exact I; discriminate h.
  - destruct pre as [|p0 pre]; cbn [app];
      [pose proof (mkApps_cons_isApp (tFix mfix idx) a suffix) as h
      |pose proof (mkApps_cons_isApp (tFix mfix idx) p0 (pre ++ a :: suffix)) as h];
      destruct (mkApps _ _); try exact I; discriminate h.
Qed.

Lemma let_step_inv na sB b B t T v :
  positivity_step Σ Γ (tLetIn na sB b B t T) v -> v = t{0 := b}.
Proof.
  intro step. remember (tLetIn na sB b B t T) as w eqn:shape.
  destruct step; try discriminate; try (spine_absurd shape; fail).
  injection shape; intros; subst. reflexivity.
Qed.

Lemma lambda_no_step na sA sB A B b v : positivity_step Σ Γ (tLambda na sA sB A B b) v -> False.
Proof. intro step. exact (step_shape _ _ step). Qed.
End Determinism.

(** Positivity reduction never reads the local context, so it transports to
    any other context. *)
Lemma positivity_step_context {cf : checker_flags} (Σ : global_env_ext) Γ Γ' t u :
  positivity_step Σ Γ t u -> positivity_step Σ Γ' t u.
Proof.
  induction 1.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; eassumption.
  - eapply pos_iota; eassumption.
  - eapply pos_cofix_proj; eassumption.
  - eapply pos_proj; eassumption.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; eassumption.
  - eapply pos_step_app; eassumption.
  - eapply pos_step_case; eassumption.
  - eapply pos_step_proj; eassumption.
Qed.

Lemma positivity_reduction_context {cf : checker_flags} (Σ : global_env_ext) Γ Γ' t u :
  positivity_reduction Σ Γ t u -> positivity_reduction Σ Γ' t u.
Proof.
  induction 1.
  - apply pos_red_refl.
  - eapply pos_red_step; [exact (positivity_step_context Σ Γ Γ' _ _ p)|exact IHX].
Qed.
End PCUICPositivityReduce.
Export PCUICPositivityReduce.

(** * PCUICNestedPositivityConstructorShape *)

Set Default Goal Selector "1".
(** Original constructor sources are product/let telescopes ending at their
    declared head. Abstraction, instantiation and positivity reduction preserve
    this shape, replacing the conclusion head by the selected marker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICLiftSubst PCUICCases PCUICPositivityReduction.
Local Open Scope type_scope.
Inductive nested_constructor_telescope (ind:inductive) : term -> Type :=
| nct_conclusion u args : nested_constructor_telescope ind (tInd ind u args)
| nct_product na sa sb A B : nested_constructor_telescope ind B ->
  nested_constructor_telescope ind (tProd na sa sb A B)
| nct_let na s b A B T : nested_constructor_telescope ind B ->
  nested_constructor_telescope ind (tLetIn na s b A B T).
Lemma nested_constructor_telescope_occurrence ind t :
 nested_constructor_telescope ind t -> no_ind_occ ind.(inductive_mind) t = false.
Proof.
 induction 1; cbn; [now rewrite eqb_refl| |]; now rewrite IHX, andb_false_r.
Qed.
Lemma nested_constructor_telescope_lift ind t n k :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (lift n k t).
Proof. intro shape; induction shape in k |- *; cbn; constructor; auto. Qed.
Lemma nested_constructor_telescope_subst ind t values k :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (subst values k t).
Proof. intro shape; induction shape in k |- *; cbn; constructor; auto. Qed.
Lemma nested_constructor_telescope_instance ind t u :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (subst_instance u t).
Proof. intro shape; induction shape; cbn; constructor; auto. Qed.
Lemma nested_constructor_telescope_step Σ Γ ind t result :
 nested_constructor_telescope ind t -> positivity_step Σ Γ t result -> nested_constructor_telescope ind result.
Proof.
 intros shape step. destruct shape.
 - exfalso; exact (step_shape Σ Γ _ _ step).
 - exfalso; exact (step_shape Σ Γ _ _ step).
 - rewrite (let_step_inv _ _ _ _ _ _ _ _ _ step).
   now apply nested_constructor_telescope_subst.
Qed.
Lemma nested_constructor_telescope_reduction Σ Γ ind t result :
 positivity_reduction Σ Γ t result -> nested_constructor_telescope ind t -> nested_constructor_telescope ind result.
Proof. induction 1; intro shape; [exact shape|]. apply IHX. eapply nested_constructor_telescope_step; eassumption. Qed.
Lemma nested_constructor_telescope_products ind Γ s t :
 nested_constructor_telescope ind t -> nested_constructor_telescope ind (it_mkProd_or_LetIn Γ s t).
Proof.
 induction Γ as [|[na body A sa] Γ ih] in s,t |- *; intro shape; [exact shape|].
 change (nested_constructor_telescope ind
   (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s)
    (mkProd_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s t))).
 apply ih. destruct body; constructor; exact shape.
Qed.
Lemma nested_constructor_source_telescope kn md body cd :
 nested_constructor_telescope (mkInd kn 0) (nested_constructor_source kn md body cd).
Proof.
 unfold nested_constructor_source, expand_lets,expand_lets_k.
 apply nested_constructor_telescope_subst, nested_constructor_telescope_lift,
  nested_constructor_telescope_products. apply nct_conclusion.
Qed.
Lemma nested_constructor_abstraction_telescope Σ owner marker u nrec parameters Γ source abstracted :
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source abstracted ->
 nested_constructor_telescope owner source -> nested_constructor_telescope marker abstracted.
Proof.
 intros checked. induction checked; intro shape.
 - pose proof (nested_constructor_telescope_occurrence _ _ shape) as occurs. congruence.
 - constructor.
 - inversion shape; subst. contradiction.
 - inversion shape; subst. constructor. now apply IHchecked2.
 - inversion shape.
 - apply IHchecked. eapply nested_constructor_telescope_reduction; eassumption.
Qed.
Lemma nested_constructor_instance_telescope ind u args source :
 nested_constructor_telescope ind source -> nested_constructor_telescope ind (nested_constructor_instance u args source).
Proof.
 intro shape. unfold nested_constructor_instance.
 apply nested_constructor_telescope_subst, nested_constructor_telescope_instance; exact shape.
Qed.

(** * PCUICPositivityPrefix *)

(** The shape of a telescope: which declarations are definitions.

    Positivity reduces, so it is not preserved when a definition's value
    changes freely, even to another value with no recursive occurrence:
    [x I] is positive under [x := fun X => X] and not under
    [x := fun X => X -> False]. Reannotating a parameter telescope is therefore
    a transport across equal skeletons ([PCUICPositivityAnnotations]); these
    facts about its shape are what that transport uses. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICClosed.
Import PCUICConstructorType.
Import DepElim.
Import Lia.

Module PCUICPositivityPrefix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Keep the positions of assumptions and local definitions. Their types,
    values, names and sort annotations may change. *)
Definition same_context_definition_shape :=
  All2 (fun d d' : context_decl =>
    isSome d.(decl_body) = isSome d'.(decl_body)).

Lemma same_context_definition_shape_variables Γ Γ' k
    (shape : same_context_definition_shape Γ Γ') :
  to_extended_list_k Γ k = to_extended_list_k Γ' k.
Proof.
  unfold to_extended_list_k.
  generalize (@nil term). induction shape as [|d d' Γ Γ' bodies tail ih] in k |- *;
    intros acc; cbn; [reflexivity|].
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    cbn in bodies; try discriminate; cbn; now rw ih.
Qed.
End PCUICPositivityPrefix.
Export PCUICPositivityPrefix.

(** * PCUICPositivityDeterminism *)

(** Selected positivity reduction is deterministic even for untyped symbolic
    fields. The fix-spine guard excludes overlap with application congruence. *)
Import DepElim.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping PCUICGlobalEnv PCUICPositivityReduction.
Import PCUICNormalFormEquality PCUICNormalSyntax.

Module PCUICPositivityDeterminism.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positivity_step.
Section Steps.
Context {cf:checker_flags} (Σ:global_env_ext) (Γ:context).
Lemma positivity_step_head_not_cofix t u :
 positivity_step Σ Γ t u -> head_cofix t=false.
Proof.
 induction 1; unfold head_cofix in *; rw ?head_tapp ?head_mkApps; try reflexivity.
 rw (head_tapp (mk_app_annot na sA sB A B a) f). exact IHX.
Qed.
Lemma positivity_step_not_cofix defs idx args t :
 positivity_step Σ Γ (mkApps (tCoFix defs idx) args) t -> False.
Proof.
 intro step. pose proof(positivity_step_head_not_cofix _ _ step) as absent.
 unfold head_cofix in absent. rw head_mkApps in absent. discriminate.
Qed.
Lemma positivity_constructor_prefix_no_step pre a suffix t :
 is_constructor #|pre| (map aa_arg (pre++a::suffix))=true ->
 positivity_step Σ Γ a.(aa_arg) t -> False.
Proof.
 destruct a as [na sdom scod dom cod argument].
 unfold is_constructor. rw map_app nth_error_app_ge; [now len|].
 replace (#|pre| - #|map aa_arg pre|)%nat with 0 by (len; lia). cbn.
 intros constructor step. pose proof (@step_shape Σ Γ _ _ step) as shape.
 destruct argument; try discriminate constructor; exact shape.
Qed.
Ltac positivity_absurd := exfalso;
 match goal with
 | H:positivity_step _ _ (mkApps (tCoFix _ _) _) _ |- _ => eapply positivity_step_not_cofix; exact H
 | H:positivity_step _ _ _ _ |- _ => let shape:=fresh "shape" in pose proof(@step_shape Σ Γ _ _ H) as shape; contradiction
 end.
Ltac fix_congruence_absurd := exfalso;
 match goal with
 | H:mkApps(tFix ?defs ?idx) ?args = tApp _ _ _ _ _ ?f _, E:fix_spine ?f=false |- _ =>
   let F:=fresh in pose proof(fix_spine_fix defs idx args) as F; rw H fix_spine_app E in F; discriminate
 | H:tApp _ _ _ _ _ ?f _ = mkApps(tFix ?defs ?idx) ?args, E:fix_spine ?f=false |- _ =>
   let F:=fresh in pose proof(fix_spine_fix defs idx args) as F; rw -H fix_spine_app E in F; discriminate
 end.
Theorem positivity_step_deterministic t u :
 positivity_step Σ Γ t u -> forall v, positivity_step Σ Γ t v -> u=v.
Proof.
 induction 1; intros v other; depelim other.
 all: try reflexivity.
 all: try head_absurd.
 all: try fix_congruence_absurd.
 all: try positivity_absurd.
 all: try (now f_equal; congruence).
 all: try (now f_equal; eauto).
 all: try (now cofix_spine_inj; f_equal; congruence).
 all: apply mkApps_notApp_inj in H as [heads arguments]; [|reflexivity|reflexivity].
 all: noconf heads.
 - subst args0. assert (fn=fn0) by congruence. now subst fn0.
 - exfalso. subst args. assert(count:narg=#|pre|) by congruence. rw count in e1. exact(positivity_constructor_prefix_no_step _ _ _ _ e1 other).
 - exfalso. subst args. assert(count:narg0=#|pre|) by congruence. rw count in e4.
   exact(positivity_constructor_prefix_no_step _ _ _ _ e4 X).
 - assert(count:#|pre|=#|pre0|) by congruence.
   apply app_inj_length_l in arguments as [same_pre same_tail]; [|exact count].
   subst pre0. injection same_tail as same_arg same_suffix. subst a0 suffix0.
   now rw (IHX _ other).
Qed.
End Steps.
End PCUICPositivityDeterminism.
Export PCUICPositivityDeterminism.

(** * PCUICPositivityPreservation *)

(** Syntactic invariants used to transport constructor positivity. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICInduction PCUICLiftSubst PCUICClosed.
Import PCUICConstructorType.
Import PCUICDeepNormal PCUICDeepNormalDeterminism.
Import DepElim.
Import Lia.

Module PCUICPositivityPreservation.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positive_cstr.

Lemma no_ind_occ_lift kn t n k :
  no_ind_occ kn (lift n k t) = no_ind_occ kn t.
Proof.
  induction t in n, k |- * using term_forall_list_ind;
    cbn in *; autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    solve_all; try easy.
  - unfold map_predicate_k, map_branch_k. cbn.
    autorewrite with map. rw IHt b. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
Qed.

Lemma no_block_occ_context kn Γ Γ' t (lengths : #|Γ| = #|Γ'|) :
  no_block_occ kn Γ t = no_block_occ kn Γ' t.
Proof. unfold no_block_occ. now rw lengths. Qed.

(** Weak-head evaluation of a constructor telescope only eliminates leading
    lets. Its product and inductive heads cannot take a computational step. *)
Lemma positive_constructor_head_step {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    kn md i Γ t u (positive : positive_cstr Σ kn md i Γ t)
    (reduced : whred1 Σ Γ t u) : positive_cstr Σ kn md i Γ u.
Proof.
  destruct positive.
  - exfalso. pose proof (step_not_value_former _ _ _ reduced) as impossible.
    discriminate impossible.
  - depelim reduced; try head_absurd. exact positive.
  - exfalso. pose proof (step_not_value_former _ _ _ reduced) as impossible.
    discriminate impossible.
Qed.

Theorem positive_constructor_head_reduction {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    kn md i Γ t u (reduced : whred Σ Γ t u) :
  positive_cstr Σ kn md i Γ t -> positive_cstr Σ kn md i Γ u.
Proof.
  unfold whred in reduced. depind reduced; intro positive.
  - exact positive.
  - apply IHreduced2. eapply positive_constructor_head_step; eassumption.
Qed.

Section BlockTransport.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (source target : mutual_inductive_body)
  (universes : source.(ind_universes) = target.(ind_universes))
  (arities : All2 (fun b b' => ind_realargs b = ind_realargs b')
    source.(ind_bodies) target.(ind_bodies)).

Lemma positive_block_lookup ind body
    (declared : mdecl_at_i kn source body ind) :
  {body' & (ind_realargs body = ind_realargs body') * mdecl_at_i kn target body' ind}.
Proof.
  destruct declared as [name lookup].
  destruct (All2_nth_error_Some _ _ arities lookup) as [body' [found counts]].
  exists body'. split; [exact counts|now split].
Qed.

(** Positivity substitutes local definitions, discarding their type
    annotations. Only assumption types and definition values must agree. *)
Definition same_positivity_fields :=
  All2 (fun d d' : context_decl =>
    (d.(decl_body) = d'.(decl_body)) *
    match d.(decl_body) with
    | Some _ => True
    | None => d.(decl_type) = d'.(decl_type)
    end).

Lemma same_positivity_fields_subst Γ Γ' σ k
    (related : same_positivity_fields Γ Γ') :
  same_positivity_fields (subst_context σ k Γ) (subst_context σ k Γ').
Proof.
  induction related as [|d d' Γ Γ' [values types] tail ih]; [constructor|].
  rw !subst_context_snoc. constructor; [|exact ih].
  destruct d as [na [b|] A s], d' as [na' b' A' s'];
    cbn in values, types; rw -values; unfold subst_decl, map_decl; cbn;
    rw (All2_length tail); split; try reflexivity; try exact I; now rw types.
Qed.

Theorem positive_argument_block_transport Γ t
    (positive : positive_cstr_arg Σ kn source Γ t) :
  forall Γ', #|Γ| = #|Γ'| -> positive_cstr_arg Σ kn target Γ' t.
Proof.
  induction positive; intros Γ' lengths.
  - apply pos_arg_closed. now rw -(no_block_occ_context kn Γ Γ' ty lengths).
  - destruct (positive_block_lookup ind idecl m) as [body' [counts declared]].
    assert (instance : abstract_ind_instance source = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    rw instance. eapply pos_arg_concl with (idecl := body').
    + now rw -counts.
    + eapply All_impl; [exact a|]. intros arg absent.
      now rw -(no_block_occ_context kn Γ Γ' arg lengths).
    + exact declared.
  - apply pos_arg_let. now apply IHpositive.
  - apply pos_arg_ass.
    + now rw -(no_block_occ_context kn Γ Γ' ty lengths).
    + apply IHpositive. cbn. now rw lengths.
  - eapply pos_arg_red; [|now apply IHpositive].
    exact (positivity_reduction_context Σ Γ Γ' _ _ p).
Qed.

Theorem positive_constructor_block_transport i Γ t
    (positive : positive_cstr Σ kn source i Γ t) :
  forall Γ', #|Γ| = #|Γ'| -> positive_cstr Σ kn target i Γ' t.
Proof.
  induction positive; intros Γ' lengths.
  - assert (instance : abstract_ind_instance source = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    rw instance. apply pos_concl.
    eapply All_impl; [exact a|]. intros arg absent.
    now rw -(no_block_occ_context kn Γ Γ' arg lengths).
  - apply pos_let. now apply IHpositive.
  - apply pos_ass.
    + exact (positive_argument_block_transport _ _ p Γ' lengths).
    + apply IHpositive. cbn. now rw lengths.
Qed.

(** Recomputing the sorts on a constructor telescope does not change
    positivity. Definitions are zeta-reduced on both sides, so the result
    also covers parameters and arguments with local definitions. *)
Theorem positive_constructor_telescope_field_reannotation i Δ Δ'
    (fields : same_positivity_fields Δ Δ') :
  forall Γ Γ' s s' t, #|Γ| = #|Γ'| ->
    positive_cstr Σ kn source i Γ (it_mkProd_or_LetIn Δ s t) ->
    positive_cstr Σ kn target i Γ' (it_mkProd_or_LetIn Δ' s' t).
Proof.
  enough (complete : forall n Δ Δ', #|Δ| <= n -> same_positivity_fields Δ Δ' ->
    forall Γ Γ' s s' t, #|Γ| = #|Γ'| ->
    positive_cstr Σ kn source i Γ (it_mkProd_or_LetIn Δ s t) ->
    positive_cstr Σ kn target i Γ' (it_mkProd_or_LetIn Δ' s' t)).
  { exact (complete #|Δ| Δ Δ' (Nat.le_refl _) fields). }
  clear Δ Δ' fields. intros n. induction n as [|n ih]; intros Δ Δ' bound related Γ Γ' s s' t lengths positive.
  - destruct Δ; [|cbn in bound; lia]. depelim related.
    exact (positive_constructor_block_transport _ _ _ positive Γ' lengths).
  - destruct Δ using rev_case.
    + depelim related. exact (positive_constructor_block_transport _ _ _ positive Γ' lengths).
    + destruct Δ' using rev_case.
      * pose proof (All2_length related). rw length_app in H. cbn in H. lia.
      * pose proof (reversed := All2_rev _ _ _ _ _ related).
        rw !List.rev_app_distr in reversed. cbn in reversed. depelim reversed.
        destruct p as [values types].
        pose proof (tail := All2_rev _ _ _ _ _ reversed). rw !List.rev_involutive in tail.
        rw !it_mkProd_or_LetIn_app in positive |- *.
        destruct x as [na [b|] A sd], x0 as [na' [b'|] A' sd'];
          cbn in values, types; try discriminate; injection values as <- || idtac;
          try subst A'; cbn in positive |- *; depelim positive.
        -- apply pos_let.
           change (positive_cstr Σ kn target i Γ' (subst [b] 0 (it_mkProd_or_LetIn Δ' s' t))).
           rw subst_it_mkProd_or_LetIn in positive.
           rw (subst_it_mkProd_or_LetIn [b] 0 Δ' s' t).
           rw -(All2_length tail).
           eapply ih; [|exact (same_positivity_fields_subst _ _ _ _ tail)|exact lengths|exact positive].
           rw subst_context_length. rw length_app in bound. cbn in bound. lia.
        -- apply pos_ass.
           ++ exact (positive_argument_block_transport _ _ p Γ' lengths).
           ++ eapply ih; [|exact tail| |exact positive].
              ** rw length_app in bound. cbn in bound. lia.
              ** cbn. now rw lengths.
Qed.

End BlockTransport.

Lemma no_ind_occ_subst kn t σ k
    (values : forallb (no_ind_occ kn) σ) :
  no_ind_occ kn t -> no_ind_occ kn (subst σ k t).
Proof.
  induction t in k |- * using term_forall_list_ind; intros absent;
    cbn in *; autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    repeat (rtoProp; cbn in *; solve_all); try easy.
  - destruct (Nat.leb k n) eqn:above; cbn; [|reflexivity].
    destruct (nth_error σ (n - k)) as [value|] eqn:lookup; cbn; [|reflexivity].
    rw no_ind_occ_lift.
    exact (nth_error_all lookup values).
Qed.

Lemma no_ind_occ_subst_instance kn t u :
  no_ind_occ kn t@[u] = no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    solve_all; try easy.
  - unfold map_predicate, map_branch. cbn.
    autorewrite with map. rw IHt b. repeat (f_equal; solve_all).
Qed.

(** Substitution cannot remove an explicit occurrence of an inductive block. *)
Lemma no_ind_occ_subst_rev kn s k t : no_ind_occ kn (subst s k t) -> no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; rtoProp;
    unfold test_def in *; try now (repeat split; eauto).
  all: repeat match goal with H : is_true (forallb _ (map _ _)) |- _ => rw forallb_map in H end.
  all: solve [repeat split; eauto; solve_all].
Qed.
End PCUICPositivityPreservation.
Export PCUICPositivityPreservation.

(** * PCUICPositivitySkeleton *)

(** * Positivity reduction ignores annotations

    [annotation_skeleton] keeps the computational structure of a term, its
    binders and the names that bind them, and replaces every cache by a closed
    placeholder. This covers reconstruction that changes only hidden caches;
    eta expansion requires a separate computational simulation.

    Positivity reduction reads no cache, which is what makes it act alike on
    two terms with the same skeleton: [skeleton_step_simulation] matches each
    step of one by a step of the other, to reducts that again share a
    skeleton. A step also never creates a free variable
    ([positivity_step_closed]), because the declarations it reads are asked
    to be closed. Together these transport positivity across reconstructed
    annotations, reduction included. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICCases PCUICPositivityReduction.
Export PCUICAnnotationSkeleton.
Import Lia.

Module PCUICPositivitySkeleton.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma annotation_skeleton_occurrence kn t :
  no_ind_occ kn (annotation_skeleton t) = no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind; cbn in *; autorewrite with map;
    unfold test_def, map_def_su in *; cbn in *; solve_all; try easy;
    repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_noccur k n t :
  noccur_plain k n (annotation_skeleton t) = noccur_plain k n t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *; autorewrite with map;
    unfold test_def, map_def_su in *;
    cbn in *; solve_all; try easy.
  all: unfold erased_context; rewrite !length_map;
    repeat match goal with |- (_ && _) = (_ && _) => f_equal end.
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; cbn; intros ? ih;
    unfold erased_context; rewrite !length_map; now apply ih].
  all: try solve [solve_all].
Qed.
Lemma annotation_skeleton_lift t n k :
  annotation_skeleton (lift n k t) = lift n k (annotation_skeleton t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_subst t σ k :
  annotation_skeleton (subst σ k t) = subst (map annotation_skeleton σ) k (annotation_skeleton t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; try (repeat progress (f_equal; solve_all)).
  destruct (Nat.leb k n); cbn; [|reflexivity].
  rw nth_error_map. destruct (nth_error σ (n - k)); cbn; [now rw annotation_skeleton_lift|reflexivity].
Qed.

Lemma annotation_skeleton_all_occ P t :
  all_ind_occ P (annotation_skeleton t) = all_ind_occ P t.
Proof.
  induction t using term_forall_list_ind; cbn in *; autorewrite with map;
    unfold test_def, map_def, test_predicate_k, test_branches_k, test_branch_k in *; cbn in *;
    solve_all; try easy; repeat (f_equal; solve_all).
Qed.

Definition same_computational_annotations t t' := annotation_skeleton t = annotation_skeleton t'.

Lemma same_annotations_noccur k n t t' (same : same_computational_annotations t t') :
  noccur_plain k n t = noccur_plain k n t'.
Proof. rw -(annotation_skeleton_noccur k n t) -(annotation_skeleton_noccur k n t'). exact (f_equal (noccur_plain k n) same). Qed.
Lemma same_annotations_all_occ P t t' (same : same_computational_annotations t t') :
  all_ind_occ P t = all_ind_occ P t'.
Proof. rw -(annotation_skeleton_all_occ P t) -(annotation_skeleton_all_occ P t'). exact (f_equal (all_ind_occ P) same). Qed.

Lemma same_annotations_occurrence kn t t' (same : same_computational_annotations t t') :
  no_ind_occ kn t = no_ind_occ kn t'.
Proof. rw -(annotation_skeleton_occurrence kn t) -(annotation_skeleton_occurrence kn t'). exact (f_equal (no_ind_occ kn) same). Qed.

Lemma same_annotations_subst σ τ k t t'
    (values : map annotation_skeleton σ = map annotation_skeleton τ)
    (same : same_computational_annotations t t') :
  same_computational_annotations (subst σ k t) (subst τ k t').
Proof. unfold same_computational_annotations in *. now rw !annotation_skeleton_subst values same. Qed.

Lemma same_annotations_arguments kn Γ Γ' args args'
    (same : map annotation_skeleton args = map annotation_skeleton args')
    (closed : forallb (closedn #|Γ'|) args')
    (absent : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  All (fun occurrence_term => Box (no_block_occ kn Γ' occurrence_term)) args'.
Proof.
  induction absent in args', same, closed |- *; destruct args'; cbn in same; try discriminate.
  - constructor.
  - injection same as head tail. cbn in closed. move/andP: closed=> [hc ht].
    constructor; [|now apply IHabsent].
    destruct p as [p]. constructor. unfold no_block_occ in *. move/andP: p=> [_ ha]. apply/andP. split; [exact hc|].
    now rw -(same_annotations_occurrence kn _ _ head).
Qed.

Lemma same_annotations_block_absence kn Γ Γ' t t'
    (same : same_computational_annotations t t')
    (closed : closedn #|Γ'| t') (absent : no_block_occ kn Γ t) :
  no_block_occ kn Γ' t'.
Proof.
  unfold no_block_occ in *. move/andP: absent=> [_ occurrence].
  apply/andP; split; [exact closed|].
  now rw -(same_annotations_occurrence kn t t' same).
Qed.

(** ** Skeletons of spines, recursive blocks and iota reducts *)

Definition skeleton_annot (a : app_annot) : app_annot :=
  mk_app_annot {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0
    (tSort Sort.type0) (tSort Sort.type0) (annotation_skeleton a.(aa_arg)).

Lemma skeleton_mkApps f args :
  annotation_skeleton (mkApps f args) = mkApps (annotation_skeleton f) (map skeleton_annot args).
Proof. induction args in f |- *; [reflexivity|]. cbn. rw IHargs. reflexivity. Qed.

Lemma skeleton_isApp t : isApp (annotation_skeleton t) = isApp t.
Proof. destruct t; reflexivity. Qed.

Lemma skeleton_annot_arg a : aa_arg (skeleton_annot a) = annotation_skeleton (aa_arg a).
Proof. reflexivity. Qed.

(** A term whose skeleton is a spine is a spine with the same skeletons. *)
Lemma skeleton_spine t' h sargs :
  annotation_skeleton t' = mkApps h sargs -> isApp h = false ->
  ∑ f args, (t' = mkApps f args) × (annotation_skeleton f = h) × (map skeleton_annot args = sargs).
Proof.
  revert t'. induction sargs as [|x sargs IH] using rev_ind; intros t' same nonapp.
  - exists t', []. repeat split. exact same.
  - rw mkApps_app in same. cbn in same.
    destruct t'; cbn in same; try discriminate.
    injection same as ename esdom escod edom ecod ef earg.
    destruct (IH t'3 ef nonapp) as [f [args [shape [head spine]]]].
    exists f, (args ++ [mk_app_annot na sA sB t'1 t'2 t'4]). repeat split.
    + rw mkApps_app shape. reflexivity.
    + exact head.
    + rw map_app spine. cbn. f_equal. f_equal. destruct x; cbn in *. subst. reflexivity.
Qed.

Lemma skeleton_def_rarg d : rarg (skeleton_def d) = rarg d.
Proof. reflexivity. Qed.

Lemma skeleton_fix_subst m1 m2 :
  map skeleton_def m1 = map skeleton_def m2 ->
  map annotation_skeleton (fix_subst m1) = map annotation_skeleton (fix_subst m2).
Proof.
  intros same. unfold fix_subst.
  assert (count : #|m1| = #|m2|) by (rw -(length_map skeleton_def m1) same length_map; reflexivity).
  rw count. generalize #|m2| as n. induction n; [reflexivity|].
  cbn. rw IHn. f_equal. cbn. fold skeleton_def. now rw same.
Qed.

Lemma skeleton_cofix_subst m1 m2 :
  map skeleton_def m1 = map skeleton_def m2 ->
  map annotation_skeleton (cofix_subst m1) = map annotation_skeleton (cofix_subst m2).
Proof.
  intros same. unfold cofix_subst.
  assert (count : #|m1| = #|m2|) by (rw -(length_map skeleton_def m1) same length_map; reflexivity).
  rw count. generalize #|m2| as n. induction n; [reflexivity|].
  cbn. rw IHn. f_equal. cbn. fold skeleton_def. now rw same.
Qed.

Lemma skeleton_nth_def m1 m2 idx d :
  map skeleton_def m1 = map skeleton_def m2 -> nth_error m1 idx = Some d ->
  ∑ d', (nth_error m2 idx = Some d') × (skeleton_def d = skeleton_def d').
Proof.
  intros same found.
  assert (mapped : nth_error (map skeleton_def m2) idx = Some (skeleton_def d))
    by (rw -same nth_error_map found; reflexivity).
  rw nth_error_map in mapped.
  destruct (nth_error m2 idx) as [d'|]; cbn in mapped; [|discriminate].
  exists d'. split; [reflexivity|congruence].
Qed.

Lemma skeleton_unfold_fix m1 m2 idx narg fn :
  map skeleton_def m1 = map skeleton_def m2 -> unfold_fix m1 idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix m2 idx = Some (narg, fn')) × (annotation_skeleton fn = annotation_skeleton fn').
Proof.
  intros same. unfold unfold_fix.
  destruct (nth_error m1 idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as <- <-.
  destruct (skeleton_nth_def m1 m2 idx d same found) as [d' [found' sd]].
  rw found'. eexists. split.
  - f_equal. f_equal. symmetry. exact (f_equal rarg sd).
  - rw !annotation_skeleton_subst (skeleton_fix_subst m1 m2 same).
    f_equal. exact (f_equal dbody sd).
Qed.

Lemma skeleton_telescope_binder k t :
  telescope_binder k (annotation_skeleton t) = telescope_binder k t.
Proof.
  induction t in k |- *; cbn; try reflexivity.
  - destruct k; [reflexivity|apply IHt2].
  - apply IHt3.
Qed.

(** The skeleton keeps the binders of a fixpoint's declared type, so the
    relevance of its recursive argument. *)
Lemma skeleton_fix_argument_relevance m1 m2 idx :
  map skeleton_def m1 = map skeleton_def m2 ->
  fix_recursive_relevance m1 idx = fix_recursive_relevance m2 idx.
Proof.
  intros same. unfold fix_recursive_relevance.
  pose proof (f_equal (fun l => nth_error l idx) same) as mapped. cbn in mapped.
  rw !nth_error_map in mapped.
  destruct (nth_error m1 idx) as [d|], (nth_error m2 idx) as [d'|];
    cbn in mapped; try discriminate; [|reflexivity].
  injection mapped as _ et _ er.
  rw -(skeleton_telescope_binder _ d.(dtype)) -(skeleton_telescope_binder _ d'.(dtype)) er et.
  reflexivity.
Qed.

Lemma skeleton_unfold_cofix m1 m2 idx narg fn :
  map skeleton_def m1 = map skeleton_def m2 -> unfold_cofix m1 idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix m2 idx = Some (narg, fn')) × (annotation_skeleton fn = annotation_skeleton fn').
Proof.
  intros same. unfold unfold_cofix.
  destruct (nth_error m1 idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as <- <-.
  destruct (skeleton_nth_def m1 m2 idx d same found) as [d' [found' sd]].
  rw found'. eexists. split.
  - f_equal. f_equal. symmetry. exact (f_equal rarg sd).
  - rw !annotation_skeleton_subst (skeleton_cofix_subst m1 m2 same).
    f_equal. exact (f_equal dbody sd).
Qed.

Lemma skeleton_isConstruct_app t : isConstruct_app (annotation_skeleton t) = isConstruct_app t.
Proof. destruct t; reflexivity. Qed.

Lemma skeleton_is_constructor n args args' :
  map annotation_skeleton args = map annotation_skeleton args' ->
  is_constructor n args = is_constructor n args'.
Proof.
  intros same. unfold is_constructor.
  pose proof (f_equal (fun l => nth_error l n) same) as e. cbn in e. rw !nth_error_map in e.
  destruct (nth_error args n) as [a|], (nth_error args' n) as [a'|]; cbn in e; try discriminate;
    [|reflexivity].
  injection e as e. now rw -skeleton_isConstruct_app e skeleton_isConstruct_app.
Qed.

Lemma skeleton_decompose_app t :
  decompose_app (annotation_skeleton t) =
  (annotation_skeleton (fst (decompose_app t)), map skeleton_annot (snd (decompose_app t))).
Proof.
  destruct (decompose_app t) as [h args] eqn:e. cbn.
  pose proof (decompose_app_notApp _ _ _ e) as nonapp.
  apply decompose_app_inv in e. subst t. rw skeleton_mkApps.
  apply decompose_app_mkApps. now rw skeleton_isApp nonapp.
Qed.

Lemma skeleton_fix_spine t : fix_spine (annotation_skeleton t) = fix_spine t.
Proof.
  unfold fix_spine. rw skeleton_decompose_app. cbn.
  destruct (fst (decompose_app t)); reflexivity.
Qed.

Definition skeleton_context (Γ : context) : context := map_context annotation_skeleton Γ.

Lemma skeleton_extended_subst Γ k :
  map annotation_skeleton (extended_subst Γ k) = extended_subst (skeleton_context Γ) k.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH] in k |- *; [reflexivity| |].
  - cbn. rw IH annotation_skeleton_subst annotation_skeleton_lift.
    unfold skeleton_context. rw context_assumptions_map !extended_subst_length map_context_length.
    rw IH. reflexivity.
  - cbn. rw IH. reflexivity.
Qed.

Lemma skeleton_expand_lets Γ t :
  annotation_skeleton (expand_lets Γ t) =
  expand_lets (skeleton_context Γ) (annotation_skeleton t).
Proof.
  unfold expand_lets, expand_lets_k.
  rw annotation_skeleton_subst annotation_skeleton_lift skeleton_extended_subst.
  unfold skeleton_context. now rw context_assumptions_map map_context_length.
Qed.

Lemma skeleton_subst_context σ k Γ :
  skeleton_context (subst_context σ k Γ) =
  subst_context (map annotation_skeleton σ) k (skeleton_context Γ).
Proof.
  unfold skeleton_context, subst_context, map_context.
  rw map_fold_context_k -/(map_context _ _) fold_context_k_map.
  apply fold_context_k_ext. intros i t. cbn. apply annotation_skeleton_subst.
Qed.

(** The skeleton of an iota reduct is determined by the skeletons of the
    parameters, the arguments and the branch's body. *)
Lemma skeleton_iota ind mdecl cdecl npar (p : predicate term) args br :
  annotation_skeleton (positivity_iota_red ind mdecl cdecl npar p args br) =
  subst (List.rev (List.skipn npar (map annotation_skeleton args))) 0
    (expand_lets
      (subst_context (List.rev (map annotation_skeleton p.(pparams))) 0
        (skeleton_context (subst_instance p.(puinst) (cstr_branch_context ind mdecl cdecl))))
      (annotation_skeleton br.(bbody))).
Proof.
  unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
  rw annotation_skeleton_subst skeleton_expand_lets skeleton_subst_context.
  now rw !map_rev map_skipn.
Qed.

(** ** Inversion of skeleton equalities *)

Definition skeleton_predicate (p : predicate term) : predicate term :=
  {| puinst := p.(puinst); psort := Sort.type0;
     pparams := map annotation_skeleton p.(pparams);
     pindices := map annotation_skeleton p.(pindices);
     pcontext := erased_context p.(pcontext); preturn := annotation_skeleton p.(preturn) |}.

Definition skeleton_branch (b : branch term) : branch term :=
  {| bcontext := erased_context b.(bcontext); bbody := annotation_skeleton b.(bbody) |}.

Lemma skeleton_app_inv na sA sB A B f a t' :
  annotation_skeleton (tApp na sA sB A B f a) = annotation_skeleton t' ->
  ∑ na' sA' sB' A' B' f' a', (t' = tApp na' sA' sB' A' B' f' a') ×
    (annotation_skeleton f = annotation_skeleton f') × (annotation_skeleton a = annotation_skeleton a').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as ef ea.
  do 7 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_lambda_inv na sA sB A B b t' :
  annotation_skeleton (tLambda na sA sB A B b) = annotation_skeleton t' ->
  ∑ na' sA' sB' A' B' b', (t' = tLambda na' sA' sB' A' B' b') ×
    (annotation_skeleton b = annotation_skeleton b').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as en eA eb.
  do 6 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_letin_inv na s b B t T t' :
  annotation_skeleton (tLetIn na s b B t T) = annotation_skeleton t' ->
  ∑ na' s' b' B' t'' T', (t' = tLetIn na' s' b' B' t'' T') ×
    (annotation_skeleton b = annotation_skeleton b') × (annotation_skeleton t = annotation_skeleton t'').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as en eb eB et.
  do 6 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_const_inv c u t' :
  annotation_skeleton (tConst c u) = annotation_skeleton t' -> t' = tConst c u.
Proof. intros e. destruct t'; cbn in e; try discriminate. now injection e as -> ->. Qed.

Lemma skeleton_construct_inv ind k u args t' :
  annotation_skeleton (tConstruct ind k u args) = annotation_skeleton t' ->
  ∑ args', (t' = tConstruct ind k u args') ×
    (map annotation_skeleton args = map annotation_skeleton args').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as -> -> -> eargs.
  eexists. split; [reflexivity|exact eargs].
Qed.

Lemma skeleton_case_inv ci p c brs t' :
  annotation_skeleton (tCase ci p c brs) = annotation_skeleton t' ->
  ∑ p' c' brs', (t' = tCase ci p' c' brs') ×
    (skeleton_predicate p = skeleton_predicate p') ×
    (annotation_skeleton c = annotation_skeleton c') ×
    (map skeleton_branch brs = map skeleton_branch brs').
Proof.
  intros e. destruct t' as [| | | | | | | | | | |ci2 p2 c2 brs2| | | |]; cbn in e; try discriminate.
  change (tCase ci (skeleton_predicate p) (annotation_skeleton c) (map skeleton_branch brs) =
    tCase ci2 (skeleton_predicate p2) (annotation_skeleton c2) (map skeleton_branch brs2)) in e.
  assert (eci : ci = ci2) by congruence. subst ci2.
  do 3 eexists. split; [reflexivity|]. repeat split; congruence.
Qed.

Lemma skeleton_proj_inv p u pars s c t' :
  annotation_skeleton (tProj p u pars s c) = annotation_skeleton t' ->
  ∑ u' pars' s' c', (t' = tProj p u' pars' s' c') ×
    (annotation_skeleton c = annotation_skeleton c').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as -> ec.
  do 4 eexists. repeat split; eassumption.
Qed.

Lemma skeleton_fix_inv mfix idx t' :
  annotation_skeleton (tFix mfix idx) = annotation_skeleton t' ->
  ∑ mfix', (t' = tFix mfix' idx) × (map skeleton_def mfix = map skeleton_def mfix').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as em ->.
  eexists. split; [reflexivity|exact em].
Qed.

Lemma skeleton_cofix_inv mfix idx t' :
  annotation_skeleton (tCoFix mfix idx) = annotation_skeleton t' ->
  ∑ mfix', (t' = tCoFix mfix' idx) × (map skeleton_def mfix = map skeleton_def mfix').
Proof.
  intros e. destruct t'; cbn in e; try discriminate. injection e as em ->.
  eexists. split; [reflexivity|exact em].
Qed.

Lemma skeleton_spine_inv f args t' :
  isApp f = false ->
  annotation_skeleton (mkApps f args) = annotation_skeleton t' ->
  ∑ f' args', (t' = mkApps f' args') ×
    (annotation_skeleton f = annotation_skeleton f') ×
    (map skeleton_annot args = map skeleton_annot args').
Proof.
  intros nonapp e. rw skeleton_mkApps in e.
  destruct (skeleton_spine t' (annotation_skeleton f) (map skeleton_annot args) (eq_sym e))
    as [f' [args' [shape [head spine]]]]; [now rw skeleton_isApp|].
  exists f', args'. repeat split; [exact shape|symmetry; exact head|symmetry; exact spine].
Qed.

Lemma skeleton_annot_args args args' :
  map skeleton_annot args = map skeleton_annot args' ->
  map annotation_skeleton (map aa_arg args) = map annotation_skeleton (map aa_arg args').
Proof.
  intros e. pose proof (f_equal (map aa_arg) e) as e'. rw !map_map in e'. rw !map_map. exact e'.
Qed.

Lemma map_split_cons {A B} (f : A -> B) pre a suffix l :
  map f (pre ++ a :: suffix) = map f l ->
  ∑ pre' a' suffix', (l = pre' ++ a' :: suffix') × (map f pre = map f pre') ×
    (f a = f a') × (map f suffix = map f suffix').
Proof.
  induction pre in l |- *; destruct l as [|x l]; cbn; intros e; try discriminate;
    injection e as e1 e2.
  - exists [], x, l. repeat split; assumption.
  - destruct (IHpre l e2) as [pre' [a' [suffix' [-> [ep [ea es]]]]]].
    exists (x :: pre'), a', suffix'. repeat split; first [reflexivity|assumption|cbn; congruence].
Qed.

(** ** Simulation *)

Section Simulation.
Context {cf : checker_flags} (Σ : global_env_ext).

Theorem skeleton_step_simulation Γ Γ' t u :
  positivity_step Σ Γ t u ->
  forall t', annotation_skeleton t = annotation_skeleton t' ->
  ∑ u', positivity_step Σ Γ' t' u' × (annotation_skeleton u = annotation_skeleton u').
Proof.
  induction 1 as [na sA sB A B na' sA' sB' A' B' b a
    |na sB b B t T
    |c decl body u lookup has_body bodyclosed
    |ci k u args p brs br mdecl idecl cdecl lookup relevant ctor branch count params closed binders
    |p u pars s mfix idx args narg fn unfold
    |p u pars s args u' arg found
    |mfix idx args narg fn fixrel unfold constructor
    |mfix idx pre a suffix a' narg fn fixrel unfold count step IH
    |na sA sB A B f f' a notfix step IH
    |ci p c c' brs mdecl idecl lookup relevant step IH
    |p u pars s c c' step IH]; intros t' same.
  - destruct (skeleton_app_inv _ _ _ _ _ _ _ _ same) as [n [s1 [s2 [D [C [f2 [a2 [-> [ef ea]]]]]]]]].
    destruct (skeleton_lambda_inv _ _ _ _ _ _ _ ef) as [m [r1 [r2 [D' [C' [b2 [-> eb]]]]]]].
    exists (b2 {0 := a2}). split; [apply pos_beta|].
    unfold subst1. rw !annotation_skeleton_subst. cbn. now rw ea eb.
  - destruct (skeleton_letin_inv _ _ _ _ _ _ _ same) as [n [s1 [b2 [B2 [t2 [T2 [-> [eb et]]]]]]]].
    exists (t2 {0 := b2}). split; [apply pos_zeta|].
    unfold subst1. rw !annotation_skeleton_subst. cbn. now rw eb et.
  - rw (skeleton_const_inv _ _ _ same). exists body@[u]. split; [|reflexivity].
    eapply pos_delta; eassumption.
  - destruct (skeleton_case_inv _ _ _ _ _ same) as [p2 [c2 [brs2 [-> [ep [ec ebrs]]]]]].
    destruct (skeleton_construct_inv _ _ _ _ _ ec) as [args2 [-> eargs]].
    assert (found2 : ∑ br2, (nth_error brs2 k = Some br2) × (skeleton_branch br = skeleton_branch br2)).
    { assert (mapped : nth_error (map skeleton_branch brs2) k = Some (skeleton_branch br))
        by (rw -ebrs nth_error_map branch; reflexivity).
      rw nth_error_map in mapped.
      destruct (nth_error brs2 k) as [br2|]; cbn in mapped; [|discriminate].
      exists br2. split; [reflexivity|congruence]. }
    destruct found2 as [br2 [branch2 ebr]].
    assert (eparams : map annotation_skeleton p.(pparams) = map annotation_skeleton p2.(pparams))
      by exact (f_equal pparams ep).
    assert (einst : p.(puinst) = p2.(puinst)) by exact (f_equal puinst ep).
    exists (positivity_iota_red ci.(ci_ind) mdecl cdecl ci.(ci_npar) p2 args2 br2). split.
    + eapply pos_iota; try eassumption.
      * rw -count. rw -(length_map annotation_skeleton args) eargs length_map. reflexivity.
      * rw -params. rw -(length_map annotation_skeleton p.(pparams)) eparams length_map.
        reflexivity.
      * rw -binders. pose proof (f_equal (fun b => #|b.(bcontext)|) ebr) as e.
        cbn in e. unfold erased_context in e. rw !length_map in e. symmetry. exact e.
    + rw !skeleton_iota einst eparams eargs. f_equal. f_equal.
      exact (f_equal bbody ebr).
  - destruct (skeleton_proj_inv _ _ _ _ _ _ same) as [u2 [pars2 [s2 [c2 [-> ec]]]]].
    destruct (skeleton_spine_inv (tCoFix mfix idx) _ _ eq_refl ec) as [f2 [args2 [-> [ef eargs]]]].
    destruct (skeleton_cofix_inv _ _ _ ef) as [mfix2 [-> emfix]].
    destruct (skeleton_unfold_cofix _ _ _ _ _ emfix unfold) as [fn2 [unfold2 efn]].
    exists (tProj p u2 pars2 s2 (mkApps fn2 args2)). split; [eapply pos_cofix_proj; exact unfold2|].
    cbn. rw !skeleton_mkApps efn eargs. reflexivity.
  - destruct (skeleton_proj_inv _ _ _ _ _ _ same) as [u2 [pars2 [s2 [c2 [-> ec]]]]].
    destruct (skeleton_construct_inv _ _ _ _ _ ec) as [args2 [-> eargs]].
    assert (mapped : nth_error (map annotation_skeleton args2) (p.(proj_npars) + p.(proj_arg)) =
      Some (annotation_skeleton arg)) by (rw -eargs nth_error_map found; reflexivity).
    rw nth_error_map in mapped.
    destruct (nth_error args2 (p.(proj_npars) + p.(proj_arg))) as [arg2|] eqn:found2;
      cbn in mapped; [|discriminate].
    exists arg2. split; [eapply pos_proj; exact found2|congruence].
  - destruct (skeleton_spine_inv (tFix mfix idx) _ _ eq_refl same) as [f2 [args2 [-> [ef eargs]]]].
    destruct (skeleton_fix_inv _ _ _ ef) as [mfix2 [-> emfix]].
    destruct (skeleton_unfold_fix _ _ _ _ _ emfix unfold) as [fn2 [unfold2 efn]].
    exists (mkApps fn2 args2). split.
    + eapply pos_fix; [rw -(skeleton_fix_argument_relevance _ _ _ emfix); exact fixrel|exact unfold2|].
      rw -(skeleton_is_constructor _ _ _ (skeleton_annot_args _ _ eargs)). exact constructor.
    + rw !skeleton_mkApps efn eargs. reflexivity.
  - destruct (skeleton_spine_inv (tFix mfix idx) _ _ eq_refl same) as [f2 [args2 [-> [ef eargs]]]].
    destruct (skeleton_fix_inv _ _ _ ef) as [mfix2 [-> emfix]].
    destruct (skeleton_unfold_fix _ _ _ _ _ emfix unfold) as [fn2 [unfold2 efn]].
    destruct (map_split_cons _ _ _ _ _ eargs) as [pre2 [a2 [suffix2 [-> [epre [ea esuffix]]]]]].
    destruct (IH (aa_arg a2) (f_equal aa_arg ea)) as [a2' [step2 ea']].
    exists (mkApps (tFix mfix2 idx)
      (pre2 ++ mk_app_annot a2.(aa_name) a2.(aa_sdom) a2.(aa_scod) a2.(aa_dom) a2.(aa_cod) a2' :: suffix2)).
    split.
    + eapply pos_fix_arg;
        [rw -(skeleton_fix_argument_relevance _ _ _ emfix); exact fixrel|exact unfold2| |exact step2].
      rw -count. rw -(length_map skeleton_annot pre) epre length_map. reflexivity.
    + rw !skeleton_mkApps !map_app. cbn. rw epre esuffix. fold skeleton_def. rw emfix.
      unfold skeleton_annot. cbn. now rw ea'.
  - destruct (skeleton_app_inv _ _ _ _ _ _ _ _ same) as [n [s1 [s2 [D [C [f2 [a2 [-> [ef ea]]]]]]]]].
    destruct (IH f2 ef) as [f2' [step2 ef']].
    exists (tApp n s1 s2 D C f2' a2). split.
    + apply pos_step_app; [|exact step2].
      now rw -skeleton_fix_spine -ef skeleton_fix_spine.
    + cbn. now rw ef' ea.
  - destruct (skeleton_case_inv _ _ _ _ _ same) as [p2 [c2 [brs2 [-> [ep [ec ebrs]]]]]].
    destruct (IH c2 ec) as [c2' [step2 ec']].
    exists (tCase ci p2 c2' brs2). split; [eapply pos_step_case; eassumption|].
    change (tCase ci (skeleton_predicate p) (annotation_skeleton c') (map skeleton_branch brs) =
      tCase ci (skeleton_predicate p2) (annotation_skeleton c2') (map skeleton_branch brs2)).
    now rw ep ec' ebrs.
  - destruct (skeleton_proj_inv _ _ _ _ _ _ same) as [u2 [pars2 [s2 [c2 [-> ec]]]]].
    destruct (IH c2 ec) as [c2' [step2 ec']].
    exists (tProj p u2 pars2 s2 c2'). split; [now apply pos_step_proj|].
    cbn. now rw ec'.
Qed.

Corollary skeleton_reduction_simulation Γ Γ' t u :
  positivity_reduction Σ Γ t u ->
  forall t', annotation_skeleton t = annotation_skeleton t' ->
  ∑ u', positivity_reduction Σ Γ' t' u' × (annotation_skeleton u = annotation_skeleton u').
Proof.
  induction 1 as [t|t u v step red IH]; intros t' same.
  - exists t'. split; [apply pos_red_refl|exact same].
  - destruct (skeleton_step_simulation Γ Γ' t u step t' same) as [u' [step' eu]].
    destruct (IH u' eu) as [v' [red' ev]].
    exists v'. split; [eapply pos_red_step; eassumption|exact ev].
Qed.
End Simulation.

(** ** Steps create no free variable *)

Lemma closedn_fix_subst k mfix :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  forallb (closedn k) (fix_subst mfix).
Proof.
  intros cl. unfold fix_subst. generalize #|mfix| at 1 as n.
  induction n; [reflexivity|]. cbn [forallb]. rw IHn andb_true_r. exact cl.
Qed.

Lemma closedn_cofix_subst k mfix :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  forallb (closedn k) (cofix_subst mfix).
Proof.
  intros cl. unfold cofix_subst. generalize #|mfix| at 1 as n.
  induction n; [reflexivity|]. cbn [forallb]. rw IHn andb_true_r. exact cl.
Qed.

Lemma closedn_unfold_fix k mfix idx narg fn :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  unfold_fix mfix idx = Some (narg, fn) -> closedn k fn.
Proof.
  intros cl. unfold unfold_fix.
  destruct (nth_error mfix idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as _ <-.
  apply closedn_subst0; [exact (closedn_fix_subst k mfix cl)|].
  rw fix_subst_length Nat.add_comm.
  apply forallb_All in cl. eapply All_nth_error in cl; [|exact found].
  now move/andP: cl=> [_ body].
Qed.

Lemma closedn_unfold_cofix k mfix idx narg fn :
  forallb (test_def (closedn k) (closedn (#|mfix| + k))) mfix ->
  unfold_cofix mfix idx = Some (narg, fn) -> closedn k fn.
Proof.
  intros cl. unfold unfold_cofix.
  destruct (nth_error mfix idx) as [d|] eqn:found; [|discriminate]. intros e. injection e as _ <-.
  apply closedn_subst0; [exact (closedn_cofix_subst k mfix cl)|].
  rw cofix_subst_length Nat.add_comm.
  apply forallb_All in cl. eapply All_nth_error in cl; [|exact found].
  now move/andP: cl=> [_ body].
Qed.

(** The iota reduct of a closed match is closed, as long as the branch context
    read off the declaration is closed over the parameters. *)
Lemma closedn_positivity_iota_red k ind mdecl cdecl npar (p : predicate term) args br :
  forallb (closedn k) p.(pparams) -> forallb (closedn k) args ->
  closedn (#|br.(bcontext)| + k) br.(bbody) ->
  #|args| = (npar + context_assumptions cdecl.(cstr_args))%nat ->
  #|p.(pparams)| = mdecl.(ind_npars) ->
  closedn_ctx mdecl.(ind_npars) (cstr_branch_context ind mdecl cdecl) ->
  #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
  closedn k (positivity_iota_red ind mdecl cdecl npar p args br).
Proof.
  intros params_closed args_closed body_closed count params context binders.
  unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
  set (ctx := subst_context (List.rev p.(pparams)) 0
    (subst_instance p.(puinst) (cstr_branch_context ind mdecl cdecl))).
  assert (ctx_closed : closedn_ctx k ctx).
  { subst ctx. rw -(Nat.add_0_r k). apply closedn_ctx_subst.
    - rw closedn_subst_instance_context List.length_rev Nat.add_0_r params.
      eapply closedn_ctx_upwards; [exact context|lia].
    - now rw forallb_rev. }
  apply closedn_subst0.
  - rw forallb_rev. now apply forallb_skipn.
  - rw List.length_rev length_skipn count.
    replace (npar + context_assumptions (cstr_args cdecl) - npar)%nat
      with (context_assumptions ctx) by
      (subst ctx; rw context_assumptions_subst_context context_assumptions_subst_instance
        cstr_branch_context_assumptions; lia).
    unfold expand_lets.
    pose proof (closedn_expand_lets_eq k ctx 0 br.(bbody) ctx_closed) as e.
    rw !Nat.add_0_r in e. rw e.
    subst ctx. rw subst_context_length subst_instance_length cstr_branch_context_length -binders.
    now rw Nat.add_comm.
Qed.

Section Closure.
Context {cf : checker_flags} (Σ : global_env_ext).

Theorem positivity_step_closed Γ t u :
  positivity_step Σ Γ t u -> forall k, closedn k t -> closedn k u.
Proof.
  induction 1 as [na sA sB A B na' sA' sB' A' B' b a
    |na sB b B t T
    |c decl body u lookup has_body bodyclosed
    |ci k' u args p brs br mdecl idecl cdecl lookup relevant ctor branch count params closed binders
    |p u pars s mfix idx args narg fn unfold
    |p u pars s args u' arg found
    |mfix idx args narg fn fixrel unfold constructor
    |mfix idx pre a suffix a' narg fn fixrel unfold count step IH
    |na sA sB A B f f' a notfix step IH
    |ci p c c' brs mdecl idecl lookup relevant step IH
    |p u pars s c c' step IH]; intros k cl.
  - cbn in cl. rtoProp. apply closedn_subst0; cbn; [now rtoProp|now rw Nat.add_1_r].
  - cbn in cl. rtoProp. apply closedn_subst0; cbn; [now rtoProp|now rw Nat.add_1_r].
  - rw closedn_subst_instance. eapply closed_upwards; [exact bodyclosed|lia].
  - cbn in cl. move/andP: cl=> [/andP [pred scrutinee] branches].
    unfold test_predicate_k in pred. rtoProp.
    unfold test_branches_k in branches. apply forallb_All in branches.
    eapply All_nth_error in branches; [|exact branch].
    unfold test_branch_k in branches. move/andP: branches=> [_ body].
    eapply closedn_positivity_iota_red; eassumption.
  - cbn in cl |- *. move/andP: cl=> [pars_closed spine]. rw pars_closed /=.
    rw closedn_mkApps in spine |- *. move/andP: spine=> [head arguments].
    rw closedn_mkApps. apply/andP; split; [|exact arguments].
    eapply closedn_unfold_cofix; [exact head|exact unfold].
  - cbn in cl. move/andP: cl=> [_ args_closed].
    apply forallb_All in args_closed. eapply All_nth_error in args_closed; [|exact found].
    exact args_closed.
  - rw closedn_mkApps in cl. move/andP: cl=> [head arguments].
    rw closedn_mkApps. apply/andP; split; [|exact arguments].
    eapply closedn_unfold_fix; [exact head|exact unfold].
  - rw closedn_mkApps in cl. move/andP: cl=> [head arguments].
    rw forallb_app in arguments. move/andP: arguments=> [before rest].
    cbn in rest. move/andP: rest=> [annot after].
    unfold test_annot_k in annot. move/andP: annot=> [/andP [dom cod] arg].
    rw closedn_mkApps head forallb_app before /=. rw after andb_true_r.
    unfold test_annot_k. cbn. rw dom cod /=. exact (IH k arg).
  - cbn in cl |- *. rtoProp. repeat split; try assumption. now apply IH.
  - cbn in cl |- *. move/andP: cl=> [/andP [pred scrutinee] branches].
    rw pred branches andb_true_r /=. now apply IH.
  - cbn in cl |- *. move/andP: cl=> [pars_closed scrutinee]. rw pars_closed /=. now apply IH.
Qed.

Corollary positivity_reduction_closed Γ t u :
  positivity_reduction Σ Γ t u -> forall k, closedn k t -> closedn k u.
Proof.
  induction 1 as [t|t u v step red IH]; intros k cl; [exact cl|].
  apply IH. exact (positivity_step_closed Γ t u step k cl).
Qed.
End Closure.
End PCUICPositivitySkeleton.
Export PCUICPositivitySkeleton.

(** * PCUICNestedPositivitySaturationContexts *)

Set Default Goal Selector "1".
(** Saturation survives context instantiation and parameter-let expansion.
    Checked declarations supply it for constant bodies and constructor contexts,
    including when the signature has additional symbolic heads. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICWeakeningEnvTyp PCUICCompletion PCUICGuardSpecification.
Local Open Scope type_scope.
Lemma nested_telescope_saturation signature Γ s t :
 nested_head_saturated signature (it_mkProd_or_LetIn Γ s t) =
 (test_context (nested_head_saturated signature) Γ && nested_head_saturated signature t).
Proof.
 induction Γ as [|d Γ ih] in s,t |- *; [reflexivity|].
 change (nested_head_saturated signature (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s)
   (mkProd_or_LetIn d s t)) = (test_context (nested_head_saturated signature) (d::Γ) && nested_head_saturated signature t)).
 rewrite ih. destruct d as [na [b|] A u]; cbn; unfold test_decl; cbn;
 destruct (test_context (nested_head_saturated signature) Γ), (nested_head_saturated signature A), (nested_head_saturated signature t);
 try destruct (nested_head_saturated signature b); reflexivity.
Qed.
Lemma nested_extended_subst_saturated signature Γ k :
 test_context (nested_head_saturated signature) Γ -> All (nested_head_saturated signature) (extended_subst Γ k).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; intro absent; [constructor| |];
 apply andb_and in absent as [tail head];
 unfold test_decl in head; cbn in head.
 - apply andb_and in head as [body domain]. constructor; [|now apply ih].
   apply nested_head_saturated_subst; [now rewrite nested_head_saturated_lift|]. apply All_forallb. now apply ih.
 - constructor; [reflexivity|now apply ih].
Qed.

Lemma nested_fold_context_saturated signature (F : nat -> term -> term) (Γ : context) :
 (forall k t, nested_head_saturated signature t -> nested_head_saturated signature (F k t)) ->
 test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (fold_context_k F Γ).
Proof.
 intros preserves. induction Γ as [|[na [b|] A s] Γ ih]; intro absent;
 [reflexivity| |]; rewrite fold_context_k_snoc0; cbn in *;
 apply andb_and in absent as [tail head]; apply andb_and; split; try now apply ih;
 unfold test_decl, map_decl in *; cbn in *.
 - apply andb_and in head as [body typ]. apply andb_and; split; now apply preserves.
 - now apply preserves.
Qed.
Lemma nested_expand_context_saturated signature params Γ :
 test_context (nested_head_saturated signature) params -> test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (expand_lets_ctx params Γ).
Proof.
 intros parameters source. unfold expand_lets_ctx, expand_lets_k_ctx, subst_context.
 apply nested_fold_context_saturated.
 - intros k t absent. apply nested_head_saturated_subst; [exact absent|].
   apply All_forallb. now apply nested_extended_subst_saturated.
 - unfold lift_context. apply nested_fold_context_saturated; [|exact source].
   intros k t absent. now rewrite nested_head_saturated_lift.
Qed.
Lemma nested_instance_context_saturated signature u (Γ : context) :
 test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (subst_instance u Γ).
Proof.
 induction Γ as [|d Γ ih]; intro absent; [reflexivity|].
 change (is_true (test_context (nested_head_saturated signature) Γ@[u] &&
   test_decl (nested_head_saturated signature) (map_decl_su (subst_instance u) (subst_instance u) d))).
 apply andb_and in absent as [tail head]. apply andb_and; split; [exact (ih tail)|].
 destruct d as [na [b|] A s]; unfold test_decl, map_decl_su in *; cbn in *;
 now rewrite !nested_head_saturated_instance.
Qed.


Lemma nested_signature_models_universes Σ signature u :
 nested_signature_models Σ signature -> nested_signature_models (Σ.1,u) signature.
Proof. exact (fun models=>models). Qed.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature).
Lemma nested_saturated_declared_constant c d b :
 declared_constant Σ c d -> d.(cst_body)=Some b -> nested_head_saturated signature b.
Proof.
 intros declared body. pose proof (on_declared_constant wfΣ declared) as checked.
 unfold on_constant_decl in checked. rewrite body in checked. cbn in checked.
 exact (env_prop_typing typing_head_saturation (Σ.1,d.(cst_universes)) wfΣ [] b _ checked.1.1 signature models).
Qed.
Lemma nested_saturated_declared_constructor_contexts ind md body cd c :
 declared_constructor Σ (ind,c) md body cd ->
 test_context (nested_head_saturated signature) md.(ind_params) *
 test_context (nested_head_saturated signature) cd.(cstr_args).
Proof.
 intro declared.
 destruct (on_declared_constructor (wfΣ:=wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 assert (nonempty : md.(ind_bodies) <> []).
 { intro empty. pose proof at_body as found. rewrite empty in found; cbn in found; destruct (inductive_ind ind) in found; discriminate. }
 destruct checked.(on_ctype) as [_ [u [typed _]]].
 pose proof (typing_complete (Σ:=(Σ.1,md.(ind_universes))) wfΣ mind nonempty typed) as completed.
 pose proof (env_prop_typing typing_head_saturation (Σ.1,md.(ind_universes)) wfΣ [] _ _ completed signature models) as saturated.
 change (is_true (nested_head_saturated signature cd.(cstr_type))) in saturated.
 rewrite checked.(cstr_eq), !nested_telescope_saturation in saturated.
 apply andb_and in saturated as [parameters saturated].
 apply andb_and in saturated as [arguments _]. now split.
Qed.
End Checked.

(** * PCUICNestedPositivitySaturationReduction *)

Set Default Goal Selector "1".
(** Selected positivity reduction preserves full application, including under
    signatures extended with undeclared symbolic heads. Checked declarations
    supply the invariant for unfolding and declaration-derived case contexts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping PCUICGlobalEnv PCUICGuardSpecification PCUICPositivityReduction.
Local Open Scope type_scope.
Lemma nested_saturated_expand_lets signature Γ t :
 test_context (nested_head_saturated signature) Γ -> nested_head_saturated signature t ->
 nested_head_saturated signature (expand_lets Γ t).
Proof.
 intros context source. unfold expand_lets,expand_lets_k. apply nested_head_saturated_subst.
 - now rewrite nested_head_saturated_lift.
 - apply All_forallb. now apply nested_extended_subst_saturated.
Qed.
Lemma nested_saturated_subst_context signature values k Γ :
 forallb (nested_head_saturated signature) values -> test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (subst_context values k Γ).
Proof.
 intros replacements source. unfold subst_context. apply nested_fold_context_saturated; [|exact source].
 intros depth t typed. now apply nested_head_saturated_subst.
Qed.
Lemma nested_saturated_fix_subst signature defs :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 forallb (nested_head_saturated signature) (fix_subst defs).
Proof. intro valid. unfold fix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rewrite valid, IHn. Qed.
Lemma nested_saturated_cofix_subst signature defs :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 forallb (nested_head_saturated signature) (cofix_subst defs).
Proof. intro valid. unfold cofix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rewrite valid, IHn. Qed.
Lemma nested_saturated_unfold_fix signature defs idx n body :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 unfold_fix defs idx=Some(n,body) -> nested_head_saturated signature body.
Proof.
 intros valid unfolds. unfold unfold_fix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_head_saturated_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_saturated_fix_subst.
Qed.
Lemma nested_saturated_unfold_cofix signature defs idx n body :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 unfold_cofix defs idx=Some(n,body) -> nested_head_saturated signature body.
Proof.
 intros valid unfolds. unfold unfold_cofix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_head_saturated_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_saturated_cofix_subst.
Qed.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature).
Lemma nested_saturated_iota ind md idecl cd c p args br npar :
 lookup_inductive Σ ind=Some(md,idecl) -> nth_error idecl.(ind_ctors) c=Some cd ->
 forallb (nested_head_saturated signature) p.(pparams) ->
 forallb (nested_head_saturated signature) args -> nested_head_saturated signature br.(bbody) ->
 nested_head_saturated signature (positivity_iota_red ind md cd npar p args br).
Proof.
 intros lookup constructor params arguments body.
 assert (declared:declared_constructor Σ (ind,c) md idecl cd).
 { apply declared_constructor_from_gen. split; [now apply lookup_inductive_declared_gen|exact constructor]. }
 destruct (nested_saturated_declared_constructor_contexts wfΣ signature models _ _ _ _ _ declared) as [parameter_types field_types].
 unfold positivity_iota_red. apply nested_head_saturated_subst.
 - apply nested_saturated_expand_lets; [|exact body].
   unfold pre_case_branch_context_gen,inst_case_context,cstr_branch_context.
   apply nested_saturated_subst_context; [now rewrite forallb_rev|].
   apply nested_instance_context_saturated. now apply nested_expand_context_saturated.
 - rewrite forallb_rev. now apply forallb_skipn.
Qed.
Theorem nested_head_saturated_step Γ t result :
 positivity_step Σ Γ t result -> nested_head_saturated signature t -> nested_head_saturated signature result.
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md idecl cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md idecl lookup relevant step ih
 |p u pars s c c' step ih]; intro valid.
 - cbn in valid |- *. apply andb_and in valid as [lambda argument]. apply andb_and in lambda as [domain body].
   apply nested_head_saturated_subst; [exact body|]. cbn. now rewrite argument.
 - cbn in valid |- *. apply andb_and in valid as [definition body]. apply andb_and in definition as [value typ].
   apply nested_head_saturated_subst; [exact body|]. cbn. now rewrite value.
 - rewrite nested_head_saturated_instance. eapply nested_saturated_declared_constant; [exact wfΣ|exact models| |exact has_body].
   apply declared_constant_from_gen. exact lookup.
 - cbn in valid. apply andb_and in valid as [main branches].
   apply andb_and in main as [predicate scrutinee]. apply andb_and in predicate as [parameters return_type].
   apply andb_and in scrutinee as [head arguments].
   eapply nested_saturated_iota; try eassumption. exact (nth_error_all branch (forallb_All _ _ branches)).
 - cbn in valid |- *. rewrite nested_head_saturated_spine in valid |- *.
   apply andb_and in valid as [definitions arguments]. cbn in definitions.
   apply andb_and; split; [eapply nested_saturated_unfold_cofix; eassumption|exact arguments].
 - cbn in valid. apply andb_and in valid as [head arguments]. exact (nth_error_all found (forallb_All _ _ arguments)).
 - rewrite nested_head_saturated_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [eapply nested_saturated_unfold_fix; eassumption|exact arguments].
 - rewrite nested_head_saturated_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; auto.
 - cbn in valid |- *. apply andb_and in valid as [head_valid arg_valid]. apply andb_and; split; auto.
 - cbn in valid |- *. repeat (rtoProp; cbn in *; solve_all); intuition auto.
 - cbn in valid |- *. now apply ih.
Qed.
Lemma nested_head_saturated_reduction Γ t result :
 positivity_reduction Σ Γ t result -> nested_head_saturated signature t -> nested_head_saturated signature result.
Proof. induction 1; intro valid; [exact valid|]. apply IHX. eapply nested_head_saturated_step; eassumption. Qed.
End Checked.

(** * PCUICNestedPositivityRenaming *)

Set Default Goal Selector "1".
(** Permuting symbolic inductive names preserves all syntactic operations,
    including annotation caches. Names absent from computational syntax fix its
    annotation skeleton; this is the basis for fresh-marker independence. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICAnnotationSkeleton.
Local Open Scope type_scope.

Definition nested_swap_name (left right name : kername) :=
 if eqb name left then right else if eqb name right then left else name.
Lemma nested_swap_name_left left right : nested_swap_name left right left = right.
Proof. unfold nested_swap_name. now rewrite eqb_refl. Qed.
Lemma nested_swap_name_right left right : nested_swap_name left right right = left.
Proof.
 unfold nested_swap_name. destruct (eqb_spec right left) as [same|different].
 - now subst right.
 - now rewrite eqb_refl.
Qed.
Lemma nested_swap_name_fixed left right name :
 name <> left -> name <> right -> nested_swap_name left right name = name.
Proof.
 intros first second. unfold nested_swap_name.
 destruct (eqb_spec name left); [contradiction|].
 destruct (eqb_spec name right); [contradiction|reflexivity].
Qed.
Lemma nested_swap_name_involutive left right name :
 nested_swap_name left right (nested_swap_name left right name) = name.
Proof.
 unfold nested_swap_name at 2.
 destruct (eqb_spec name left) as [same|different].
 - subst name. apply nested_swap_name_right.
 - destruct (eqb_spec name right) as [same|other].
   + subst name. apply nested_swap_name_left.
   + now apply nested_swap_name_fixed.
Qed.
Lemma nested_swap_name_injective left right x y :
 nested_swap_name left right x = nested_swap_name left right y -> x=y.
Proof.
 intro same. apply (f_equal (nested_swap_name left right)) in same.
 now rewrite !nested_swap_name_involutive in same.
Qed.

Definition nested_map_inductive (f : kername -> kername) ind := mkInd (f ind.(inductive_mind)) ind.(inductive_ind).
Fixpoint nested_map_names (f : kername -> kername) (t : term) : term :=
 match t with
 | tRel n => tRel n | tVar n => tVar n
 | tEvar n args => tEvar n (map (nested_map_names f) args)
 | tSort s => tSort s
 | tProd na sa sb A B => tProd na sa sb (nested_map_names f A) (nested_map_names f B)
 | tLambda na sa sb A B t => tLambda na sa sb (nested_map_names f A) (nested_map_names f B) (nested_map_names f t)
 | tLetIn na s v A t B => tLetIn na s (nested_map_names f v) (nested_map_names f A) (nested_map_names f t) (nested_map_names f B)
 | tApp na sa sb A B t a => tApp na sa sb (nested_map_names f A) (nested_map_names f B) (nested_map_names f t) (nested_map_names f a)
 | tConst name u => tConst name u
 | tInd ind u args => tInd (nested_map_inductive f ind) u (map (nested_map_names f) args)
 | tConstruct ind k u args => tConstruct (nested_map_inductive f ind) k u (map (nested_map_names f) args)
 | tCase ci p t branches => tCase (mk_case_info (nested_map_inductive f ci.(ci_ind)) ci.(ci_npar) ci.(ci_relevance))
    {| puinst:=p.(puinst); psort:=p.(psort); pparams:=map (nested_map_names f) p.(pparams);
       pindices:=map (nested_map_names f) p.(pindices);
       pcontext:=map (map_decl (nested_map_names f)) p.(pcontext); preturn:=nested_map_names f p.(preturn) |}
    (nested_map_names f t)
    (map (fun b => {| bcontext:=map (map_decl (nested_map_names f)) b.(bcontext); bbody:=nested_map_names f b.(bbody) |}) branches)
 | tProj p u args s t => tProj (mkProjection (nested_map_inductive f p.(proj_ind)) p.(proj_npars) p.(proj_arg))
     u (map (nested_map_names f) args) s (nested_map_names f t)
 | tFix ds i => tFix (map (map_def (nested_map_names f) (nested_map_names f)) ds) i
 | tCoFix ds i => tCoFix (map (map_def (nested_map_names f) (nested_map_names f)) ds) i
 | tPrim p => tPrim (map_prim (nested_map_names f) p)
 end.

Lemma nested_map_names_context_closed f (Γ : context)
 (ready : onctx (fun t => forall k, closedn k (nested_map_names f t) = closedn k t) Γ) k :
 test_context_k closedn k (map (map_decl (nested_map_names f)) Γ) = test_context_k closedn k Γ.
Proof.
 induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn in *; [reflexivity| |];
 destruct ready as [ht hb]; cbn in ht, hb;
 unfold map_decl, test_decl; cbn; rewrite length_map;
 unfold map_decl in ih; rewrite ih, hb; [now rewrite ht|reflexivity].
Qed.

Lemma nested_map_names_closed f t k : closedn k (nested_map_names f t) = closedn k t.
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_k, test_branch_k, test_decl, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (first [apply nested_map_names_context_closed; assumption | f_equal; solve_all]).
Qed.

Lemma nested_map_names_all_occ f P t :
 all_ind_occ P (nested_map_names f t) = all_ind_occ (fun name => P (f name)) t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_k, test_branches_k, test_branch_k in *; cbn in *;
 solve_all; try easy; repeat (f_equal; solve_all).
Qed.
Lemma nested_map_names_noccur f t k n : noccur_plain k n (nested_map_names f t) = noccur_plain k n t.
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_k, test_branches_k, test_branch_k, test_decl, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.
Lemma nested_map_names_lift f t n k :
 nested_map_names f (lift n k t) = lift n k (nested_map_names f t).
Proof.
 induction t in n,k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_predicate_k, map_branch_k, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.

Lemma nested_map_names_subst f t values k :
 nested_map_names f (subst values k t) = subst (map (nested_map_names f) values) k (nested_map_names f t).
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_predicate_k, map_branch_k, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 try (repeat progress (f_equal; solve_all)).
 destruct (Nat.leb k n); cbn; [|reflexivity].
 rewrite nth_error_map. destruct (nth_error values (n-k)); cbn;
 [now rewrite nested_map_names_lift|reflexivity].
Qed.

Lemma nested_map_names_skeleton f t :
 annotation_skeleton (nested_map_names f t) = nested_map_names f (annotation_skeleton t).
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_def_su, erased_context, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.

Lemma nested_map_names_instance f t u :
 nested_map_names f (subst_instance u t) = subst_instance u (nested_map_names f t).
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch, map_decl_su, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.

Lemma nested_map_names_compose f g t :
 nested_map_names f (nested_map_names g t) = nested_map_names (fun name => f (g name)) t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, map_def, map_decl in *;
 cbn in *; autorewrite with map; repeat rewrite nested_swap_name_fresh by assumption;
 solve_all; try easy;
 repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
Qed.

Lemma nested_map_names_context_ext f g (Γ : context) :
 onctx (fun t=>nested_map_names f t = nested_map_names g t) Γ ->
 map (map_decl (nested_map_names f)) Γ = map (map_decl (nested_map_names g)) Γ.
Proof.
 intro ready. induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn; [reflexivity| |];
 destruct ready as [hb ht]; cbn in hb, ht; unfold map_decl; cbn;
 unfold map_decl in ih; now rewrite ih, ht, ?hb.
Qed.
Lemma nested_map_names_branches_ext f g branches :
 All (fun b => onctx (fun t=>nested_map_names f t = nested_map_names g t) b.(bcontext) *
   (nested_map_names f b.(bbody) = nested_map_names g b.(bbody))) branches ->
 map (fun b => {| bcontext:=map (map_decl (nested_map_names f)) b.(bcontext); bbody:=nested_map_names f b.(bbody) |}) branches =
 map (fun b => {| bcontext:=map (map_decl (nested_map_names g)) b.(bcontext); bbody:=nested_map_names g b.(bbody) |}) branches.
Proof.
 intro ready. induction ready as [|b branches [contexts body] rest ih]; cbn; [reflexivity|].
 rewrite ih, body. now rewrite (nested_map_names_context_ext f g _ contexts).
Qed.

Lemma nested_map_names_ext f g (same : forall name, f name = g name) t :
 nested_map_names f t = nested_map_names g t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, map_def in *;
 cbn in *; autorewrite with map; try rewrite !same;
 try solve [solve_all; try easy; repeat progress (f_equal; solve_all)].
 f_equal; try assumption.
 - destruct X as [params [indices [contexts body]]].
   f_equal; try solve [solve_all; try easy].
 - now apply nested_map_names_branches_ext.
Qed.

Lemma nested_map_context_pointwise_id (F : term -> term) (Γ : context) :
 onctx (fun t=>F t=t) Γ -> map_context F Γ = Γ.
Proof. intro ready. eapply map_context_id_spec; [exact ready|intros; assumption]. Qed.

Lemma nested_map_names_id t : nested_map_names (fun name=>name) t = t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, map_def, map_decl in *;
 cbn in *; autorewrite with map; repeat rewrite nested_swap_name_fresh by assumption;
 solve_all; try easy;
 repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
 all: try solve [destruct i; reflexivity | destruct ind as [[] ? ?]; reflexivity | destruct s as [[] ? ?]; reflexivity].
 all: try solve [destruct p; cbn in *; f_equal; solve_all].
 all: try solve [destruct x; cbn in *; f_equal; solve_all].
 all: match goal with h : onctx _ ?Γ |- _ =>
  pose proof (nested_map_context_pointwise_id _ Γ h) as fixed;
  unfold map_context, map_decl in fixed; rewrite fixed end.
 all: first [destruct p; cbn in *; f_equal; solve_all | destruct x; cbn in *; f_equal; solve_all].
Qed.

Lemma nested_swap_term_involutive left right t :
 nested_map_names (nested_swap_name left right)
   (nested_map_names (nested_swap_name left right) t) = t.
Proof.
 rewrite nested_map_names_compose.
 transitivity (nested_map_names (fun name=>name) t).
 - apply nested_map_names_ext. apply nested_swap_name_involutive.
 - apply nested_map_names_id.
Qed.

Lemma nested_map_name_eqb (f : kername -> kername) (injective : forall x y, f x = f y -> x=y) x y :
 eqb (f x) (f y) = eqb x y.
Proof.
 destruct (eqb_spec x y) as [same|different]; [subst y; apply eqb_refl|].
 destruct (eqb_spec (f x) (f y)) as [same|different']; [exfalso; apply different; now apply injective|reflexivity].
Qed.

Lemma nested_map_names_occurrence f (injective : forall x y, f x = f y -> x=y) kn t :
 no_ind_occ (f kn) (nested_map_names f t) = no_ind_occ kn t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, test_def, map_def in *; cbn in *;
 repeat rewrite (nested_map_name_eqb f injective);
 solve_all; try easy; repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
Qed.

Lemma nested_swap_name_fresh left right name :
 negb (eqb left name) -> negb (eqb right name) ->
 nested_swap_name left right name = name.
Proof.
 intros first second. apply nested_swap_name_fixed; intro same; subst name;
 rewrite eqb_refl in first || rewrite eqb_refl in second; discriminate.
Qed.
Lemma nested_map_names_erased_context f (Γ : context) :
 erased_context (map_context (nested_map_names f) Γ) = erased_context Γ.
Proof.
 unfold erased_context, map_context. rewrite map_map. apply map_ext.
 intros [na [body|] A s]; reflexivity.
Qed.

Lemma nested_swap_fresh_skeleton left right t :
 no_ind_occ left t -> no_ind_occ right t ->
 annotation_skeleton (nested_map_names (nested_swap_name left right) t) = annotation_skeleton t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 unfold nested_map_inductive, test_def, map_def, map_def_su, erased_context, map_decl in *;
 cbn in *; autorewrite with map; intros first second;
 repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
 repeat rewrite nested_swap_name_fresh by assumption;
 solve_all; try easy;
 repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
 all: first [destruct i; reflexivity | destruct ind as [[] ? ?]; reflexivity | destruct s as [[] ? ?]; reflexivity].
Qed.

(** * PCUICPositivityAnnotations *)

(** Positivity through reconstruction of erased annotations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICTyping PCUICUnivSubst.
Import PCUICConstructorType.
Import DepElim.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Transport.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Definition values need not be free of recursive occurrences: matching
    computational annotations is preserved when both values are substituted. *)
Theorem positive_argument_annotation_transport kn md Γ t
    (positive : positive_cstr_arg Σ kn md Γ t) :
  forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    positive_cstr_arg Σ kn md Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - apply pos_arg_closed. exact (same_annotations_block_absence kn Γ Γ' ty t' same closed i).
  - destruct t'; cbn in same; try discriminate.
    unfold same_computational_annotations in same; cbn in same.
    injection same as names instances arguments. rw -names -instances.
    apply pos_arg_concl with (idecl := idecl).
    + pose proof (counts := f_equal (@List.length term) arguments).
      rw !length_map in counts. now rw -counts.
    + eapply same_annotations_arguments; [exact arguments|exact closed|exact a].
    + exact m.
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    apply pos_arg_let. apply IHpositive.
    + apply same_annotations_subst; [cbn; now rw values|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_arg_ass.
    + exact (same_annotations_block_absence kn Γ Γ' ty t'1 types domain i).
    + apply IHpositive; [exact bodies|exact body].
  - change (positivity_reduction Σ Γ ty ty') in p.
    destruct (skeleton_reduction_simulation Σ Γ Γ' ty ty' p t' same) as [u' [red' eu]].
    eapply pos_arg_red; [exact red'|].
    apply IHpositive; [exact eu|].
    exact (positivity_reduction_closed Σ Γ' t' u' red' _ closed).
Qed.

Theorem positive_constructor_annotation_transport kn md i Γ t
    (positive : positive_cstr Σ kn md i Γ t) :
  forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    positive_cstr Σ kn md i Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names instances arguments. rw -names -instances.
    apply pos_concl. eapply same_annotations_arguments; [exact arguments|exact closed|exact a].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    apply pos_let. apply IHpositive.
    + apply same_annotations_subst; [cbn; now rw values|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_ass.
    + exact (positive_argument_annotation_transport kn md Γ ty p Γ' t'1 types domain).
    + apply IHpositive; [exact bodies|exact body].
Qed.

(** Unlike equality of declaration fields, this relation allows all hidden
    term annotations and declaration sorts to be reconstructed. *)
Definition same_annotation_fields :=
  All2 (fun d d' : context_decl =>
    (d.(decl_name) = d'.(decl_name)) *
    ((option_map annotation_skeleton d.(decl_body) = option_map annotation_skeleton d'.(decl_body)) *
     same_computational_annotations d.(decl_type) d'.(decl_type))).

Lemma same_annotation_fields_shape Δ Δ' (fields : same_annotation_fields Δ Δ') :
  same_context_definition_shape Δ Δ'.
Proof.
  eapply All2_impl; [exact fields|]. intros d d' [names [values types]].
  destruct d.(decl_body), d'.(decl_body); cbn in values |- *; easy.
Qed.

Lemma same_annotation_fields_refl Δ : same_annotation_fields Δ Δ.
Proof. apply All2_refl. intros d. repeat split; reflexivity. Qed.

Lemma same_annotation_telescope Δ Δ' (fields : same_annotation_fields Δ Δ') :
  forall s s' t t', same_computational_annotations t t' ->
    same_computational_annotations
      (it_mkProd_or_LetIn Δ s t) (it_mkProd_or_LetIn Δ' s' t').
Proof.
  induction fields as [|d d' Δ Δ' [names [values types]] fields ih]; intros s s' t t' same.
  - exact same.
  - rw !it_mkProd_or_LetIn_cons. apply ih.
    destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd'];
      cbn in names, values, types; try discriminate;
      unfold same_computational_annotations in *; cbn; rw names types same;
      [injection values as values; now rw values|reflexivity].
Qed.

Lemma same_annotation_canonical u kn i params args params' args' values values' s s'
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : map annotation_skeleton values = map annotation_skeleton values') :
  same_computational_annotations
    (cstr_canonical u kn i params args values s)
    (cstr_canonical u kn i params' args' values' s').
Proof.
  unfold cstr_canonical. apply same_annotation_telescope; [exact parameters|].
  apply same_annotation_telescope; [exact arguments|].
  unfold same_computational_annotations. cbn. rw !map_app.
  rw -(All2_length arguments)
    -(same_context_definition_shape_variables _ _ _ (same_annotation_fields_shape _ _ parameters)) indices.
  reflexivity.
Qed.

Theorem positive_canonical_annotation_transport kn source target i params args params' args'
    values values' s s'
    (universes : source.(ind_universes) = target.(ind_universes))
    (arities : All2 (fun b b' => ind_realargs b = ind_realargs b') source.(ind_bodies) target.(ind_bodies))
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : map annotation_skeleton values = map annotation_skeleton values')
    (closed : closedn 0 (cstr_canonical (abstract_ind_instance target) kn i params' args' values' s'))
    (positive : positive_cstr Σ kn source i []
      (cstr_canonical (abstract_ind_instance source) kn i params args values s)) :
  positive_cstr Σ kn target i []
    (cstr_canonical (abstract_ind_instance target) kn i params' args' values' s').
Proof.
  pose proof (transported := positive_constructor_block_transport Σ kn source target universes arities
    _ _ _ positive [] eq_refl).
  eapply positive_constructor_annotation_transport; [exact transported| |exact closed].
  assert (instance : abstract_ind_instance source = abstract_ind_instance target).
  { unfold abstract_ind_instance. now rw universes. }
  rw instance. exact (same_annotation_canonical _ _ _ _ _ _ _ _ _ _ _ parameters arguments indices).
Qed.
(** Reannotating the parameter telescope of one block. The parameters'
    values must keep their skeletons: positivity reduces, and a changed value
    can change whether a field is positive. *)
Corollary positive_canonical_parameter_reannotation kn md i params params' args indices s
    (parameters : same_annotation_fields params params')
    (target_closed : closedn 0
      (cstr_canonical (abstract_ind_instance md) kn i params' args indices s))
    (positive : positive_cstr Σ kn md i []
      (cstr_canonical (abstract_ind_instance md) kn i params args indices s)) :
  positive_cstr Σ kn md i []
    (cstr_canonical (abstract_ind_instance md) kn i params' args indices s).
Proof.
  eapply positive_canonical_annotation_transport;
    [reflexivity| |exact parameters|apply same_annotation_fields_refl|reflexivity
    |exact target_closed|exact positive].
  apply All2_refl. intros. reflexivity.
Qed.
End Transport.

(** * PCUICNestedPositivityFreshness *)

(** Well-typed terms cannot refer to an inductive name absent from the prefix. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICContextSubst PCUICCases PCUICEquality PCUICTyping PCUICGlobalEnv PCUICWeakeningEnv PCUICWeakeningEnvTyp.
Import DepElim.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma fresh_inductive_name {Σ : global_env} kn ind md id
    (fresh : fresh_global kn Σ.(declarations))
    (declared : declared_inductive Σ ind md id) :
  negb (kn == ind.(inductive_mind)).
Proof.
  apply/negP. intro same. apply eqb_eq in same.
  eapply Forall_forall in fresh; [|exact declared.p1].
  cbn in fresh. exact (fresh (eq_sym same)).
Qed.

Lemma ctx_inst_fresh_absent {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    kn Γ args Δ (fresh : fresh_global kn Σ.1.(declarations))
    (inputs : ctx_inst (Prop_conj typing
      (fun Σ Γ t T => fresh_global kn Σ.1.(declarations) -> no_ind_occ kn t) Σ) Γ args Δ) :
  forallb (no_ind_occ kn) args.
Proof.
  induction inputs as [|na s A a args Δ [typed absent] inputs ih|na s b A args Δ inputs ih];
    cbn; [reflexivity| |exact ih].
  now rw (absent fresh) ih.
Qed.

Lemma local_env_fresh_absent {Σ : global_env_ext} kn Γ
    (fresh : fresh_global kn Σ.1.(declarations))
    (local : All_local_env (fun Γ j => fresh_global kn Σ.1.(declarations) ->
      lift_wfb_term (no_ind_occ kn) j) Γ) :
  test_context (no_ind_occ kn) Γ.
Proof.
  induction local as [|Γ na s A local ih data|Γ na s b A local ih data];
    cbn; [reflexivity| |]; rw ih; specialize (data fresh); exact data.
Qed.

Lemma typing_fresh_absence {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} kn :
  env_prop (fun Σ Γ t T => fresh_global kn Σ.1.(declarations) -> no_ind_occ kn t)
    (fun Σ Γ j => fresh_global kn Σ.1.(declarations) -> lift_wfb_term (no_ind_occ kn) j)
    (fun Σ Γ => fresh_global kn Σ.1.(declarations) -> test_context (no_ind_occ kn) Γ).
Proof.
  apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros;
    unfold lift_wfb_term in *; cbn in *;
    repeat match goal with
    | h : fresh_global kn ?decls -> _, fresh : fresh_global kn ?decls |- _ =>
      specialize (h fresh)
    end; try solve [intuition auto].
  - destruct X as (term_conj & s & [typed_ty absent_ty] & conditions).
    specialize (absent_ty H). apply/andP. split; [|exact absent_ty].
    destruct j_term as [tm|]; cbn in term_conj |- *; [exact (term_conj.2 H)|reflexivity].
  - eapply local_env_fresh_absent; eassumption.
  - rtoProp. intuition auto.
  - apply/andP. split.
    + eapply fresh_inductive_name; eassumption.
    + eapply ctx_inst_fresh_absent; eassumption.
  - apply/andP. split.
    + eapply fresh_inductive_name; [eassumption|exact isdecl.p1].
    + eapply ctx_inst_fresh_absent; eassumption.
  - pose proof (arguments := ctx_inst_fresh_absent kn Γ _ _ H14 X2).
    rw forallb_app in arguments. move/andP: arguments=> [parameters indices_absent].
    assert (branches : forallb (fun br => no_ind_occ kn br.(bbody)) brs).
    { apply All_forallb. eapply All2i_All_right; [exact X4|].
      intros idx cd br [alpha [context [[typed_body absent_body] typed_result]]].
      exact (absent_body H14). }
    rw parameters H11 indices_absent branches H7 H3.
    now rw (fresh_inductive_name kn ci mdecl idecl H14 isdecl).
  - rw H1.
    now rw (fresh_inductive_name kn p.(proj_ind) mdecl idecl H5 isdecl.p1.p1).
  - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
    specialize (a0 H3); specialize (b H3); cbn in a0, b;
    move/andP: b=> [body ty]; unfold test_def; apply/andP; split; assumption.
  - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
    specialize (a0 H3); specialize (b H3); cbn in a0, b;
    move/andP: b=> [body ty]; unfold test_def; apply/andP; split; assumption.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    depelim X0. rw (hty H3) (hdef H3) !andb_true_r.
    apply All_forallb. eapply All_impl; [exact hvalue|].
    intros x absent. exact (absent H3).
Qed.

Theorem typing_subject_fresh_absent {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    kn Γ t T (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (typed : typing Σ Γ t T) : no_ind_occ kn t.
Proof.
  exact (env_prop_typing (typing_fresh_absence kn) Σ w Γ t T typed fresh).
Qed.

Theorem typing_context_fresh_absent {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    kn Γ (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (local : wf_local Σ Γ) : test_context (no_ind_occ kn) Γ.
Proof.
  exact (env_prop_wf_local (typing_fresh_absence kn) Σ w Γ local fresh).
Qed.

Theorem declared_constant_body_fresh_absent {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env}
    kn (w : wf Σ) (fresh : fresh_global kn Σ.(declarations)) c d b
    (declared : declared_constant Σ c d) (body : d.(cst_body) = Some b) :
  no_ind_occ kn b.
Proof.
  pose proof (on_declared_constant w declared) as checked.
  unfold on_constant_decl in checked. rw body in checked. cbn in checked.
  exact (typing_subject_fresh_absent (Σ := (Σ, cst_universes d)) kn [] b _ w fresh checked.1.1).
Qed.

Theorem typing_undeclared_inductive_absent {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ : global_env_ext} kn Γ t T (w : wf Σ)
 (missing : lookup_env Σ kn = None) (typed : typing Σ Γ t T) : no_ind_occ kn t.
Proof.
 eapply typing_subject_fresh_absent; [exact w| |exact typed].
 apply fresh_global_iff_lookup_global_None. exact missing.
Qed.

(** * PCUICNestedPositivitySourceTyping *)

(** Original container constructors are checked in the completed environment
    before marker abstraction. Parameter lets are eliminated by typed
    substitution, not by assuming a typing judgment for marker-containing
    fields. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICInduction PCUICLiftSubst PCUICClosed PCUICSigmaCalculus PCUICSubstitution PCUICSubslet PCUICTelescopeWf.
Import PCUICCompletion PCUICWeakeningEnvTyp.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma nested_expand_lets_typed (Δ : context) : forall Γ t T,
 typing Σ (Γ ,,, Δ) t T ->
 typing Σ (Γ ,,, smash_context [] Δ) (expand_lets Δ t) (expand_lets Δ T).
Proof.
 induction Δ using ctx_length_rev_ind; intros Γ0 t T typed.
 - now rw !expand_lets_nil.
 - rename Γ into Δ0. rename X into ih.
   destruct d as [na [b|] A s].
   + unfold expand_lets. rw !expand_lets_k_vdef smash_context_app_def.
     eapply ih; [now len|].
     rw /app_context -app_assoc in typed.
     eapply (substitution (Γ' := [vdef na s b A]) (s := [b])); [|exact typed].
     pose proof (typing_wf_local typed) as local.
     pose proof (All_local_env_app_inv local).1 as oldest.
     pose proof (All_local_env_tip oldest).2 as declaration.
     rw -{1}(subst_empty 0 b). constructor; [constructor|].
     rw !subst_empty. exact (unlift_TermTyp declaration).
   + unfold expand_lets. rw !expand_lets_k_vass smash_context_app_ass.
     rw /app_context -app_assoc in typed. rw /app_context -app_assoc.
     exact (ih Δ0 ltac:(now len) (Γ0 ,, vass na s A) t T typed).
Qed.

Lemma nested_checked_constructor_source_typed kn md body cd sorts
 (declared : declared_minductive Σ kn md)
 (bodies : md.(ind_bodies) <> [])
 (checked : on_constructor (lift_typing typing) Σ kn md 0 body body.(ind_indices) cd sorts) :
 ∑ T, typing Σ (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd) T.
Proof.
 destruct (on_ctype checked) as [_ [s [typed _]]].
 pose proof (typing_complete wfΣ declared bodies typed) as completed.
 rw checked.(cstr_eq) in completed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ completed) as [T tail].
 exists (expand_lets md.(ind_params) T).
 pose proof (nested_expand_lets_typed md.(ind_params) [] _ _ tail) as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.
End Source.

Section DeclaredSource.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Theorem nested_declared_constructor_source_typed kn md body cd c
 (declared : declared_constructor Σ (mkInd kn 0, c) md body cd) :
 ∑ T, typing (Σ.1, md.(ind_universes)) (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd) T.
Proof.
 destruct (on_declared_constructor (wfΣ := wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 eapply (nested_checked_constructor_source_typed (Σ := (Σ.1, md.(ind_universes)))
   (wfΣ := wfΣ) kn md body cd s mind); [|exact checked].
 intro empty. pose proof at_body as present. rw empty in present. discriminate.
Qed.
Theorem nested_declared_body_sources_typed kn md body
 (declared : declared_inductive Σ (mkInd kn 0) md body) :
 All (fun cd => ∑ T,
   typing (Σ.1, md.(ind_universes)) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) T) body.(ind_ctors).
Proof.
 destruct (on_declared_inductive (wfΣ := wfΣ) declared) as [formed checked].
 destruct declared as [mind at_body].
 assert (nonempty : md.(ind_bodies) <> []).
 { intro empty. pose proof at_body as present. rw empty in present. discriminate. }
 pose proof checked.(onConstructors) as constructors.
 eapply All2_All_left; [exact constructors|].
 intros cd sorts certified.
 exact (nested_checked_constructor_source_typed (Σ := (Σ.1, md.(ind_universes)))
   (wfΣ := wfΣ) kn md body cd sorts mind nonempty certified).
Qed.
Lemma nested_declared_inductive_arity kn i md body
 (declared : declared_inductive Σ (mkInd kn i) md body) :
 ind_realargs body =
   (context_assumptions md.(ind_params) + context_assumptions body.(ind_indices))%nat.
Proof.
 destruct (on_declared_inductive (wfΣ := wfΣ) declared) as [formed checked].
 unfold ind_realargs. rw (ind_arity_eq checked) !destArity_it_mkProd_or_LetIn.
 cbn [destArity]. rw smash_context_length /app_context context_assumptions_app.
 cbn. rw context_assumptions_app. cbn. lia.
Qed.
End DeclaredSource.

(** Positivity reduction reads global declarations, but not the universe
    declaration of the current checking problem. Original container parameters
    can therefore be inspected at their own abstract universes. *)
Lemma nested_positivity_step_universes {cf : checker_flags}
 (Σ : global_env) φ ψ Γ t u :
 positivity_step (Σ, φ) Γ t u -> positivity_step (Σ, ψ) Γ t u.
Proof.
 induction 1.
 - apply pos_beta.
 - apply pos_zeta.
 - eapply pos_delta; eassumption.
 - eapply pos_iota; eassumption.
 - eapply pos_cofix_proj; eassumption.
 - eapply pos_proj; eassumption.
 - eapply pos_fix; eassumption.
 - eapply pos_fix_arg; eassumption.
 - eapply pos_step_app; eassumption.
 - eapply pos_step_case; eassumption.
 - eapply pos_step_proj; eassumption.
Qed.

Lemma nested_positivity_reduction_universes {cf : checker_flags}
 (Σ : global_env) φ ψ Γ t u :
 positivity_reduction (Σ, φ) Γ t u -> positivity_reduction (Σ, ψ) Γ t u.
Proof.
 induction 1.
 - apply pos_red_refl.
 - eapply pos_red_step; [eapply nested_positivity_step_universes; exact p|exact IHX].
Qed.

(** * PCUICNestedPositivitySortedSourceTyping *)

(** Constructor sources remain sorted after removing their parameter telescope
    and expanding parameter definitions. Keep this information for local type
    inspection, including when SProp is enabled. *)
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICInduction PCUICTelescopeWf PCUICCompletion PCUICWeakeningEnvTyp.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Sorted.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}{wfΣ:wf Σ}.
Lemma nested_let_cached_body Γ na sd b B t A T:
 typing Σ Γ(tLetIn na sd b B t A)T -> typing Σ(Γ,,vdef na sd b B)t A.
Proof. intro typed. depind typed; eauto. Qed.
Lemma nested_telescope_sorted_body (Δ:context):forall Γ s B u,
 typing Σ Γ(it_mkProd_or_LetIn Δ s B)(tSort u) ->
 ∑ v,typing Σ(Γ,,,Δ)B(tSort v).
Proof.
 induction Δ using ctx_length_rev_ind;intros Γ0 s B u typed.
 - exists u. exact typed.
 - rename Γ into Δ0. rename X into ih.
   rw it_mkProd_or_LetIn_app in typed. rw /app_context -app_assoc.
   destruct d as[na[b|]A sd];cbn in typed.
   + eapply ih;[now len|]. exact(nested_let_cached_body _ _ _ _ _ _ _ _ typed).
   + eapply ih;[now len|]. exact(inversion_Prod_codom typed).
Qed.
Lemma nested_checked_constructor_source_sorted kn md body cd sorts
 (declared:declared_minductive Σ kn md)(bodies:md.(ind_bodies)<>[])
 (checked:on_constructor(lift_typing typing)Σ kn md 0 body body.(ind_indices)cd sorts):
 ∑ s,typing Σ(smash_context [] md.(ind_params))(nested_constructor_source kn md body cd)(tSort s).
Proof.
 destruct(on_ctype checked)as[_[s[typed _]]].
 pose proof(typing_complete wfΣ declared bodies typed)as completed.
 rw checked.(cstr_eq)in completed.
 destruct(nested_telescope_sorted_body md.(ind_params) _ _ _ _ completed)as[u tail].
 exists u.
 pose proof(nested_expand_lets_typed md.(ind_params)[] _ _ tail)as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.
End Sorted.

Theorem nested_declared_constructor_source_sorted
 {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}{wfΣ:wf Σ}kn md body cd c
 (declared:declared_constructor Σ(mkInd kn 0,c)md body cd):
 ∑ s,typing(Σ.1,md.(ind_universes))(smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd)(tSort s).
Proof.
 destruct(on_declared_constructor(wfΣ:=wfΣ)declared)as[[oni onb][s[selected checked]]].
 destruct declared as[[mind at_body]at_constructor].
 eapply(nested_checked_constructor_source_sorted(Σ:=(Σ.1,md.(ind_universes)))
   (wfΣ:=wfΣ)kn md body cd s mind);[|exact checked].
 intro empty. pose proof at_body as present. rw empty in present. discriminate.
Qed.

(** * Opened nonuniform parameters

    Facts about [nested_open_arguments] and [nested_open_context]: opening a
    container substitutes its uniform prefix and keeps the remaining
    parameters as variables of the opened context. *)
Lemma nested_open_arguments_length container nrec args :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 #|nested_open_arguments container nrec args| = container.(ind_npars).
Proof.
 intros prefix count. unfold nested_open_arguments.
 rw length_app !length_map length_firstn List.length_rev length_seq. lia.
Qed.

Lemma nested_open_context_length u container nrec args :
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 #|nested_open_context u container nrec args| = container.(ind_npars) - nrec.
Proof.
 intro parameters. unfold nested_open_context.
 rw subst_context_length length_map length_firstn smash_context_length. cbn. lia.
Qed.

Lemma nested_open_arguments_closed container nrec args n :
 forallb (closedn n) args ->
 forallb (closedn (container.(ind_npars) - nrec + n)) (nested_open_arguments container nrec args).
Proof.
 intro closed. unfold nested_open_arguments. rw forallb_app. apply andb_true_intro. split.
 - rw forallb_map. apply forallb_All in closed. apply (All_firstn (n:=nrec)) in closed.
   apply All_forallb. eapply All_impl; [exact closed|]. intros t closed_t.
   rw Nat.add_comm. now apply closedn_lift.
 - rw forallb_map. apply All_forallb, In_All. intros i member.
   apply in_rev, in_seq in member. cbn. apply Nat.ltb_lt. lia.
Qed.

Lemma nested_open_arguments_no_ind_occ name container nrec args :
 All (fun t => Box (no_ind_occ name t)) args ->
 All (fun t => Box (no_ind_occ name t)) (nested_open_arguments container nrec args).
Proof.
 intro absent. unfold nested_open_arguments. apply All_app_inv.
 - apply All_map. apply (All_firstn (n:=nrec)) in absent.
   eapply All_impl; [exact absent|]. intros t [h]. constructor. now rw no_ind_occ_lift.
 - apply All_map, In_All. intros i _. now constructor.
Qed.

Lemma nested_open_arguments_saturated signature container nrec args :
 forallb (nested_head_saturated signature) args ->
 forallb (nested_head_saturated signature) (nested_open_arguments container nrec args).
Proof.
 intro saturated. unfold nested_open_arguments. rw forallb_app. apply andb_true_intro. split.
 - rw forallb_map. apply forallb_All in saturated. apply (All_firstn (n:=nrec)) in saturated.
   apply All_forallb. eapply All_impl; [exact saturated|]. intros t h. now rw nested_head_saturated_lift.
 - rw forallb_map. apply All_forallb, In_All. intros i _. reflexivity.
Qed.

Lemma nested_open_arguments_annotations container nrec args args'
 (same : map annotation_skeleton (firstn nrec args) = map annotation_skeleton (firstn nrec args')) :
 map annotation_skeleton (nested_open_arguments container nrec args) =
 map annotation_skeleton (nested_open_arguments container nrec args').
Proof.
 unfold nested_open_arguments. rw !map_app. apply (f_equal2 (@app _)); [|reflexivity].
 transitivity (map (lift0 (ind_npars container - nrec)) (map annotation_skeleton (firstn nrec args))).
 - rw map_map map_map. apply map_ext => t. apply annotation_skeleton_lift.
 - rw same map_map map_map. apply map_ext => t. symmetry. apply annotation_skeleton_lift.
Qed.

Lemma all_ind_occ_lift P t n k :
  all_ind_occ P (lift n k t) = all_ind_occ P t.
Proof.
  induction t in n, k |- * using term_forall_list_ind;
    cbn in *; autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    solve_all; try easy.
  - unfold map_predicate_k, map_branch_k. cbn.
    autorewrite with map. rw IHt b. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
Qed.

(** [all_ind_occ] of a substitution instance only depends on the
    [all_ind_occ] values of the substituted terms. *)
Lemma all_ind_occ_subst_congr P σ τ k t
    (values : map (all_ind_occ P) σ = map (all_ind_occ P) τ) :
  all_ind_occ P (subst σ k t) = all_ind_occ P (subst τ k t).
Proof.
  induction t in k |- * using term_forall_list_ind;
    cbn in *; autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    solve_all; try easy.
  - destruct (Nat.leb k n); [|reflexivity].
    pose proof (f_equal (fun l => nth_error l (n - k)) values) as at_index. cbn in at_index.
    rw !nth_error_map in at_index.
    pose proof (f_equal (@List.length bool) values) as counts. rw !length_map in counts.
    destruct (nth_error σ (n - k)) as [a|] eqn:ea; destruct (nth_error τ (n - k)) as [b|] eqn:eb;
      cbn in at_index; try discriminate.
    + injection at_index as same. now rw !all_ind_occ_lift.
    + apply nth_error_None in ea, eb. rw counts. reflexivity.
  - unfold map_predicate_k, map_branch_k. cbn.
    autorewrite with map. rw IHt b. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
Qed.

(** Flags of a context extension, computed from the flags of the context
    being extended (innermost binder first). *)
Fixpoint nested_rec_flags_ext Σ (flags : list bool) (Δ : context) : list bool :=
 match Δ with
 | [] => flags
 | d :: Δ => let fs := nested_rec_flags_ext Σ flags Δ in nested_rec_flag Σ fs d :: fs
 end.

Lemma nested_rec_flags_ext_nil Σ Δ : nested_rec_flags_ext Σ [] Δ = nested_rec_flags Σ Δ.
Proof. induction Δ as [|d Δ ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

Lemma nested_rec_flags_app Σ Γ Δ :
 nested_rec_flags Σ (Γ ,,, Δ) = nested_rec_flags_ext Σ (nested_rec_flags Σ Γ) Δ.
Proof. unfold app_context. induction Δ as [|d Δ ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

Lemma nested_rec_flags_ext_length Σ flags Δ : #|nested_rec_flags_ext Σ flags Δ| = (#|Δ| + #|flags|)%nat.
Proof. induction Δ as [|d Δ ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

Lemma nested_capture_free_flags_noccur_congr flags k t t'
 (same : forall k n, noccur_plain k n t = noccur_plain k n t') :
 nested_capture_free_flags flags k t = nested_capture_free_flags flags k t'.
Proof. induction flags as [|b flags ih] in k |- *; cbn; [reflexivity|]. now rw same ih. Qed.

(** Two declarations get the same flag over the same earlier flags when
    their types (and bodies) agree on undeclared names and free variables. *)
Definition nested_decl_flag_equiv Σ (d d' : context_decl) : Prop :=
 all_ind_occ (nested_declared Σ) d.(decl_type) = all_ind_occ (nested_declared Σ) d'.(decl_type) /\
 (forall k n, noccur_plain k n d.(decl_type) = noccur_plain k n d'.(decl_type)) /\
 match d.(decl_body), d'.(decl_body) with
 | None, None => True
 | Some b, Some b' => all_ind_occ (nested_declared Σ) b = all_ind_occ (nested_declared Σ) b' /\
   (forall k n, noccur_plain k n b = noccur_plain k n b')
 | _, _ => False
 end.

Lemma nested_rec_flag_congr Σ flags d d' (same : nested_decl_flag_equiv Σ d d') :
 nested_rec_flag Σ flags d = nested_rec_flag Σ flags d'.
Proof.
 destruct same as [occ [noc body]]. unfold nested_rec_flag, nested_recursive_decl.
 rw occ (nested_capture_free_flags_noccur_congr flags 0 _ _ noc).
 destruct (decl_body d), (decl_body d'); try contradiction; [|reflexivity].
 destruct body as [bocc bnoc]. now rw bocc (nested_capture_free_flags_noccur_congr flags 0 _ _ bnoc).
Qed.

Lemma nested_rec_flags_ext_congr Σ flags Δ Δ' (same : All2 (nested_decl_flag_equiv Σ) Δ Δ') :
 nested_rec_flags_ext Σ flags Δ = nested_rec_flags_ext Σ flags Δ'.
Proof.
 induction same as [|d d' Δ Δ' here _ ih]; cbn; [reflexivity|].
 rewrite ih. f_equal. now apply nested_rec_flag_congr.
Qed.

Lemma nested_rec_flags_congr Σ Δ Δ' (same : All2 (nested_decl_flag_equiv Σ) Δ Δ') :
 nested_rec_flags Σ Δ = nested_rec_flags Σ Δ'.
Proof. rw -!nested_rec_flags_ext_nil. now apply nested_rec_flags_ext_congr. Qed.

Lemma nested_rec_flags_subst_context_annotations Σ flags σ τ k Γ
 (same : map annotation_skeleton σ = map annotation_skeleton τ) :
 nested_rec_flags_ext Σ flags (subst_context σ k Γ) = nested_rec_flags_ext Σ flags (subst_context τ k Γ).
Proof.
 apply nested_rec_flags_ext_congr.
 induction Γ as [|d Γ ih]; [constructor|]. rewrite !subst_context_snoc. constructor; [|exact ih].
 assert (h : forall t, same_computational_annotations (subst σ (#|Γ| + k)%nat t) (subst τ (#|Γ| + k)%nat t)).
 { intro t. apply same_annotations_subst; [exact same|reflexivity]. }
 destruct d as [na b A s]. destruct b as [b|]; cbn.
 all: unfold subst_decl, map_decl, nested_decl_flag_equiv; cbn.
 - split; [apply same_annotations_all_occ, h|split; [intros; apply same_annotations_noccur, h|]].
   split; [apply same_annotations_all_occ, h|intros; apply same_annotations_noccur, h].
 - split; [apply same_annotations_all_occ, h|split; [intros; apply same_annotations_noccur, h|trivial]].
Qed.

Lemma nested_open_flags_annotations Σ flags u container nrec args args'
 (same : map annotation_skeleton (firstn nrec args) = map annotation_skeleton (firstn nrec args')) :
 nested_rec_flags_ext Σ flags (nested_open_context u container nrec args) =
 nested_rec_flags_ext Σ flags (nested_open_context u container nrec args').
Proof.
 unfold nested_open_context. apply nested_rec_flags_subst_context_annotations. rw !map_rev same. reflexivity.
Qed.

(** Free variables ignore inductive names. *)
Lemma nested_map_names_subst_noccur f σ j t k n :
 noccur_plain k n (subst (map (nested_map_names f) σ) j t) = noccur_plain k n (subst σ j t).
Proof.
 set (c := fun _ : kername => (MPfile [], ""%bs)).
 rw -(nested_map_names_noccur c (subst (map (nested_map_names f) σ) j t))
   -(nested_map_names_noccur c (subst σ j t)) !nested_map_names_subst map_map.
 do 2 f_equal. apply map_ext => a. rw nested_map_names_compose. now apply nested_map_names_ext.
Qed.

Lemma nested_rec_flags_subst_context_names Σ flags f σ k Γ
 (values : forall t, all_ind_occ (nested_declared Σ) (nested_map_names f t) = all_ind_occ (nested_declared Σ) t) :
 nested_rec_flags_ext Σ flags (subst_context (map (nested_map_names f) σ) k Γ) =
 nested_rec_flags_ext Σ flags (subst_context σ k Γ).
Proof.
 apply nested_rec_flags_ext_congr.
 assert (vals : map (all_ind_occ (nested_declared Σ)) (map (nested_map_names f) σ) = map (all_ind_occ (nested_declared Σ)) σ).
 { rewrite map_map. apply map_ext => t. apply values. }
 induction Γ as [|d Γ ih]; [constructor|]. rewrite !subst_context_snoc. constructor; [|exact ih].
 destruct d as [na b A s]. destruct b as [b|]; cbn.
 all: unfold subst_decl, map_decl, nested_decl_flag_equiv; cbn.
 - split; [now apply all_ind_occ_subst_congr|split; [intros; apply nested_map_names_subst_noccur|]].
   split; [now apply all_ind_occ_subst_congr|intros; apply nested_map_names_subst_noccur].
 - split; [now apply all_ind_occ_subst_congr|split; [intros; apply nested_map_names_subst_noccur|trivial]].
Qed.

Lemma nested_open_arguments_map_names f container nrec args :
 nested_open_arguments container nrec (map (nested_map_names f) args) =
 map (nested_map_names f) (nested_open_arguments container nrec args).
Proof.
 unfold nested_open_arguments. rw map_app firstn_map !map_map. apply (f_equal2 (@app _)).
 - apply map_ext => t. symmetry. apply nested_map_names_lift.
 - apply map_ext => i. reflexivity.
Qed.

Lemma nested_open_arguments_firstn container nrec n args :
 nrec <= n ->
 nested_open_arguments container nrec (firstn n args) = nested_open_arguments container nrec args.
Proof.
 intro le. unfold nested_open_arguments. rw firstn_firstn. now replace (Nat.min nrec n) with nrec by lia.
Qed.

Lemma nested_open_context_firstn u container nrec n args :
 nrec <= n ->
 nested_open_context u container nrec (firstn n args) = nested_open_context u container nrec args.
Proof.
 intro le. unfold nested_open_context. rw firstn_firstn. now replace (Nat.min nrec n) with nrec by lia.
Qed.

Lemma nested_open_arguments_map f container nrec args
 (lifted : forall t, f (lift0 (container.(ind_npars) - nrec) t) = lift0 (container.(ind_npars) - nrec) (f t))
 (variables : forall i, f (tRel i) = tRel i) :
 map f (nested_open_arguments container nrec args) = nested_open_arguments container nrec (map f args).
Proof.
 unfold nested_open_arguments. rw map_app firstn_map !map_map. apply (f_equal2 (@app _)).
 - apply map_ext => t. apply lifted.
 - apply map_ext => i. apply variables.
Qed.

Lemma nested_idsn_seq n : PCUICSigmaCalculus.idsn n = map tRel (seq 0 n).
Proof.
 induction n as [|n ih]; [reflexivity|].
 cbn [PCUICSigmaCalculus.idsn]. rw ih seq_S map_app. reflexivity.
Qed.

Lemma nested_open_arguments_subst container nrec args x
 (bounded : nrec <= container.(ind_npars)) (enough : nrec <= #|args|)
 (closed : closedn container.(ind_npars) x) :
 subst (List.rev (nested_open_arguments container nrec args)) 0 x =
 subst (List.rev (firstn nrec args)) (container.(ind_npars) - nrec) x.
Proof.
 set (k := container.(ind_npars) - nrec).
 have len : #|firstn nrec args| = nrec by rw length_firstn; lia.
 assert (shape : List.rev (nested_open_arguments container nrec args) =
   PCUICSigmaCalculus.idsn k ++ map (lift0 k) (List.rev (firstn nrec args))).
 { unfold nested_open_arguments. fold k. rw rev_app_distr nested_idsn_seq.
   f_equal; [now rw -map_rev rev_involutive|now rw map_rev]. }
 rw !PCUICSigmaCalculus.subst_inst. eapply PCUICInstConv.inst_ext_closed; [|exact closed].
 intros i lt.
 rw PCUICSigmaCalculus.Upn_0 shape.
 rw PCUICSigmaCalculus.Upn_subst_consn_lt; [rw List.length_rev len; lia|].
 destruct (Nat.lt_ge_cases i k) as [small|large].
 - rw !PCUICSigmaCalculus.subst_consn_lt; try (rw ?length_app PCUICSigmaCalculus.idsn_length; lia).
   unfold PCUICSigmaCalculus.subst_fn.
   rw nth_error_app_lt; [rw PCUICSigmaCalculus.idsn_length; lia|].
   now rw (PCUICSigmaCalculus.idsn_lt small).
 - rw (PCUICSigmaCalculus.subst_consn_ge (l:=PCUICSigmaCalculus.idsn k)); [rw PCUICSigmaCalculus.idsn_length; lia|].
   rw PCUICSigmaCalculus.subst_consn_lt; [rw length_app PCUICSigmaCalculus.idsn_length length_map List.length_rev len; lia|].
   unfold PCUICSigmaCalculus.subst_fn, PCUICSigmaCalculus.subst_compose.
   rw nth_error_app_ge; [rw PCUICSigmaCalculus.idsn_length; lia|].
   rw PCUICSigmaCalculus.idsn_length nth_error_map.
   destruct (nth_error (List.rev (firstn nrec args)) (i - k)) as [t|] eqn:found.
   + cbn. now rw PCUICInstConv.lift0_inst.
   + apply nth_error_None in found. rw List.length_rev len in found. lia.
Qed.
