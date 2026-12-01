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
From MetaRocq.PCUIC Require Export PCUICInductiveRenaming PCUICInductiveRenamingFacts.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICCumulativitySpec PCUICSize PCUICCases PCUICPositivityReduction PCUICAnnotationSkeleton PCUICWeakeningEnvTyp PCUICCompletion PCUICGuardSpecification PCUICContextSubst PCUICEquality PCUICWeakeningEnv PCUICNestedPositivity PCUICSigmaCalculus PCUICSubstitution PCUICSubslet PCUICTelescopeWf PCUICPositivityDefault.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.PCUIC Require PCUICConstructorType.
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
 | tRel _ | tVar _ | tSort _ | tConst _ _ | tNat _ _ => true
 | tUp _ _ A => nested_head_saturated signature A
 | tStr _ _ e => nested_head_saturated signature e
 | tUpA _ _ f => nested_head_saturated signature f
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
 nested_head_saturated signature t@[u] = nested_head_saturated signature t.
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
 wf Σ -> Σ ⨾ Γ ⊢ t : T -> nested_head_saturated (nested_declared_signature Σ.1) t.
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

(** A step at an arity lift is a step of its body or the drop of a sort
    lift under it, and the reduction is a congruence there (TO_REVIEW note
    108). *)
Lemma positivity_step_upA_inv T s' f u : positivity_step Σ Γ (tUpA T s' f) u ->
  (∑ f', (u = tUpA T s' f') × positivity_step Σ Γ f f') +
  (∑ s1 s2 g, (f = tUp s1 s2 g) × (u = tUpA T s' g)).
Proof.
  intro step. remember (tUpA T s' f) as t eqn:e.
  destruct step; try discriminate e;
    try (exfalso; destruct (mkApps_nonapp _ _ _ e eq_refl) as [_ head]; discriminate head).
  all: injection e; intros; subst;
    first [left; eexists; split; [reflexivity|eassumption]
          |right; do 3 eexists; split; reflexivity].
Qed.
Lemma positivity_reduction_upA T s' f f' : positivity_reduction Σ Γ f f' ->
  positivity_reduction Σ Γ (tUpA T s' f) (tUpA T s' f').
Proof.
  induction 1 as [t|t u v step rest IH]; [apply pos_red_refl|].
  eapply pos_red_step; [apply pos_step_upA; exact step|exact IH].
Qed.

Lemma step_shape t u : positivity_step Σ Γ t u ->
  match t with
  | tLetIn _ _ _ _ _ _ | tConst _ _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _
  | tProj _ _ _ _ _ | tUpA _ _ _ => True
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
  - destruct pre as [|p0 pre]; cbn [app];
      [pose proof (mkApps_cons_isApp (tFix mfix idx) a suffix) as h
      |pose proof (mkApps_cons_isApp (tFix mfix idx) p0 (pre ++ a :: suffix)) as h];
      destruct (mkApps _ _); try exact I; discriminate h.
  - destruct pre as [|p0 pre]; cbn [app];
      [pose proof (mkApps_cons_isApp (tFix mfix idx) a suffix) as h
      |pose proof (mkApps_cons_isApp (tFix mfix idx) p0 (pre ++ a :: suffix)) as h];
      destruct (mkApps _ _); try exact I; discriminate h.
Qed.

Lemma pos_lift_value_spine t :
  match t with tLambda _ _ _ _ _ _ | tUpA _ _ _ => False | _ => True end ->
  pos_lift_value t =
  match decompose_app t with
  | (tFix mfix idx, args) =>
      match nth_error mfix idx with Some d => #|args| <=? d.(rarg) | None => false end
  | _ => false
  end.
Proof. destruct t; intro shape; try contradiction; reflexivity. Qed.

Lemma mkApps_fix_shape mfix idx args :
  match mkApps (tFix mfix idx) args with
  | tLambda _ _ _ _ _ _ | tUpA _ _ _ => False | _ => True end.
Proof.
  destruct args as [|a args]; [exact I|].
  pose proof (mkApps_cons_isApp (tFix mfix idx) a args) as h.
  destruct (mkApps _ _); try exact I; discriminate h.
Qed.

Lemma pos_lift_value_fix mfix idx args :
  pos_lift_value (mkApps (tFix mfix idx) args) =
  match nth_error mfix idx with Some d => #|args| <=? d.(rarg) | None => false end.
Proof.
  rw (pos_lift_value_spine _ (mkApps_fix_shape mfix idx args)).
  now rw decompose_app_mkApps.
Qed.

Lemma is_constructor_length n l : is_constructor n l = true -> n < #|l|.
Proof.
  unfold is_constructor. destruct (nth_error l n) eqn:e; [|discriminate].
  intros _. eapply nth_error_Some_length; eassumption.
Qed.

Lemma pos_lift_value_app_nonfix na sA sB A B f a :
  fix_spine f = false -> pos_lift_value (tApp na sA sB A B f a) = false.
Proof.
  intro nonfix. rw (pos_lift_value_spine (tApp na sA sB A B f a) I).
  rw -(fix_spine_app na sA sB A B f a) in nonfix. unfold fix_spine in nonfix.
  destruct (decompose_app (tApp na sA sB A B f a)) as [hd l]. cbn [fst] in nonfix.
  destruct hd; try reflexivity. discriminate nonfix.
Qed.

(** A value of the lazy push takes no positivity step (TO_REVIEW note 98). *)
Lemma pos_lift_value_no_step t u :
  positivity_step Σ Γ t u -> pos_lift_value t = false.
Proof.
  induction 1; try reflexivity.
  - (* pos_fix *) rw pos_lift_value_fix.
    match goal with H : unfold_fix _ _ = Some _ |- _ => unfold unfold_fix in H; revert H end.
    destruct (nth_error mfix idx) as [d|]; [|reflexivity]. intro H. injection H as <- _.
    match goal with H : is_constructor _ _ = true |- _ =>
      apply is_constructor_length in H; rw length_map in H; apply Nat.leb_gt; exact H end.
  - (* pos_fix_arg *) rw pos_lift_value_fix.
    match goal with H : unfold_fix _ _ = Some _ |- _ => unfold unfold_fix in H; revert H end.
    destruct (nth_error mfix idx) as [d|]; [|reflexivity]. intro H. injection H as <- _.
    apply Nat.leb_gt. rw length_app. cbn [length]. lia.
  - (* pos_up_fix_arg *) rw pos_lift_value_fix.
    match goal with H : unfold_fix _ _ = Some _ |- _ => unfold unfold_fix in H; revert H end.
    destruct (nth_error mfix idx) as [d|]; [|reflexivity]. intro H. injection H as <- _.
    apply Nat.leb_gt. rw length_app. cbn [length]. lia.
  - (* pos_step_app *) now apply pos_lift_value_app_nonfix.
  - (* pos_step_upA *) cbn [pos_lift_value]. assumption.
  - (* pos_upA_fix_arg *) rw pos_lift_value_fix.
    match goal with H : unfold_fix _ _ = Some _ |- _ => unfold unfold_fix in H; revert H end.
    destruct (nth_error mfix idx) as [d|]; [|reflexivity]. intro H. injection H as <- _.
    apply Nat.leb_gt. rw length_app. cbn [length]. lia.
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
  - apply pos_up_app.
  - eapply pos_up_case; eassumption.
  - apply pos_up_proj.
  - eapply pos_up_fix_arg; eassumption.
  - eapply pos_step_app; eassumption.
  - eapply pos_step_case; eassumption.
  - eapply pos_step_proj; eassumption.
  - eapply pos_step_upA; eassumption.
  - eapply pos_upA_beta; eassumption.
  - eapply pos_upA_app; eassumption.
  - eapply pos_upA_case; eassumption.
  - now apply pos_upA_proj.
  - eapply pos_upA_fix_arg; eassumption.
  - apply pos_upA_up.
  - eapply pos_upA_cofix; eassumption.
Qed.

Lemma positivity_reduction_context {cf : checker_flags} (Σ : global_env_ext) Γ Γ' t u :
  positivity_reduction Σ Γ t u -> positivity_reduction Σ Γ' t u.
Proof.
  induction 1.
  - apply pos_red_refl.
  - eapply pos_red_step; [exact (positivity_step_context Σ Γ Γ' _ _ p)|exact IHX].
Qed.

(** Whether a step is silent on the Template side: it only drops a lift at
    an elimination position (TO_REVIEW notes 61 and 101), or it pushes an
    arity lift to the root of an application (TO_REVIEW note 98). Erasure forgets lifts,
    so the two sides of such a step have the same erasure, and every other
    step is simulated by a Template step. *)
Fixpoint positivity_drop {Σ Γ t u} (step : positivity_step Σ Γ t u) : bool :=
  match step with
  | pos_up_app _ _ _ _ _ _ _ _ _ => true
  | pos_up_case _ _ _ _ _ _ _ _ _ _ => true
  | pos_up_proj _ _ _ _ _ _ _ => true
  | pos_up_fix_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | pos_fix_arg _ _ _ _ _ _ _ _ _ _ _ inner => positivity_drop inner
  | pos_step_app _ _ _ _ _ _ _ _ _ inner => positivity_drop inner
  | pos_step_case _ _ _ _ _ _ _ _ _ inner => positivity_drop inner
  | pos_step_proj _ _ _ _ _ _ inner => positivity_drop inner
  | pos_step_upA _ _ _ _ inner => positivity_drop inner
  | pos_upA_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | pos_upA_app _ _ _ _ _ _ _ _ _ _ _ => true
  | pos_upA_case _ _ _ _ _ _ _ _ _ _ _ => true
  | pos_upA_proj _ _ _ _ _ _ _ _ => true
  | pos_upA_fix_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | pos_upA_up _ _ _ _ _ => true
  | pos_upA_cofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false
  end.

(** Whether a step pushes an arity lift (TO_REVIEW note 98). On a typed term
    these are the only silent steps. *)
Fixpoint positivity_push {Σ Γ t u} (step : positivity_step Σ Γ t u) : bool :=
  match step with
  | pos_fix_arg _ _ _ _ _ _ _ _ _ _ _ inner => positivity_push inner
  | pos_step_app _ _ _ _ _ _ _ _ _ inner => positivity_push inner
  | pos_step_case _ _ _ _ _ _ _ _ _ inner => positivity_push inner
  | pos_step_proj _ _ _ _ _ _ inner => positivity_push inner
  | pos_step_upA _ _ _ _ inner => positivity_push inner
  | pos_upA_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | pos_upA_cofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false
  end.

(** The lift debt (TO_REVIEW note 98): a silent step does not make a term
    smaller, since a push moves a lift without removing it. It decreases the
    debt, which counts the lifts still to be dropped, an arity lift included
    since an untyped term can drop one (TO_REVIEW note 102), and, for each
    application, twice the arity lifts on its head path that are still to be
    pushed through it. *)
Fixpoint lift_count (t : term) : nat :=
  match t with
  | tUp _ _ A => lift_count A
  | tUpA _ _ f => S (lift_count f)
  | tApp _ _ _ _ _ f _ => lift_count f
  | _ => 0
  end.

Fixpoint lift_debt (t : term) : nat :=
  match t with
  | tUp _ _ A => S (lift_debt A)
  | tUpA _ _ f => S (lift_debt f)
  | tApp _ _ _ _ _ f a => (lift_debt f + 2 * lift_count f + lift_debt a)%nat
  | tCase _ _ c _ => lift_debt c
  | tProj _ _ _ _ c => lift_debt c
  | _ => 0
  end.

Lemma lift_count_mkApps h l : lift_count (mkApps h l) = lift_count h.
Proof.
  induction l as [|a l ih] in h |- *; [reflexivity|].
  cbn [mkApps]. rw ih. reflexivity.
Qed.

Lemma lift_debt_mkApps h l : lift_count h = 0 ->
  lift_debt (mkApps h l) = (lift_debt h + list_sum (map (fun a => lift_debt a.(aa_arg)) l))%nat.
Proof.
  induction l as [|a l ih] in h |- *; intro zero; [cbn; lia|].
  cbn [mkApps map]. rw ih; [exact zero|]. cbn. rw zero. unfold list_sum. lia.
Qed.

Theorem positivity_silent_debt {Σ Γ t u} (step : positivity_step Σ Γ t u) :
  positivity_drop step = true -> (lift_debt u < lift_debt t)%nat /\ (lift_count u <= lift_count t)%nat.
Proof.
  induction step; cbn [positivity_drop]; intro silent; try discriminate silent.
  - destruct (IHstep silent) as [debt _]. rw !lift_count_mkApps. split; [|reflexivity].
    rw !lift_debt_mkApps; try reflexivity. rw !map_app !list_sum_app. cbn. unfold list_sum. lia.
  - cbn [lift_debt lift_count]. lia.
  - cbn [lift_debt lift_count]. lia.
  - cbn [lift_debt lift_count]. lia.
  - rw !lift_count_mkApps. split; [|reflexivity].
    rw !lift_debt_mkApps; try reflexivity. rw !map_app !list_sum_app. cbn.
    match goal with H : aa_arg _ = tUp _ _ _ |- _ => rw H end. cbn [lift_debt]. unfold list_sum. lia.
  - destruct (IHstep silent). cbn [lift_debt lift_count]. lia.
  - destruct (IHstep silent). cbn [lift_debt lift_count]. lia.
  - destruct (IHstep silent). cbn [lift_debt lift_count]. lia.
  - destruct (IHstep silent). cbn [lift_debt lift_count]. lia.
  - generalize (B' {0 := a}). intro X. destruct X; cbn [up_at lift_debt lift_count]; lia.
  - cbn [lift_debt lift_count]. lia.
  - cbn [lift_debt lift_count]. lia.
  - cbn [lift_debt lift_count]. lia.
  - rw !lift_count_mkApps. split; [|reflexivity].
    rw !lift_debt_mkApps; try reflexivity. rw !map_app !list_sum_app. cbn.
    match goal with H : aa_arg _ = tUpA _ _ _ |- _ => rw H end. cbn [lift_debt]. unfold list_sum. lia.
  - cbn [lift_debt lift_count]. lia.
  - generalize (B' {0 := a}). intro X. destruct X; cbn [up_at lift_debt lift_count]; lia.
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
 nested_constructor_telescope ind t -> nested_constructor_telescope ind t@[u].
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
 - inversion shape.
 - inversion shape.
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
(** A cofixpoint spine under arity lifts, and what an elimination looks for
    under arity lifts, take no step (TO_REVIEW note 102). *)
Lemma pos_cofix_value_head t : head_cofix t = true -> pos_cofix_value t = true.
Proof.
 unfold head_cofix, head. destruct t; intro h; try discriminate h; cbn [pos_cofix_value].
 all: revert h; destruct (decompose_app _) as [hd0 rest0]; destruct hd0; intro h; exact h.
Qed.
Lemma head_cofix_inv t : head_cofix t = true -> ∑ mfix idx args, t = mkApps (tCoFix mfix idx) args.
Proof.
 unfold head_cofix, head. destruct (decompose_app t) as [hd args] eqn:dec. cbn [fst].
 destruct hd; intro h; try discriminate h. eexists _, _, _. exact (decompose_app_inv dec).
Qed.
Lemma pos_cofix_value_cases t :
 pos_cofix_value t = true ->
 (head_cofix t = true) + (∑ T s' f, (t = tUpA T s' f) × (pos_cofix_value f = true)).
Proof.
 destruct t; cbn [pos_cofix_value]; intro v;
   try (left; unfold head_cofix, head; revert v; destruct (decompose_app _) as [hd0 rest0];
        destruct hd0; intro v; exact v).
 right. eexists _, _, _. split; [reflexivity|exact v].
Qed.
Lemma pos_elim_value_cases t :
 pos_elim_value t = true ->
 (head_cofix t = true) + (∑ T s' f, (t = tUpA T s' f) × (pos_elim_value f = true)) +
 (∑ ind k u args, t = tConstruct ind k u args).
Proof.
 destruct t; cbn [pos_elim_value]; intro v;
   try (left; left; unfold head_cofix, head; revert v; destruct (decompose_app _) as [hd0 rest0];
        destruct hd0; intro v; exact v).
 - right. eexists _, _, _, _. reflexivity.
 - left. right. eexists _, _, _. split; [reflexivity|exact v].
Qed.
Lemma pos_cofix_elim_value t : pos_cofix_value t = true -> pos_elim_value t = true.
Proof.
 induction t; cbn [pos_cofix_value pos_elim_value]; intro v; first [exact v | reflexivity | auto].
Qed.
Lemma pos_cofix_value_mkApps_fix mfix idx args :
 pos_cofix_value (mkApps (tFix mfix idx) args) = false.
Proof.
 destruct (pos_cofix_value _) eqn:v; [exfalso|reflexivity].
 destruct (pos_cofix_value_cases _ v) as [hc|[T0 [r0 [f0 [shape _]]]]].
 - unfold head_cofix in hc. rw head_mkApps in hc. discriminate hc.
 - apply (f_equal head) in shape. rw head_mkApps in shape. discriminate shape.
Qed.
Lemma pos_elim_value_mkApps_fix mfix idx args :
 pos_elim_value (mkApps (tFix mfix idx) args) = false.
Proof.
 destruct (pos_elim_value _) eqn:v; [exfalso|reflexivity].
 destruct (pos_elim_value_cases _ v) as [[hc|[T0 [r0 [f0 [shape _]]]]]|[ind0 [k0 [u0 [args0 shape]]]]].
 - unfold head_cofix in hc. rw head_mkApps in hc. discriminate hc.
 - apply (f_equal head) in shape. rw head_mkApps in shape. discriminate shape.
 - apply (f_equal head) in shape. rw head_mkApps in shape. discriminate shape.
Qed.
Lemma pos_cofix_value_no_step t u :
 positivity_step Σ Γ t u -> pos_cofix_value t = false.
Proof.
 intro step. pose proof (positivity_step_head_not_cofix _ _ step) as absent.
 induction step; try apply pos_cofix_value_mkApps_fix.
 all: try (apply Bool.not_true_is_false; intro v;
   destruct (pos_cofix_value_cases _ v) as [hc|[T0 [r0 [f0 [shape _]]]]];
   [rw absent in hc; discriminate hc|discriminate shape]).
 all: first [reflexivity | cbn [pos_cofix_value];
   match goal with IH : _ -> pos_cofix_value _ = false, st : positivity_step _ _ _ _ |- _ =>
     apply IH; exact (positivity_step_head_not_cofix _ _ st) end].
Qed.
Lemma pos_elim_value_no_step t u :
 positivity_step Σ Γ t u -> pos_elim_value t = false.
Proof.
 intro step. pose proof (positivity_step_head_not_cofix _ _ step) as absent.
 induction step; try apply pos_elim_value_mkApps_fix.
 all: try (apply Bool.not_true_is_false; intro v;
   destruct (pos_elim_value_cases _ v)
     as [[hc|[T0 [r0 [f0 [shape _]]]]]|[ind0 [k0 [u0 [args0 shape]]]]];
   [rw absent in hc; discriminate hc|discriminate shape|discriminate shape]).
 all: first [reflexivity | cbn [pos_elim_value];
   match goal with IH : _ -> pos_elim_value _ = false, st : positivity_step _ _ _ _ |- _ =>
     apply IH; exact (positivity_step_head_not_cofix _ _ st) end].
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
Lemma positivity_constructor_prefix_not_up pre a suffix s s' x :
 is_constructor #|pre| (map aa_arg (pre++a::suffix))=true ->
 a.(aa_arg)=tUp s s' x -> False.
Proof.
 unfold is_constructor. rw map_app nth_error_app_ge; [now len|].
 replace (#|pre| - #|map aa_arg pre|)%nat with 0 by (len; lia). cbn.
 intros constructor shape. destruct a as [? ? ? ? ? arg]; cbn in shape; subst arg; discriminate constructor.
Qed.
Lemma positivity_constructor_prefix_not_upA pre a suffix T s' x :
 is_constructor #|pre| (map aa_arg (pre++a::suffix))=true ->
 a.(aa_arg)=tUpA T s' x -> False.
Proof.
 unfold is_constructor. rw map_app nth_error_app_ge; [now len|].
 replace (#|pre| - #|map aa_arg pre|)%nat with 0 by (len; lia). cbn.
 intros constructor shape. destruct a as [? ? ? ? ? arg]; cbn in shape; subst arg; discriminate constructor.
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
 all: try (exfalso; match goal with
   | H : positivity_step _ _ (tUpA _ _ _) _, V : pos_lift_value _ = true |- _ =>
     let nv := fresh "nv" in
     pose proof (@pos_lift_value_no_step Σ Γ _ _ H) as nv; cbn [pos_lift_value] in nv; congruence end).
 all: try (now f_equal; congruence).
 all: try (now f_equal; eauto).
 all: try (now cofix_spine_inj; f_equal; congruence).
 all: try (exfalso; match goal with
   | H : positivity_step _ _ (tUpA _ _ _) _ |- _ =>
     let nl := fresh "nl" in let nc := fresh "nc" in let ne := fresh "ne" in
     pose proof (@pos_lift_value_no_step Σ Γ _ _ H) as nl; cbn [pos_lift_value] in nl;
     pose proof (pos_cofix_value_no_step _ _ H) as nc; cbn [pos_cofix_value] in nc;
     pose proof (pos_elim_value_no_step _ _ H) as ne; cbn [pos_elim_value] in ne;
     first [congruence
           | match goal with V : _ || _ = true |- _ => rw nl in V; rw nc in V; discriminate V end]
   end).
 all: try (exfalso; match goal with
   | P : arity_pushable ?T = false, C : arity_core ?T = tProd _ _ _ _ ?B, L : arity_concl ?B = Some _ |- _ =>
     unfold arity_pushable in P; rw C in P; rw L in P; discriminate P end).
 all: apply mkApps_notApp_inj in H as [heads arguments]; [|reflexivity|reflexivity].
 all: noconf heads.
 (* Two unfoldings of the same fixpoint. *)
 all: try congruence.
 (* An unfolding against a step at the recursive argument, which is a
    constructor. *)
 all: try (exfalso; subst;
   match goal with C : is_constructor ?n (map aa_arg (?pre ++ ?a :: _)) = true |- _ =>
     let count := fresh "count" in
     assert (count : n = #|pre|) by congruence; try rw count in C;
     first [ match goal with S : positivity_step _ _ (aa_arg a) _ |- _ =>
               exact (positivity_constructor_prefix_no_step _ _ _ _ C S) end
           | match goal with E : aa_arg a = tUp _ _ _ |- _ =>
               exact (positivity_constructor_prefix_not_up _ _ _ _ _ _ C E) end
           | match goal with E : aa_arg a = tUpA _ _ _ |- _ =>
               exact (positivity_constructor_prefix_not_upA _ _ _ _ _ _ C E) end ]
   end).
 (* Two steps at the recursive argument: the spines agree. *)
 all: match goal with arguments : ?pre ++ _ :: _ = ?pre0 ++ _ :: _ |- _ =>
     let count := fresh "count" in
     assert (count : #|pre| = #|pre0|) by congruence;
     apply app_inj_length_l in arguments as [same_pre same_tail]; [|exact count];
     subst pre0; injection same_tail as same_arg same_suffix; subst end.
 all: try (match goal with
   | IH : forall v, positivity_step _ _ _ v -> _ = v, O : positivity_step _ _ (aa_arg _) _ |- _ =>
     now rw (IH _ O) end).
 all: try (exfalso; match goal with
   | E : aa_arg ?a = _, S : positivity_step _ _ (aa_arg ?a) _ |- _ =>
     rw E in S;
     first [positivity_absurd
           | let ne := fresh "ne" in
             pose proof (pos_elim_value_no_step _ _ S) as ne; cbn [pos_elim_value] in ne; congruence]
   end).
 all: match goal with E : aa_arg ?a = _, E' : aa_arg ?a = _ |- _ =>
     rw E in E'; first [discriminate E' | noconf E'; reflexivity] end.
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
  (arities : All2 (fun b b' => Box (ind_realargs b = ind_realargs b'))
    source.(ind_bodies) target.(ind_bodies)).

Lemma positive_block_lookup ind body
    (declared : mdecl_at_i kn source body ind) :
  {body' | ind_realargs body = ind_realargs body' /\ mdecl_at_i kn target body' ind}.
Proof.
  destruct declared as [name lookup].
  destruct (All2_nth_error_Some _ _ arities lookup) as [body' [found [counts]]].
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
  - apply pos_arg_up. now apply IHpositive.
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

    Positivity reduction reads no cache, but it does read lifts: a lift
    never steps, so a lift at the head of a spine blocks the step that the
    same spine without it takes. Equality of skeletons, which erases lifts,
    is therefore not preserved by steps, and the simulation goes through the
    directed [lift_erasure t t'], where [t'] is [t] with some lifts removed:
    [lift_erasure_step_simulation] matches each step of [t] by a step of
    [t'], to reducts that are again related. A step also never creates a free variable
    ([positivity_step_closed]), because the declarations it reads are asked
    to be closed. Together these transport positivity across reconstructed
    annotations, reduction included. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICCumulativitySpec PCUICClosed PCUICCases PCUICPositivityReduction.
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
  all: unfold erased_context; rw !length_map;
    repeat match goal with |- (_ && _) = (_ && _) => f_equal end.
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; cbn; intros ? ih;
    unfold erased_context; rw !length_map; now apply ih].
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
        (skeleton_context (cstr_branch_context ind mdecl cdecl)@[p.(puinst)]))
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

(** ** Lift erasure *)

(** The stored arity of an arity lift is an annotation: [no_ind_occ] does not
    look into it, so a renaming of fresh names changes it freely. What the
    positivity reduction reads from it is its signature, up to sort lifts
    ([arity_core], TO_REVIEW note 103): how many products it has, and what
    ends them, a sort, a variable or anything else. The push of the lift
    ([pos_upA_beta]) fires at a product signature ending at a sort, the drop
    ([pos_upA_app]) at any other. [arity_shape T T'] says that the two
    stored arities have the same signature; a variable is kept so that the
    relation is stable under substitution, and sort lifts are read through
    so that it contains lift erasure (TO_REVIEW notes 100 and 103). *)
Inductive arity_sig_t : Type :=
| sg_sort
| sg_prod (sg : arity_sig_t)
| sg_rel (k : nat)
| sg_other.

Fixpoint arity_sig (T : term) : arity_sig_t :=
  match T with
  | tUp _ _ X => arity_sig X
  | tSort _ => sg_sort
  | tProd _ _ _ _ B => sg_prod (arity_sig B)
  | tRel k => sg_rel k
  | _ => sg_other
  end.

Definition arity_shape (T T' : term) : Prop := arity_sig T = arity_sig T'.

Lemma arity_shape_refl T : arity_shape T T.
Proof. reflexivity. Qed.

Lemma arity_shape_sym T U : arity_shape T U -> arity_shape U T.
Proof. unfold arity_shape. congruence. Qed.

Lemma arity_shape_trans T U V : arity_shape T U -> arity_shape U V -> arity_shape T V.
Proof. unfold arity_shape. congruence. Qed.

(** Lifting and substitution act on a signature at its variable. *)
Fixpoint sig_inst (ρ : nat -> nat -> arity_sig_t) (m : nat) (sg : arity_sig_t) : arity_sig_t :=
  match sg with
  | sg_rel k => ρ m k
  | sg_prod sg => sg_prod (sig_inst ρ (S m) sg)
  | sg_sort => sg_sort
  | sg_other => sg_other
  end.

Lemma sig_inst_ext ρ ρ' m sg :
  (forall m k, ρ m k = ρ' m k) -> sig_inst ρ m sg = sig_inst ρ' m sg.
Proof.
  intro h. induction sg in m |- *; cbn [sig_inst]; first [reflexivity|apply h|f_equal; apply IHsg].
Qed.

Definition lift_sig (n : nat) : nat -> nat -> arity_sig_t :=
  fun m k => arity_sig (lift n m (tRel k)).

Definition subst_sig (σ : list term) : nat -> nat -> arity_sig_t :=
  fun m k => arity_sig (subst σ m (tRel k)).

Lemma arity_sig_lift n m T :
  arity_sig (lift n m T) = sig_inst (lift_sig n) m (arity_sig T).
Proof.
  induction T in m |- *; try reflexivity; cbn [lift arity_sig sig_inst];
    first [f_equal; apply IHT2 | apply IHT].
Qed.

Lemma arity_sig_subst σ m T :
  arity_sig (subst σ m T) = sig_inst (subst_sig σ) m (arity_sig T).
Proof.
  induction T in m |- *; try reflexivity; cbn [subst arity_sig sig_inst];
    first [f_equal; apply IHT2 | apply IHT].
Qed.

Lemma arity_shape_lift n m T T' : arity_shape T T' -> arity_shape (lift n m T) (lift n m T').
Proof.
  unfold arity_shape. intro h.
  rw (arity_sig_lift n m T). rw (arity_sig_lift n m T'). now rw h.
Qed.

(** The signature is that of the core, and it decides what the reduction
    reads: whether the core is a product, and whether it ends at a sort. *)
Fixpoint sig_arity (sg : arity_sig_t) : bool :=
  match sg with
  | sg_sort => true
  | sg_prod sg => sig_arity sg
  | _ => false
  end.

Definition sig_pushable (sg : arity_sig_t) : bool :=
  match sg with sg_prod sg => sig_arity sg | _ => false end.

Lemma arity_sig_core T : arity_sig (arity_core T) = arity_sig T.
Proof. induction T; cbn [arity_core arity_sig]; try reflexivity; congruence. Qed.

Lemma arity_core_idem T : arity_core (arity_core T) = arity_core T.
Proof. induction T; cbn [arity_core]; try reflexivity; congruence. Qed.

Lemma arity_concl_core_sig T :
  match arity_concl (arity_core T) with Some _ => true | None => false end =
  sig_arity (arity_sig T).
Proof.
  induction T; cbn [arity_core arity_concl arity_sig sig_arity]; try reflexivity; assumption.
Qed.

Lemma arity_pushable_sig T : arity_pushable T = sig_pushable (arity_sig T).
Proof.
  unfold arity_pushable.
  induction T; cbn [arity_core arity_sig sig_pushable]; try reflexivity;
    first [apply arity_concl_core_sig | exact IHT].
Qed.

Lemma arity_shape_pushable T T' : arity_shape T T' -> arity_pushable T = arity_pushable T'.
Proof.
  unfold arity_shape. intro h.
  rw (arity_pushable_sig T). rw (arity_pushable_sig T'). now rw h.
Qed.

Lemma arity_sig_prod_core T sg :
  arity_sig T = sg_prod sg ->
  ∑ na sA sB A B,
    (arity_core T = tProd na sA sB A B) × ((arity_sig B = sg) × (arity_core B = B)).
Proof.
  induction T; cbn [arity_sig arity_core]; intro h; try discriminate h; try exact (IHT h).
  injection h as h. eexists _, _, _, _, _. split; [reflexivity|].
  split; [rw arity_sig_core; exact h|apply arity_core_idem].
Qed.

Lemma arity_core_prod_sig T na sA sB A B :
  arity_core T = tProd na sA sB A B ->
  (arity_sig T = sg_prod (arity_sig B)) × (arity_core B = B).
Proof.
  intro h. split.
  - rw -(arity_sig_core T). rw h. reflexivity.
  - pose proof (arity_core_idem T) as i. rw h in i. cbn [arity_core] in i.
    injection i as i. exact i.
Qed.

(** Two arities of the same signature are pushed alike. *)
Lemma arity_shape_prod T T1 na sA sB A B s :
  arity_shape T T1 -> arity_core T = tProd na sA sB A B -> arity_concl B = Some s ->
  ∑ na1 sA1 sB1 A1 B1 s1,
    (arity_core T1 = tProd na1 sA1 sB1 A1 B1) × ((arity_concl B1 = Some s1) × arity_shape B B1).
Proof.
  intros h core concl.
  destruct (arity_core_prod_sig _ _ _ _ _ _ core) as [sg coreB].
  unfold arity_shape in h. rw sg in h. symmetry in h.
  destruct (arity_sig_prod_core _ _ h) as [na1 [sA1 [sB1 [A1 [B1 [core1 [sg1 coreB1]]]]]]].
  pose proof (arity_concl_core_sig B) as c. rw coreB in c. rw concl in c.
  pose proof (arity_concl_core_sig B1) as c1. rw coreB1 in c1. rw sg1 in c1. rw -c in c1.
  destruct (arity_concl B1) as [s1|] eqn:concl1; [|discriminate c1].
  exists na1, sA1, sB1, A1, B1, s1. split; [exact core1|]. split; [exact concl1|].
  unfold arity_shape. now symmetry.
Qed.

#[local] Hint Resolve arity_shape_refl arity_shape_lift arity_shape_trans : core.

(** [lift_erasure t t'] says that [t'] is [t] with some of its lifts
    removed ([le_drop]) or kept ([le_up]), every cache the skeleton forgets
    being free. It implies equality of skeletons, and unlike that equality it
    is directed: a step of the side with more lifts is matched by a step of
    the side with fewer ([lift_erasure_step_simulation]), since a lift never
    steps and is never at the head of a stepping spine. *)
Inductive lift_erasure : term -> term -> Type :=
| le_drop s s' A A' : lift_erasure A A' -> lift_erasure (tUp s s' A) A'
| le_up s s' r r' A A' : lift_erasure A A' -> lift_erasure (tUp s s' A) (tUp r r' A')
| le_rel n : lift_erasure (tRel n) (tRel n)
| le_var x : lift_erasure (tVar x) (tVar x)
| le_evar n args args' :
    All2 lift_erasure args args' -> lift_erasure (tEvar n args) (tEvar n args')
| le_sort s : lift_erasure (tSort s) (tSort s)
| le_prod na sA sB A B sA' sB' A' B' :
    lift_erasure A A' -> lift_erasure B B' ->
    lift_erasure (tProd na sA sB A B) (tProd na sA' sB' A' B')
| le_lambda na sA sB A B b sA' sB' A' B' b' :
    lift_erasure A A' -> lift_erasure b b' ->
    lift_erasure (tLambda na sA sB A B b) (tLambda na sA' sB' A' B' b')
| le_letin na s b A t T s' b' A' t' T' :
    lift_erasure b b' -> lift_erasure A A' -> lift_erasure t t' ->
    lift_erasure (tLetIn na s b A t T) (tLetIn na s' b' A' t' T')
| le_app na sA sB A B f a na' sA' sB' A' B' f' a' :
    lift_erasure f f' -> lift_erasure a a' ->
    lift_erasure (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a')
| le_const c u : lift_erasure (tConst c u) (tConst c u)
| le_ind ind u args args' :
    All2 lift_erasure args args' -> lift_erasure (tInd ind u args) (tInd ind u args')
| le_construct ind k u args args' :
    All2 lift_erasure args args' ->
    lift_erasure (tConstruct ind k u args) (tConstruct ind k u args')
| le_case ci p p' c c' brs brs' :
    p.(puinst) = p'.(puinst) ->
    All2 lift_erasure p.(pparams) p'.(pparams) ->
    All2 lift_erasure p.(pindices) p'.(pindices) ->
    erased_context p.(pcontext) = erased_context p'.(pcontext) ->
    lift_erasure p.(preturn) p'.(preturn) ->
    lift_erasure c c' ->
    All2 (fun b b' : branch term => (erased_context b.(bcontext) = erased_context b'.(bcontext)) ×
      lift_erasure b.(bbody) b'.(bbody)) brs brs' ->
    lift_erasure (tCase ci p c brs) (tCase ci p' c' brs')
| le_proj p u pars s c u' pars' s' c' :
    lift_erasure c c' -> lift_erasure (tProj p u pars s c) (tProj p u' pars' s' c')
| le_fix mfix mfix' idx :
    All2 (fun d d' : def sort term => (d.(dname) = d'.(dname)) × (lift_erasure d.(dtype) d'.(dtype) ×
      (lift_erasure d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg))))) mfix mfix' ->
    lift_erasure (tFix mfix idx) (tFix mfix' idx)
| le_cofix mfix mfix' idx :
    All2 (fun d d' : def sort term => (d.(dname) = d'.(dname)) × (lift_erasure d.(dtype) d'.(dtype) ×
      (lift_erasure d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg))))) mfix mfix' ->
    lift_erasure (tCoFix mfix idx) (tCoFix mfix' idx)
| le_prim p p' :
    annotation_skeleton (tPrim p) = annotation_skeleton (tPrim p') ->
    lift_erasure (tPrim p) (tPrim p')
(* An arity lift is kept on both sides; its stored arity is a cache the
   skeleton forgets (notes 87, 88), of which the push of the lift
   ([pos_upA_beta], TO_REVIEW note 98) reads the shape only, so the two
   stored arities are related by [arity_shape] (TO_REVIEW note 100). *)
| le_upA T T' s' t' f f' : arity_shape T T' -> lift_erasure f f' ->
    lift_erasure (tUpA T s' f) (tUpA T' t' f')
| le_nat ind value : lift_erasure (tNat ind value) (tNat ind value)
| le_str n p x x' : lift_erasure x x' -> lift_erasure (tStr n p x) (tStr n p x').

Definition def_erasure_with (R : term -> term -> Type) (d d' : def sort term) :=
  (d.(dname) = d'.(dname)) × (R d.(dtype) d'.(dtype) × (R d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg)))).

Definition branch_erasure_with (R : term -> term -> Type) (b b' : branch term) :=
  (erased_context b.(bcontext) = erased_context b'.(bcontext)) × R b.(bbody) b'.(bbody).

Section ErasureInduction.
Context (P : term -> term -> Type).
Hypothesis hdrop : forall s s' A A', lift_erasure A A' -> P A A' -> P (tUp s s' A) A'.
Hypothesis hup : forall s s' r r' A A', lift_erasure A A' -> P A A' -> P (tUp s s' A) (tUp r r' A').
Hypothesis hrel : forall n, P (tRel n) (tRel n).
Hypothesis hvar : forall x, P (tVar x) (tVar x).
Hypothesis hevar : forall n args args', All2 lift_erasure args args' -> All2 P args args' ->
  P (tEvar n args) (tEvar n args').
Hypothesis hsort : forall s, P (tSort s) (tSort s).
Hypothesis hprod : forall na sA sB A B sA' sB' A' B',
  lift_erasure A A' -> P A A' -> lift_erasure B B' -> P B B' ->
  P (tProd na sA sB A B) (tProd na sA' sB' A' B').
Hypothesis hlambda : forall na sA sB A B b sA' sB' A' B' b',
  lift_erasure A A' -> P A A' -> lift_erasure b b' -> P b b' ->
  P (tLambda na sA sB A B b) (tLambda na sA' sB' A' B' b').
Hypothesis hletin : forall na s b A t T s' b' A' t' T',
  lift_erasure b b' -> P b b' -> lift_erasure A A' -> P A A' -> lift_erasure t t' -> P t t' ->
  P (tLetIn na s b A t T) (tLetIn na s' b' A' t' T').
Hypothesis happ : forall na sA sB A B f a na' sA' sB' A' B' f' a',
  lift_erasure f f' -> P f f' -> lift_erasure a a' -> P a a' ->
  P (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a').
Hypothesis hconst : forall c u, P (tConst c u) (tConst c u).
Hypothesis hind : forall ind u args args', All2 lift_erasure args args' -> All2 P args args' ->
  P (tInd ind u args) (tInd ind u args').
Hypothesis hconstruct : forall ind k u args args', All2 lift_erasure args args' -> All2 P args args' ->
  P (tConstruct ind k u args) (tConstruct ind k u args').
Hypothesis hcase : forall ci p p' c c' brs brs',
  p.(puinst) = p'.(puinst) ->
  All2 lift_erasure p.(pparams) p'.(pparams) -> All2 P p.(pparams) p'.(pparams) ->
  All2 lift_erasure p.(pindices) p'.(pindices) -> All2 P p.(pindices) p'.(pindices) ->
  erased_context p.(pcontext) = erased_context p'.(pcontext) ->
  lift_erasure p.(preturn) p'.(preturn) -> P p.(preturn) p'.(preturn) ->
  lift_erasure c c' -> P c c' ->
  All2 (branch_erasure_with lift_erasure) brs brs' -> All2 (branch_erasure_with P) brs brs' ->
  P (tCase ci p c brs) (tCase ci p' c' brs').
Hypothesis hproj : forall p u pars s c u' pars' s' c', lift_erasure c c' -> P c c' ->
  P (tProj p u pars s c) (tProj p u' pars' s' c').
Hypothesis hfix : forall mfix mfix' idx,
  All2 (def_erasure_with lift_erasure) mfix mfix' -> All2 (def_erasure_with P) mfix mfix' ->
  P (tFix mfix idx) (tFix mfix' idx).
Hypothesis hcofix : forall mfix mfix' idx,
  All2 (def_erasure_with lift_erasure) mfix mfix' -> All2 (def_erasure_with P) mfix mfix' ->
  P (tCoFix mfix idx) (tCoFix mfix' idx).
Hypothesis hprim : forall p p', annotation_skeleton (tPrim p) = annotation_skeleton (tPrim p') ->
  P (tPrim p) (tPrim p').
Hypothesis hupA : forall T T' s' t' f f', arity_shape T T' -> lift_erasure f f' -> P f f' ->
  P (tUpA T s' f) (tUpA T' t' f').
Hypothesis hnat : forall ind value, P (tNat ind value) (tNat ind value).
Hypothesis hstr : forall n p e e', lift_erasure e e' -> P e e' -> P (tStr n p e) (tStr n p e').

Fixpoint lift_erasure_rect' t t' (e : lift_erasure t t') {struct e} : P t t' :=
  let fix terms l l' (a : All2 lift_erasure l l') {struct a} : All2 P l l' :=
    match a in All2 _ l l' return All2 P l l' with
    | All2_nil => All2_nil
    | All2_cons _ _ _ _ h r => All2_cons (lift_erasure_rect' _ _ h) (terms _ _ r)
    end in
  let fix defs l l' (a : All2 (def_erasure_with lift_erasure) l l') {struct a} :
      All2 (def_erasure_with P) l l' :=
    match a in All2 _ l l' return All2 (def_erasure_with P) l l' with
    | All2_nil => All2_nil
    | All2_cons _ _ _ _ h r =>
      match h with
      | pair n (pair ty (pair body ra)) =>
        All2_cons (pair n (pair (lift_erasure_rect' _ _ ty) (pair (lift_erasure_rect' _ _ body) ra)))
          (defs _ _ r)
      end
    end in
  let fix branches l l' (a : All2 (branch_erasure_with lift_erasure) l l') {struct a} :
      All2 (branch_erasure_with P) l l' :=
    match a in All2 _ l l' return All2 (branch_erasure_with P) l l' with
    | All2_nil => All2_nil
    | All2_cons _ _ _ _ h r =>
      match h with
      | pair ctx body => All2_cons (pair ctx (lift_erasure_rect' _ _ body)) (branches _ _ r)
      end
    end in
  match e in lift_erasure t t' return P t t' with
  | le_drop s s' A A' h => hdrop s s' A A' h (lift_erasure_rect' _ _ h)
  | le_up s s' r r' A A' h => hup s s' r r' A A' h (lift_erasure_rect' _ _ h)
  | le_rel n => hrel n
  | le_var x => hvar x
  | le_evar n args args' h => hevar n args args' h (terms _ _ h)
  | le_sort s => hsort s
  | le_prod na sA sB A B sA' sB' A' B' hA hB =>
    hprod na sA sB A B sA' sB' A' B' hA (lift_erasure_rect' _ _ hA) hB (lift_erasure_rect' _ _ hB)
  | le_lambda na sA sB A B b sA' sB' A' B' b' hA hb =>
    hlambda na sA sB A B b sA' sB' A' B' b' hA (lift_erasure_rect' _ _ hA) hb (lift_erasure_rect' _ _ hb)
  | le_letin na s b A t T s' b' A' t' T' hb hA ht =>
    hletin na s b A t T s' b' A' t' T' hb (lift_erasure_rect' _ _ hb) hA (lift_erasure_rect' _ _ hA)
      ht (lift_erasure_rect' _ _ ht)
  | le_app na sA sB A B f a na' sA' sB' A' B' f' a' hf ha =>
    happ na sA sB A B f a na' sA' sB' A' B' f' a' hf (lift_erasure_rect' _ _ hf) ha (lift_erasure_rect' _ _ ha)
  | le_const c u => hconst c u
  | le_ind ind u args args' h => hind ind u args args' h (terms _ _ h)
  | le_construct ind k u args args' h => hconstruct ind k u args args' h (terms _ _ h)
  | le_case ci p p' c c' brs brs' hu hpars hinds hctx hret hc hbrs =>
    hcase ci p p' c c' brs brs' hu hpars (terms _ _ hpars) hinds (terms _ _ hinds) hctx hret (lift_erasure_rect' _ _ hret)
      hc (lift_erasure_rect' _ _ hc) hbrs (branches _ _ hbrs)
  | le_proj p u pars s c u' pars' s' c' h => hproj p u pars s c u' pars' s' c' h (lift_erasure_rect' _ _ h)
  | le_fix mfix mfix' idx h => hfix mfix mfix' idx h (defs _ _ h)
  | le_cofix mfix mfix' idx h => hcofix mfix mfix' idx h (defs _ _ h)
  | le_prim p p' h => hprim p p' h
  | le_upA T T' s' t' f f' hT h => hupA T T' s' t' f f' hT h (lift_erasure_rect' _ _ h)
  | le_nat ind value => hnat ind value
  | le_str n p e e' h => hstr n p e e' h (lift_erasure_rect' _ _ h)
  end.
End ErasureInduction.

Lemma All2_skeleton_map l l' :
  All2 (fun a a' => annotation_skeleton a = annotation_skeleton a') l l' ->
  map annotation_skeleton l = map annotation_skeleton l'.
Proof. induction 1; cbn; congruence. Qed.

Lemma lift_erasure_skeleton t t' :
  lift_erasure t t' -> annotation_skeleton t = annotation_skeleton t'.
Proof.
  induction 1 using lift_erasure_rect'; cbn in *; try congruence.
  all: repeat match goal with
    | h : All2 (fun t t' : term => annotation_skeleton t = annotation_skeleton t') _ _ |- _ =>
      rw (All2_skeleton_map _ _ h); clear h end; try reflexivity.
  - rw H H0 IHX1 IHX2. f_equal.
    match goal with h : All2 (branch_erasure_with _) _ _ |- _ => clear -h; induction h as [|b b' l l' [ctx body] _ ih] end;
      cbn; congruence.
  - f_equal. match goal with h : All2 (def_erasure_with _) _ _ |- _ => clear -h; induction h as [|d d' l l' [n [ty [body ra]]] _ ih] end;
      cbn; [reflexivity|].
    f_equal; [|exact ih]. unfold map_def_su. now rw n ty body ra.
  - f_equal. match goal with h : All2 (def_erasure_with _) _ _ |- _ => clear -h; induction h as [|d d' l l' [n [ty [body ra]]] _ ih] end;
      cbn; [reflexivity|].
    f_equal; [|exact ih]. unfold map_def_su. now rw n ty body ra.
Qed.

Lemma lift_erasure_refl t : lift_erasure t t.
Proof.
  induction t using term_forall_list_ind; try (constructor; auto; fail).
  - constructor. now apply All_All2_refl.
  - constructor. now apply All_All2_refl.
  - constructor. now apply All_All2_refl.
  - destruct X as [hpars [hinds [_ hret]]]. constructor; auto.
    + now apply All_All2_refl.
    + now apply All_All2_refl.
    + apply All_All2_refl. eapply All_impl; [exact X0|]. intros b [_ hb]. now split.
  - constructor. apply All_All2_refl. eapply All_impl; [exact X|].
    intros d [hty hbody]. repeat split; auto.
  - constructor. apply All_All2_refl. eapply All_impl; [exact X|].
    intros d [hty hbody]. repeat split; auto.
Qed.

Lemma All2_compose {A B C} (R : A -> B -> Type) (S : B -> C -> Type) (T : A -> C -> Type)
  l1 l2 l3 :
  (forall x y z, R x y -> S y z -> T x z) -> All2 R l1 l2 -> All2 S l2 l3 -> All2 T l1 l3.
Proof.
  intros h r. induction r as [|x y l1 l2 hr r ih] in l3 |- *; intros s;
  inversion s; subst; constructor; eauto.
Qed.

Lemma lift_erasure_trans t u v : lift_erasure t u -> lift_erasure u v -> lift_erasure t v.
Proof.
  intros e. revert v.
  induction e using lift_erasure_rect'; intros v ev.
  - apply le_drop. eauto.
  - inversion ev; subst; [apply le_drop|apply le_up]; eauto.
  - exact ev.
  - exact ev.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
  - exact ev.
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor; eauto.
  - exact ev.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
  - inversion ev; subst. constructor; try congruence; eauto.
    + eapply All2_compose; [|exact X0|eassumption]. cbn. eauto.
    + match goal with h : All2 _ (pindices p) (pindices p') |- _ =>
        match type of h with All2 (fun _ _ => forall _, _) _ _ =>
          eapply All2_compose; [|exact h|eassumption] end end. cbn. eauto.
    + match goal with h : All2 _ ?l ?l' |- All2 _ ?l _ =>
        solve [eapply All2_compose; [|exact h|eassumption];
          intros b b' b'' [c1 h1] [c2 h2]; split; [congruence|eauto]] end.
  - inversion ev; subst. constructor; eauto.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption].
    intros d d' d'' [n1 [t1 [b1 r1]]] [n2 [t2 [b2 r2]]]. repeat split; try congruence; eauto.
  - inversion ev; subst. constructor.
    eapply All2_compose; [|exact X0|eassumption].
    intros d d' d'' [n1 [t1 [b1 r1]]] [n2 [t2 [b2 r2]]]. repeat split; try congruence; eauto.
  - inversion ev; subst. constructor. congruence.
  - inversion ev; subst. apply le_upA; eauto.
  - exact ev.
  - inversion ev; subst. constructor; eauto.
Qed.

Lemma erased_context_length Γ Γ' :
  erased_context Γ = erased_context Γ' -> #|Γ| = #|Γ'|.
Proof. intros e. apply (f_equal (@length _)) in e. unfold erased_context in e. now rw !length_map in e. Qed.

Lemma lift_erasure_arity_shape T T' : lift_erasure T T' -> arity_shape T T'.
Proof.
  unfold arity_shape.
  induction 1 using lift_erasure_rect'; cbn [arity_sig];
    first [reflexivity | assumption | f_equal; assumption].
Qed.

Lemma lift_erasure_lift n m t t' :
  lift_erasure t t' -> lift_erasure (lift n m t) (lift n m t').
Proof.
  intros e. revert m.
  induction e using lift_erasure_rect'; intros m; cbn.
  all: try solve [constructor; auto].
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor; cbn; auto.
    + apply All2_map. eapply All2_impl; [exact X0|]. auto.
    + apply All2_map. eapply All2_impl; [exact X2|]. auto.
    + rw (erased_context_length _ _ H0). auto.
    + apply All2_map. eapply All2_impl; [exact X4|]. intros b b' [hctx hb]. cbn. split; [exact hctx|].
      rw (erased_context_length _ _ hctx). auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - apply le_prim.
    change (tPrim (map_prim (lift n m) p)) with (lift n m (tPrim p)).
    change (tPrim (map_prim (lift n m) p')) with (lift n m (tPrim p')).
    rw !annotation_skeleton_lift H. reflexivity.
Qed.

Lemma arity_shape_subst σ σ' m T T' :
  All2 lift_erasure σ σ' -> arity_shape T T' -> arity_shape (subst σ m T) (subst σ' m T').
Proof.
  intros hσ h. unfold arity_shape in *.
  rw (arity_sig_subst σ m T). rw (arity_sig_subst σ' m T'). rw h.
  apply sig_inst_ext. intros m0 k. unfold subst_sig. cbn.
  destruct (Nat.leb m0 k); [|reflexivity].
  destruct (nth_error σ (k - m0)) eqn:hn.
  + destruct (All2_nth_error_Some _ _ hσ hn) as [t' [hn' ht]]. rw hn'.
    refine (lift_erasure_arity_shape _ _ _). now apply lift_erasure_lift.
  + rw (All2_nth_error_None _ hσ hn). rw (All2_length hσ). reflexivity.
Qed.

Lemma lift_erasure_subst σ σ' m t t' :
  All2 lift_erasure σ σ' -> lift_erasure t t' -> lift_erasure (subst σ m t) (subst σ' m t').
Proof.
  intros hσ e. revert m.
  induction e using lift_erasure_rect'; intros m; cbn.
  all: try solve [constructor; auto using arity_shape_subst].
  - destruct (Nat.leb m n); [|constructor].
    destruct (nth_error σ (n - m)) eqn:hn.
    + destruct (All2_nth_error_Some _ _ hσ hn) as [t' [hn' ht]]. rw hn'. now apply lift_erasure_lift.
    + rw (All2_nth_error_None _ hσ hn). rw (All2_length hσ). constructor.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor. apply All2_map. eapply All2_impl; [exact X0|]. auto.
  - constructor; cbn; auto.
    + apply All2_map. eapply All2_impl; [exact X0|]. auto.
    + apply All2_map. eapply All2_impl; [exact X2|]. auto.
    + rw (erased_context_length _ _ H0). auto.
    + apply All2_map. eapply All2_impl; [exact X4|]. intros b b' [hctx hb]. cbn. split; [exact hctx|].
      rw (erased_context_length _ _ hctx). auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - constructor. apply All2_map. rw (All2_length X). eapply All2_impl; [exact X0|].
    intros d d' [n' [ty [body ra]]]. cbn. repeat split; auto.
  - apply le_prim.
    change (tPrim (map_prim (subst σ m) p)) with (subst σ m (tPrim p)).
    change (tPrim (map_prim (subst σ' m) p')) with (subst σ' m (tPrim p')).
    rw !annotation_skeleton_subst H.
    now rw (All2_skeleton_map _ _ (All2_impl hσ lift_erasure_skeleton)).
Qed.

(** ** Spines, recursive blocks and contexts under lift erasure *)

Definition annot_erasure (a a' : app_annot) := lift_erasure a.(aa_arg) a'.(aa_arg).

Lemma lift_erasure_mkApps f f' args args' :
  lift_erasure f f' -> All2 annot_erasure args args' ->
  lift_erasure (mkApps f args) (mkApps f' args').
Proof.
  intros hf ha. induction ha in f, f', hf |- *; cbn; [exact hf|].
  apply IHha. unfold mkApp. now constructor.
Qed.

Lemma lift_erasure_app_inv na sA sB A B f a t' :
  lift_erasure (tApp na sA sB A B f a) t' ->
  ∑ na' sA' sB' A' B' f' a', (t' = tApp na' sA' sB' A' B' f' a') ×
    (lift_erasure f f' × lift_erasure a a').
Proof.
  intros e. inversion e; subst.
  eexists _, _, _, _, _, _, _. split; [reflexivity|]. split; assumption.
Qed.

Lemma lift_erasure_mkApps_inv f args t' :
  lift_erasure (mkApps f args) t' ->
  ∑ f' args', (t' = mkApps f' args') × (lift_erasure f f' × All2 annot_erasure args args').
Proof.
  induction args as [|a args IH] in f, t' |- *; cbn; intros e.
  - exists t', []. split; [reflexivity|]. split; [exact e|constructor].
  - destruct (IH _ _ e) as [g' [args' [-> [hg ha]]]].
    unfold mkApp in hg. destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hg)
      as [na' [sA' [sB' [A' [B' [f' [a' [-> [hf hx]]]]]]]]].
    exists f', (mk_app_annot na' sA' sB' A' B' a' :: args'). split; [reflexivity|].
    split; [exact hf|]. constructor; [exact hx|exact ha].
Qed.

Definition is_up (t : term) : bool := match t with tUp _ _ _ | tUpA _ _ _ => true | _ => false end.

Lemma lift_erasure_fix_spine t t' :
  lift_erasure t t' -> is_up (fst (decompose_app t)) = false -> fix_spine t' = fix_spine t.
Proof.
  unfold fix_spine, decompose_app.
  induction 1; cbn [decompose_app_rec fst]; intros hup; try reflexivity; try discriminate hup.
  rw !fst_decompose_app_rec in hup |- *. rw !fst_decompose_app_rec in IHX1. exact (IHX1 hup).
Qed.

Lemma lift_erasure_telescope_binder k t t' na :
  lift_erasure t t' -> telescope_binder k t = Some na -> telescope_binder k t' = Some na.
Proof.
  intros e. induction e in k |- *; cbn; intros h; try discriminate h.
  all: first [ exact (IHe _ h) | destruct k; [exact h|exact (IHe2 _ h)] | exact (IHe3 _ h) ].
Qed.

Lemma lift_erasure_strip_up t t' :
  lift_erasure t t' -> lift_erasure (strip_up t) (strip_up t').
Proof.
  intros e. generalize e. induction e; intros e0; cbn [strip_up]; try exact e0.
  all: exact (IHe e).
Qed.

Lemma lift_erasure_fix_relevance mfix mfix' idx r :
  All2 (def_erasure_with lift_erasure) mfix mfix' ->
  fix_recursive_relevance mfix idx = Some r -> fix_recursive_relevance mfix' idx = Some r.
Proof.
  unfold fix_recursive_relevance. intros h.
  destruct (nth_error mfix idx) as [d|] eqn:hd; [|discriminate].
  destruct (All2_nth_error_Some _ _ h hd) as [d' [hd' [_ [hty [_ hra]]]]]. rw hd'.
  destruct (telescope_binder (rarg d) (dtype d)) as [na|] eqn:ht; cbn; [|discriminate].
  intros e.
  rw -hra (lift_erasure_telescope_binder _ _ _ _ hty ht). exact e.
Qed.

Lemma lift_erasure_fix_subst mfix mfix' :
  All2 (def_erasure_with lift_erasure) mfix mfix' ->
  All2 lift_erasure (fix_subst mfix) (fix_subst mfix').
Proof.
  intros h. unfold fix_subst. rw (All2_length h). generalize #|mfix'| as n.
  induction n; cbn; constructor; [|exact IHn]. now constructor.
Qed.

Lemma lift_erasure_cofix_subst mfix mfix' :
  All2 (def_erasure_with lift_erasure) mfix mfix' ->
  All2 lift_erasure (cofix_subst mfix) (cofix_subst mfix').
Proof.
  intros h. unfold cofix_subst. rw (All2_length h). generalize #|mfix'| as n.
  induction n; cbn; constructor; [|exact IHn]. now constructor.
Qed.

Lemma lift_erasure_unfold_fix mfix mfix' idx narg fn :
  All2 (def_erasure_with lift_erasure) mfix mfix' -> unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix mfix' idx = Some (narg, fn')) × lift_erasure fn fn'.
Proof.
  intros h. unfold unfold_fix.
  destruct (nth_error mfix idx) as [d|] eqn:hd; [|discriminate]. intros e. injection e as <- <-.
  destruct (All2_nth_error_Some _ _ h hd) as [d' [hd' [_ [_ [hb hra]]]]]. rw hd'.
  eexists. split; [rw hra; reflexivity|].
  apply lift_erasure_subst; [now apply lift_erasure_fix_subst|exact hb].
Qed.

Lemma lift_erasure_unfold_cofix mfix mfix' idx narg fn :
  All2 (def_erasure_with lift_erasure) mfix mfix' -> unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix mfix' idx = Some (narg, fn')) × lift_erasure fn fn'.
Proof.
  intros h. unfold unfold_cofix.
  destruct (nth_error mfix idx) as [d|] eqn:hd; [|discriminate]. intros e. injection e as <- <-.
  destruct (All2_nth_error_Some _ _ h hd) as [d' [hd' [_ [_ [hb hra]]]]]. rw hd'.
  eexists. split; [rw hra; reflexivity|].
  apply lift_erasure_subst; [now apply lift_erasure_cofix_subst|exact hb].
Qed.

Lemma lift_erasure_is_constructor n args args' :
  All2 annot_erasure args args' ->
  is_constructor n (map aa_arg args) = true -> is_constructor n (map aa_arg args') = true.
Proof.
  unfold is_constructor. intros h. rw !nth_error_map.
  destruct (nth_error args n) as [a|] eqn:ha; cbn; [|discriminate].
  destruct (All2_nth_error_Some _ _ h ha) as [a' [ha' e]]. rw ha'. cbn.
  unfold annot_erasure in e. destruct e; cbn; easy.
Qed.

(** Local definitions erase alike when their bodies do; the types of a
    context are not read by [expand_lets]. *)
Definition body_erasure (d d' : context_decl) : Type :=
  match d.(decl_body), d'.(decl_body) with
  | Some b, Some b' => lift_erasure b b'
  | None, None => True
  | _, _ => False
  end.

Lemma body_erasure_refl Γ : All2 body_erasure Γ Γ.
Proof.
  apply All2_refl. intros d. unfold body_erasure. destruct (decl_body d); [apply lift_erasure_refl|exact I].
Qed.

Lemma body_erasure_assumptions Γ Γ' :
  All2 body_erasure Γ Γ' -> context_assumptions Γ = context_assumptions Γ'.
Proof.
  induction 1 as [|d d' Γ Γ' hd _ ih]; [reflexivity|]. unfold body_erasure in hd. cbn.
  destruct (decl_body d), (decl_body d'); easy.
Qed.

Lemma lift_erasure_extended_subst Γ Γ' k :
  All2 body_erasure Γ Γ' -> All2 lift_erasure (extended_subst Γ k) (extended_subst Γ' k).
Proof.
  intros h. induction h as [|d d' Γ Γ' hd h ih] in k |- *; cbn; [constructor|].
  unfold body_erasure in hd.
  destruct (decl_body d) as [b|], (decl_body d') as [b'|]; try easy; constructor; auto.
  - rw (body_erasure_assumptions _ _ h) (All2_length (ih k)).
    apply lift_erasure_subst; [apply ih|]. now apply lift_erasure_lift.
  - constructor.
Qed.

Lemma lift_erasure_subst_context σ σ' k Γ Γ' :
  All2 lift_erasure σ σ' -> All2 body_erasure Γ Γ' ->
  All2 body_erasure (subst_context σ k Γ) (subst_context σ' k Γ').
Proof.
  intros hσ h. induction h as [|d d' Γ Γ' hd h ih]; [constructor|].
  rw !subst_context_snoc (All2_length h). constructor; [|exact ih].
  unfold body_erasure in hd |- *. destruct d as [na [b|] ty], d' as [na' [b'|] ty']; cbn in *; try easy.
  now apply lift_erasure_subst.
Qed.

Lemma lift_erasure_expand_lets Γ Γ' t t' :
  All2 body_erasure Γ Γ' -> lift_erasure t t' ->
  lift_erasure (expand_lets Γ t) (expand_lets Γ' t').
Proof.
  intros h e. unfold expand_lets, expand_lets_k.
  rw (body_erasure_assumptions _ _ h) (All2_length h).
  apply lift_erasure_subst; [now apply lift_erasure_extended_subst|]. now apply lift_erasure_lift.
Qed.

Lemma All2_skipn {A B} (R : A -> B -> Type) n l l' :
  All2 R l l' -> All2 R (skipn n l) (skipn n l').
Proof.
  intros h. induction h in n |- *; destruct n; cbn; try constructor; auto.
Qed.

Lemma lift_erasure_iota ind mdecl cdecl npar (p p' : predicate term) args args' br br' :
  p.(puinst) = p'.(puinst) -> All2 lift_erasure p.(pparams) p'.(pparams) ->
  All2 lift_erasure args args' -> lift_erasure br.(bbody) br'.(bbody) ->
  lift_erasure (positivity_iota_red ind mdecl cdecl npar p args br)
    (positivity_iota_red ind mdecl cdecl npar p' args' br').
Proof.
  intros hu hpars hargs hbody. unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
  apply lift_erasure_subst; [apply All2_rev; now apply All2_skipn|].
  apply lift_erasure_expand_lets; [|exact hbody].
  rw hu. apply lift_erasure_subst_context; [now apply All2_rev|]. apply body_erasure_refl.
Qed.

(** ** Inversion at a head that is not a lift *)

Ltac le_inv := intros e; inversion e; subst.

Lemma lift_erasure_lambda_inv na sA sB A B b t' :
  lift_erasure (tLambda na sA sB A B b) t' ->
  ∑ sA' sB' A' B' b', (t' = tLambda na sA' sB' A' B' b') × lift_erasure b b'.
Proof. le_inv. eexists _, _, _, _, _. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_letin_inv na s b A t T t' :
  lift_erasure (tLetIn na s b A t T) t' ->
  ∑ s' b' A' u T', (t' = tLetIn na s' b' A' u T') × (lift_erasure b b' × lift_erasure t u).
Proof. le_inv. eexists _, _, _, _, _. split; [reflexivity|split; assumption]. Qed.

Lemma lift_erasure_const_inv c u t' : lift_erasure (tConst c u) t' -> t' = tConst c u.
Proof. le_inv. reflexivity. Qed.

Lemma lift_erasure_construct_inv ind k u args t' :
  lift_erasure (tConstruct ind k u args) t' ->
  ∑ args', (t' = tConstruct ind k u args') × All2 lift_erasure args args'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_case_inv ci p c brs t' :
  lift_erasure (tCase ci p c brs) t' ->
  ∑ p' c' brs', (t' = tCase ci p' c' brs') ×
    ((p.(puinst) = p'.(puinst)) × (All2 lift_erasure p.(pparams) p'.(pparams) ×
    ((erased_context p.(pcontext) = erased_context p'.(pcontext)) ×
    (lift_erasure p.(preturn) p'.(preturn) × (lift_erasure c c' ×
    All2 (branch_erasure_with lift_erasure) brs brs'))))).
Proof. le_inv. eexists _, _, _. split; [reflexivity|]. repeat split; assumption. Qed.

(** The inversion indices of matches related by [lift_erasure]. *)
Lemma lift_erasure_case_inv_indices ci p c brs ci' p' c' brs' :
  lift_erasure (tCase ci p c brs) (tCase ci' p' c' brs') ->
  All2 lift_erasure p.(pindices) p'.(pindices).
Proof. intros h. inversion h; subst. assumption. Qed.

Lemma lift_erasure_proj_inv p u pars s c t' :
  lift_erasure (tProj p u pars s c) t' ->
  ∑ u' pars' s' c', (t' = tProj p u' pars' s' c') × lift_erasure c c'.
Proof. le_inv. eexists _, _, _, _. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_ind_inv ind u args t' :
  lift_erasure (tInd ind u args) t' ->
  ∑ args', (t' = tInd ind u args') × All2 lift_erasure args args'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_prod_inv na sA sB A B t' :
  lift_erasure (tProd na sA sB A B) t' ->
  ∑ sA' sB' A' B', (t' = tProd na sA' sB' A' B') × (lift_erasure A A' × lift_erasure B B').
Proof. le_inv. eexists _, _, _, _. split; [reflexivity|split; assumption]. Qed.

Lemma lift_erasure_letin_full_inv na s b A t T t' :
  lift_erasure (tLetIn na s b A t T) t' ->
  ∑ s' b' A' u T', (t' = tLetIn na s' b' A' u T') ×
    (lift_erasure b b' × (lift_erasure A A' × lift_erasure t u)).
Proof. le_inv. eexists _, _, _, _, _. split; [reflexivity|repeat split; assumption]. Qed.

(** A lift is either dropped or kept. *)
Lemma lift_erasure_up_inv s s' A t' :
  lift_erasure (tUp s s' A) t' ->
  lift_erasure A t' + ∑ r r' A', (t' = tUp r r' A') × lift_erasure A A'.
Proof. le_inv; [left; assumption|right; eexists _, _, _; split; [reflexivity|assumption]]. Qed.

(** An arity lift is kept. *)
Lemma lift_erasure_upA_inv T s' f t' :
  lift_erasure (tUpA T s' f) t' ->
  ∑ T' r' f', (t' = tUpA T' r' f') × (arity_shape T T' × lift_erasure f f').
Proof. le_inv. eexists _, _, _; split; [reflexivity|split; assumption]. Qed.

Lemma lift_erasure_arguments kn Γ Γ' args args'
    (related : All2 lift_erasure args args')
    (closed : forallb (closedn #|Γ'|) args')
    (absent : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  All (fun occurrence_term => Box (no_block_occ kn Γ' occurrence_term)) args'.
Proof.
  eapply same_annotations_arguments; [|exact closed|exact absent].
  apply All2_skeleton_map. eapply All2_impl; [exact related|]. apply lift_erasure_skeleton.
Qed.

Lemma lift_erasure_fix_inv mfix idx t' :
  lift_erasure (tFix mfix idx) t' ->
  ∑ mfix', (t' = tFix mfix' idx) × All2 (def_erasure_with lift_erasure) mfix mfix'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma lift_erasure_cofix_inv mfix idx t' :
  lift_erasure (tCoFix mfix idx) t' ->
  ∑ mfix', (t' = tCoFix mfix' idx) × All2 (def_erasure_with lift_erasure) mfix mfix'.
Proof. le_inv. eexists. split; [reflexivity|assumption]. Qed.

Lemma All2_split_cons {A B} (R : A -> B -> Type) pre a suffix l' :
  All2 R (pre ++ a :: suffix) l' ->
  ∑ pre' a' suffix', (l' = pre' ++ a' :: suffix') ×
    (All2 R pre pre' × (R a a' × All2 R suffix suffix')).
Proof.
  induction pre as [|x pre IH] in l' |- *; cbn; intros h; destruct l' as [|y l']; try (inversion h; fail).
  - inversion h; subst. exists [], y, l'. split; [reflexivity|]. split; [constructor|split; assumption].
  - inversion h; subst. destruct (IH l' X0) as [pre' [a' [suffix' [-> [hp [ha hs]]]]]].
    exists (y :: pre'), a', suffix'. split; [reflexivity|]. split; [constructor; assumption|split; assumption].
Qed.

(** ** Simulation *)

Section Simulation.
Context (Σ : global_env_ext).

(** A step of the side with more lifts is matched by at most one step of
    the side with fewer, to reducts that are again related. A step that only
    drops a lift the other side has already dropped is matched by no step.
    When a step is matched, whether the head is a fixpoint's spine is read
    alike on both sides. *)

Lemma arity_concl_subst_any σ k B s :
  arity_concl B = Some s -> arity_concl (subst σ k B) = Some s.
Proof.
  induction B in k |- *; cbn; intro h; try discriminate h; try exact h; auto.
Qed.

Lemma pos_lift_value_fix_inv t :
  pos_lift_value t = true ->
  match t with tLambda _ _ _ _ _ _ | tUpA _ _ _ => False | _ => True end ->
  ∑ mfix idx args d,
    ((t = mkApps (tFix mfix idx) args) × (nth_error mfix idx = Some d)) × (#|args| <= d.(rarg)).
Proof.
  intros v shape. rw (pos_lift_value_spine t shape) in v.
  destruct (decompose_app t) as [hd args] eqn:dec. destruct hd; try discriminate v.
  destruct (nth_error mfix idx) as [d|] eqn:nth; [|discriminate v].
  exists mfix, idx, args, d. split; [split|]; [now apply decompose_app_inv|exact nth|now apply Nat.leb_le].
Qed.

Lemma lift_erasure_pos_lift_value_fix mfix idx args d t' :
  nth_error mfix idx = Some d -> #|args| <= d.(rarg) ->
  lift_erasure (mkApps (tFix mfix idx) args) t' -> pos_lift_value t' = true.
Proof.
  intros nth short e.
  destruct (lift_erasure_mkApps_inv _ _ _ e) as [f1 [args1 [-> [hf hargs]]]].
  destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
  rw pos_lift_value_fix.
  destruct (All2_nth_error_Some _ _ hmfix nth) as [d1 [nth1 [_ [_ [_ ra]]]]].
  rw nth1. apply Nat.leb_le. rw -(All2_length hargs) -ra. exact short.
Qed.

Lemma lift_erasure_pos_lift_value f f' :
  lift_erasure f f' -> pos_lift_value f = true -> pos_lift_value f' = true.
Proof.
  induction f in f' |- *; intros e v;
    try (destruct (pos_lift_value_fix_inv _ v I) as [mfix0 [idx0 [args0 [d0 [[shape nth] short]]]]];
         rw shape in e; exact (lift_erasure_pos_lift_value_fix _ _ _ _ _ nth short e)).
  - destruct (lift_erasure_lambda_inv _ _ _ _ _ _ _ e) as [sA2 [sB2 [A2 [B2 [b2 [-> hb]]]]]]. reflexivity.
  - destruct (lift_erasure_upA_inv _ _ _ _ e) as [T' [r' [g' [-> [_ hg]]]]].
    cbn [pos_lift_value] in *. eauto.
Qed.

Lemma lift_erasure_pos_cofix_value f f' :
  lift_erasure f f' -> pos_cofix_value f = true -> pos_cofix_value f' = true.
Proof.
  induction f in f' |- *; intros e v.
  all: try (destruct (pos_cofix_value_cases _ v) as [hc|[T0 [r0 [f0 [shape v0]]]]];
            [|discriminate shape];
            destruct (head_cofix_inv _ hc) as [mfix0 [idx0 [args0 shape]]];
            rw shape in e;
            destruct (lift_erasure_mkApps_inv _ _ _ e) as [hd1 [sp1 [-> [hf hargs]]]];
            destruct (lift_erasure_cofix_inv _ _ _ hf) as [mfix1 [-> hmfix]];
            apply pos_cofix_value_head; unfold head_cofix; rw head_mkApps; reflexivity).
  destruct (lift_erasure_upA_inv _ _ _ _ e) as [T' [r' [g' [-> [_ hg]]]]].
  cbn [pos_cofix_value] in *. eauto.
Qed.

Lemma lift_erasure_pos_elim_value c c' :
  lift_erasure c c' -> pos_elim_value c = true -> pos_elim_value c' = true.
Proof.
  induction c in c' |- *; intros e v.
  all: try (apply pos_cofix_elim_value; exact (lift_erasure_pos_cofix_value _ _ e v)).
  - destruct (lift_erasure_construct_inv _ _ _ _ _ e) as [args1 [-> _]]. reflexivity.
  - destruct (lift_erasure_upA_inv _ _ _ _ e) as [T' [r' [g' [-> [_ hg]]]]].
    cbn [pos_elim_value] in *. eauto.
Qed.

Lemma lift_erasure_pos_drop_value f f' :
  lift_erasure f f' -> pos_lift_value f || pos_cofix_value f = true ->
  pos_lift_value f' || pos_cofix_value f' = true.
Proof.
  intros e v. apply Bool.orb_true_iff in v. apply Bool.orb_true_iff. destruct v as [v|v].
  - left. eapply lift_erasure_pos_lift_value; eassumption.
  - right. eapply lift_erasure_pos_cofix_value; eassumption.
Qed.

Lemma lift_erasure_up_at T T' s s1 s' r' g g' :
  arity_concl T = Some s -> arity_concl T' = Some s1 -> arity_shape T T' -> lift_erasure g g' ->
  lift_erasure (up_at T s' g) (up_at T' r' g').
Proof.
  intros concl concl' eT eg. unfold arity_shape in eT.
  destruct T; try discriminate concl; destruct T'; try discriminate concl';
    cbn [arity_sig] in eT; try discriminate eT; unfold up_at.
  - now apply le_up.
  - apply le_upA; [exact eT|exact eg].
Qed.

Ltac spine := first [reflexivity|apply lift_erasure_fix_spine; [eassumption|]];
  first [reflexivity|unfold decompose_app; rw decompose_app_rec_mkApps; reflexivity].

Theorem lift_erasure_step_simulation Γ Γ' t u t' :
  positivity_step Σ Γ t u -> lift_erasure t t' ->
  lift_erasure u t' +
  ∑ u', (positivity_step Σ Γ' t' u' × lift_erasure u u') × (fix_spine t' = fix_spine t).
Proof.
  intros st. induction st in t' |- *; intros hle.
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_lambda_inv _ _ _ _ _ _ _ hf) as [sA2 [sB2 [A2 [B2 [b2 [-> hb]]]]]].
    right. eexists. split; [|spine]. split; [apply pos_beta|]. apply lift_erasure_subst; [|exact hb]. now repeat constructor.
  - destruct (lift_erasure_letin_inv _ _ _ _ _ _ _ hle) as [s1 [b1 [A1 [t1 [T1 [-> [hb ht]]]]]]].
    right. eexists. split; [|spine]. split; [apply pos_zeta|]. apply lift_erasure_subst; [|exact ht]. now repeat constructor.
  - rw (lift_erasure_const_inv _ _ _ hle). right. eexists. split; [|spine]. split; [eapply pos_delta; eassumption|].
    apply lift_erasure_refl.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [_ [_ [hc hbrs]]]]]]]]]. pose proof (lift_erasure_case_inv_indices _ _ _ _ _ _ _ _ hle) as hinds_le.
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hbrs ltac:(eassumption)) as [br1 [hbr1 [hctx hbody]]].
    right. eexists. split; [|spine]. split.
    + eapply pos_iota; try eassumption.
      * rw -(All2_length hargs). assumption.
      * rw -(All2_length hpars). assumption.
      * rw -(erased_context_length _ _ hctx). assumption.
    + apply lift_erasure_iota; assumption.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_mkApps_inv _ _ _ hc) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_cofix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_cofix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine]. split; [eapply pos_cofix_proj; exact hfn1|].
    apply le_proj. now apply lift_erasure_mkApps.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hargs ltac:(eassumption)) as [arg1 [harg1 harg]].
    right. eexists. split; [|spine]. split; [eapply pos_proj; exact harg1|exact harg].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine]. split.
    + eapply pos_fix.
      * exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
      * exact hfn1.
      * exact (lift_erasure_is_constructor _ _ _ hargs ltac:(eassumption)).
    + now apply lift_erasure_mkApps.
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    destruct (IHst _ ha) as [ha2|[a2 [[sta ha2] _]]].
    + left. apply lift_erasure_mkApps; [now constructor|].
      apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
    + right. eexists. split; [|spine]. split.
      * eapply pos_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact sta.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hf) as [hf'|[r [r' [f2 [-> hf']]]]].
    + left. now constructor.
    + right. eexists. split; [split; [apply pos_up_app|now constructor]|reflexivity].
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]]. pose proof (lift_erasure_case_inv_indices _ _ _ _ _ _ _ _ hle) as hinds_le.
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. now constructor.
    + right. eexists. split; [split; [eapply pos_up_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. now constructor.
    + right. eexists. split; [split; [apply pos_up_proj|now constructor]|reflexivity].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    unfold annot_erasure in ha.
    match goal with H : aa_arg a = tUp _ _ _ |- _ => rw H in ha end.
    destruct (lift_erasure_up_inv _ _ _ _ ha) as [ha'|[r [r' [x1 [harg1 hx]]]]].
    + left. apply lift_erasure_mkApps; [now constructor|].
      apply All2_app; [exact hpre|]. constructor; [exact ha'|exact hsuffix].
    + right. eexists. split; [|spine]. split.
      * eapply pos_up_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact harg1.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact hx|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (IHst _ hf) as [hf2|[f2 [[stf hf2] spine_eq]]].
    + left. now constructor.
    + right. eexists. split; [split|].
      * apply pos_step_app; [|exact stf]. rw spine_eq. assumption.
      * now constructor.
      * rw !fix_spine_app. exact spine_eq.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]]. pose proof (lift_erasure_case_inv_indices _ _ _ _ _ _ _ _ hle) as hinds_le.
    destruct (IHst _ hc) as [hc2|[c2 [[stc hc2] _]]].
    + left. now constructor.
    + right. eexists. split; [split; [eapply pos_step_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (IHst _ hc) as [hc2|[c2 [[stc hc2] _]]].
    + left. now constructor.
    + right. eexists. split; [split; [apply pos_step_proj; exact stc|now constructor]|reflexivity].
  - destruct (lift_erasure_upA_inv _ _ _ _ hle) as [T1 [r1 [f1 [-> [hT hf]]]]].
    destruct (IHst _ hf) as [hf2|[f2 [[stf hf2] _]]].
    + left. now apply le_upA.
    + right. eexists. split; [split; [apply pos_step_upA; exact stf|now apply le_upA]|reflexivity].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_upA_inv _ _ _ _ hf) as [T1 [r1 [g1 [-> [hT hg]]]]].
    match goal with core : arity_core _ = tProd _ _ _ _ _, concl : arity_concl _ = Some _ |- _ =>
      destruct (arity_shape_prod _ _ _ _ _ _ _ _ hT core concl)
        as [na2 [sA2 [sB2 [A2 [B2 [s2 [core1 [concl1 hB]]]]]]]];
      pose proof concl as conclB end.
    right. eexists. split; [split|reflexivity].
    + eapply pos_upA_beta; [exact core1|exact concl1|eapply lift_erasure_pos_lift_value; eassumption].
    + eapply lift_erasure_up_at.
      * eapply arity_concl_subst_any; exact conclB.
      * eapply arity_concl_subst_any; exact concl1.
      * apply arity_shape_subst; [|exact hB]. now repeat constructor.
      * now apply le_app.
  - (* pos_upA_app *)
    destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_upA_inv _ _ _ _ hf) as [T1 [r1 [g1 [-> [hT hg]]]]].
    right. eexists. split; [split|reflexivity].
    + eapply pos_upA_app.
      * rw -(arity_shape_pushable _ _ hT). eassumption.
      * eapply lift_erasure_pos_drop_value; eassumption.
    + now apply le_app.
  - (* pos_upA_case *)
    destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]]. pose proof (lift_erasure_case_inv_indices _ _ _ _ _ _ _ _ hle) as hinds_le.
    destruct (lift_erasure_upA_inv _ _ _ _ hc) as [T1 [r1 [g1 [-> [hT hg]]]]].
    right. eexists. split; [split|reflexivity].
    + eapply pos_upA_case; [eassumption|eassumption|eapply lift_erasure_pos_elim_value; eassumption].
    + now constructor.
  - (* pos_upA_proj *)
    destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_upA_inv _ _ _ _ hc) as [T1 [r1 [g1 [-> [hT hg]]]]].
    right. eexists. split; [split|reflexivity].
    + apply pos_upA_proj. eapply lift_erasure_pos_elim_value; eassumption.
    + now constructor.
  - (* pos_upA_fix_arg *)
    destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    unfold annot_erasure in ha.
    match goal with H : aa_arg a = tUpA _ _ _ |- _ => rw H in ha end.
    destruct (lift_erasure_upA_inv _ _ _ _ ha) as [T1 [r1 [x1 [harg1 [hT hx]]]]].
    right. eexists. split; [|spine]. split.
    + eapply pos_upA_fix_arg.
      * exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
      * exact hfn1.
      * rw -(All2_length hpre). assumption.
      * exact harg1.
      * eapply lift_erasure_pos_elim_value; eassumption.
    + apply lift_erasure_mkApps; [now constructor|].
      apply All2_app; [exact hpre|]. constructor; [exact hx|exact hsuffix].
  - (* pos_upA_up *)
    destruct (lift_erasure_upA_inv _ _ _ _ hle) as [T1 [r1 [g1 [-> [hT hg]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hg) as [hg'|[r [r' [g2 [-> hg']]]]].
    + left. now apply le_upA.
    + right. eexists. split; [split; [apply pos_upA_up|now apply le_upA]|reflexivity].
  - (* pos_upA_cofix *)
    destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_upA_inv _ _ _ _ hf) as [T1 [r1 [g1 [-> [hT hg]]]]].
    match goal with core : arity_core _ = tProd _ _ _ _ _, concl : arity_concl _ = Some _ |- _ =>
      destruct (arity_shape_prod _ _ _ _ _ _ _ _ hT core concl)
        as [na2 [sA2 [sB2 [A2 [B2 [s2 [core1 [concl1 hB]]]]]]]];
      pose proof concl as conclB end.
    right. eexists. split; [split|reflexivity].
    + eapply pos_upA_cofix; [exact core1|exact concl1|eapply lift_erasure_pos_cofix_value; eassumption].
    + eapply lift_erasure_up_at.
      * eapply arity_concl_subst_any; exact conclB.
      * eapply arity_concl_subst_any; exact concl1.
      * apply arity_shape_subst; [|exact hB]. now repeat constructor.
      * now apply le_app.
Qed.

Corollary lift_erasure_reduction_simulation Γ Γ' t u t' :
  positivity_reduction Σ Γ t u -> lift_erasure t t' ->
  ∑ u', positivity_reduction Σ Γ' t' u' × lift_erasure u u'.
Proof.
  intros red. induction red in t' |- *; intros e.
  - exists t'. split; [constructor|exact e].
  - destruct (lift_erasure_step_simulation Γ Γ' _ _ _ p e) as [e'|[u' [[st e'] _]]].
    + exact (IHred _ e').
    + destruct (IHred _ e') as [v' [red' e'']].
      exists v'. split; [econstructor; eassumption|exact e''].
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

Lemma closedn_up_at k T s' g : closedn k T -> closedn k g -> closedn k (up_at T s' g).
Proof.
  intros cT cg. assert (h : closedn k (tUpA T s' g)) by (cbn [closedn]; now rw cT cg).
  destruct T; exact h.
Qed.

Lemma closedn_arity_core k T : closedn k T -> closedn k (arity_core T).
Proof.
  induction T in k |- *; cbn [arity_core]; intro cl; try exact cl.
  all: cbn in cl |- *; rtoProp; repeat split; auto.
Qed.

(** The push of an arity lift keeps closedness: it reads its codomain off the
    stored arity, which is closed with the lift. *)
Lemma closedn_upA_push k na sA sB A B T na' sA' sB' A' B' s' f a :
  arity_core T = tProd na' sA' sB' A' B' ->
  closedn k (tApp na sA sB A B (tUpA T s' f) a) ->
  closedn k (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a)).
Proof.
  intros core cl. cbn in cl. rtoProp.
  match goal with cT : is_true (closedn k T) |- _ =>
    pose proof (closedn_arity_core _ _ cT) as cc end.
  rw core in cc. cbn in cc. rtoProp.
  apply closedn_up_at.
  - apply closedn_subst0; cbn; [now rtoProp|now rw Nat.add_1_r].
  - cbn. rtoProp. repeat split; assumption.
Qed.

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
    |na sA sB A B s s' f a
    |ci p s s' c brs mdecl idecl lookup relevant
    |p u pars s0 s s' c
    |mfix idx pre a suffix s s' x narg fn fixrel unfold count harg
    |na sA sB A B f f' a notfix step IH
    |ci p c c' brs mdecl idecl lookup relevant step IH
    |p u pars s c c' step IH
    |T s' f f' step IH
    |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value
    |na sA sB A B T s' f a unpush value
    |ci p T s' c brs mdecl idecl lookup relevant value
    |p u pars s0 T s' c value
    |mfix idx pre a suffix T s' x narg fn fixrel unfold count harg value
    |T s' s1 s2 g
    |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value]; intros k cl.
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
  - cbn in cl |- *. exact cl.
  - cbn in cl |- *. exact cl.
  - cbn in cl |- *. exact cl.
  - rw closedn_mkApps in cl. move/andP: cl=> [head arguments].
    rw forallb_app in arguments. move/andP: arguments=> [before rest].
    cbn in rest. move/andP: rest=> [annot after].
    unfold test_annot_k in annot. move/andP: annot=> [/andP [dom cod] arg].
    rw closedn_mkApps head forallb_app before /=. rw after andb_true_r.
    unfold test_annot_k. cbn. rw dom cod /=. rw harg in arg. exact arg.
  - cbn in cl |- *. rtoProp. repeat split; try assumption. now apply IH.
  - cbn in cl |- *. move/andP: cl=> [/andP [pred scrutinee] branches].
    rw pred branches andb_true_r /=. now apply IH.
  - cbn in cl |- *. move/andP: cl=> [pars_closed scrutinee]. rw pars_closed /=. now apply IH.
  - cbn in cl |- *. rtoProp. repeat split; try assumption. now apply IH.
  - eapply closedn_upA_push; eassumption.
  - cbn in cl |- *. rtoProp. repeat split; assumption.
  - cbn in cl |- *. move/andP: cl=> [/andP [pred scrutinee] branches].
    move/andP: scrutinee=> [_ scrutinee]. now rw pred branches scrutinee.
  - cbn in cl |- *. move/andP: cl=> [pars_closed scrutinee].
    move/andP: scrutinee=> [_ scrutinee]. now rw pars_closed scrutinee.
  - rw closedn_mkApps in cl. move/andP: cl=> [head arguments].
    rw forallb_app in arguments. move/andP: arguments=> [before rest].
    cbn in rest. move/andP: rest=> [annot after].
    unfold test_annot_k in annot. move/andP: annot=> [/andP [dom cod] arg].
    rw closedn_mkApps head forallb_app before /=. rw after andb_true_r.
    unfold test_annot_k. cbn. rw dom cod /=. rw harg in arg.
    cbn in arg. move/andP: arg=> [_ arg]. exact arg.
  - cbn in cl |- *. exact cl.
  - eapply closedn_upA_push; eassumption.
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
 test_context (nested_head_saturated signature) Γ@[u].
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
Lemma nested_head_saturated_up_at T s' g :
 nested_head_saturated signature (up_at T s' g) = nested_head_saturated signature g.
Proof. destruct T; reflexivity. Qed.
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
 |na sA sB A B s s' f a
 |ci p s s' c brs md idecl lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md idecl lookup relevant step ih
 |p u pars s c c' step ih
 |T s' f f' step ih
 |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value
 |na sA sB A B T s' f a unpush value
 |ci p T s' c brs md idecl lookup relevant value
 |p u pars s0 T s' c value
 |defs idx pre a suffix T s' x narg fn fixrel unfolds count harg value
 |T s' s1 s2 g
 |na sA sB A B T na' sA' sB' A' B' s s' f a core concl value]; intro valid.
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
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - rewrite nested_head_saturated_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rewrite harg in argument. exact argument.
 - cbn in valid |- *. apply andb_and in valid as [head_valid arg_valid]. apply andb_and; split; auto.
 - cbn in valid |- *. repeat (rtoProp; cbn in *; solve_all); intuition auto.
 - cbn in valid |- *. now apply ih.
 - cbn in valid |- *. now apply ih.
 - rewrite nested_head_saturated_up_at. cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - rewrite nested_head_saturated_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rewrite harg in argument. exact argument.
 - cbn in valid |- *. exact valid.
 - rewrite nested_head_saturated_up_at. cbn in valid |- *. exact valid.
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

(** [nested_map_inductive] and [nested_map_names] are defined in
    [PCUICInductiveRenaming]. *)

(* [nested_map_names_context_closed] moved to [PCUICInductiveRenamingFacts]. *)

(* [nested_map_names_closed] moved to [PCUICInductiveRenamingFacts]. *)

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
(* [nested_map_names_lift] moved to [PCUICInductiveRenamingFacts]. *)

(* [nested_map_names_subst] moved to [PCUICInductiveRenamingFacts]. *)

(* [nested_map_names_skeleton] moved to [PCUICInductiveRenamingFacts]. *)

(* [nested_map_names_instance] moved to [PCUICInductiveRenamingFacts]. *)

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
 - destruct n; cbv [nested_map_string_names nested_map_inductive]; cbn; rewrite ?same; f_equal; auto.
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
 all: try solve [destruct n as [sS sC sL sU sN sO sF]; destruct sS, sC, sL; cbn in *; repeat f_equal; auto].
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

(* [nested_map_name_eqb] moved to [PCUICInductiveRenamingFacts]. *)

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
 all: try solve [destruct n as [[sS iS] [sC iC] [sL iL] sU sN sO sF]; cbn in *;
   repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   unfold nested_map_string_names, nested_map_inductive; cbn;
   rewrite ?nested_swap_name_fresh by assumption; reflexivity].
 all: first [destruct i; reflexivity | destruct ind as [[] ? ?]; reflexivity | destruct s as [[] ? ?]; reflexivity].
Qed.

(** Renaming fresh names keeps every lift in place, so the renamed term is
    related to the original by a lift erasure that drops nothing. *)
Lemma nested_swap_fresh_list left right (l : list term) :
 All (fun t => no_ind_occ left t -> no_ind_occ right t ->
   lift_erasure (nested_map_names (nested_swap_name left right) t) t) l ->
 forallb (no_ind_occ left) l -> forallb (no_ind_occ right) l ->
 All2 lift_erasure (map (nested_map_names (nested_swap_name left right)) l) l.
Proof.
 induction 1 as [|x l hx hl ih]; cbn; intros first second; constructor;
 apply andb_and in first as [? ?]; apply andb_and in second as [? ?]; auto.
Qed.

Lemma arity_shape_map_names f T : arity_shape (nested_map_names f T) T.
Proof.
  unfold arity_shape.
  induction T; cbn [nested_map_names arity_sig];
    first [reflexivity | assumption | f_equal; assumption].
Qed.

Lemma nested_swap_fresh_erasure left right t :
 no_ind_occ left t -> no_ind_occ right t ->
 lift_erasure (nested_map_names (nested_swap_name left right) t) t.
Proof.
 induction t using term_forall_list_ind; cbn in *; intros first second;
 repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end.
 all: try solve [constructor; auto using nested_swap_fresh_list, arity_shape_map_names].
 - unfold nested_map_inductive. destruct i as [mind i]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   constructor. now apply nested_swap_fresh_list.
 - unfold nested_map_inductive. destruct i as [mind i]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   constructor. now apply nested_swap_fresh_list.
 - destruct X as [hpars [hinds [_ hret]]].
   unfold nested_map_inductive. destruct ind as [[mind i] npar rel]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   apply le_case; cbn; auto.
   + now apply nested_swap_fresh_list.
   + now apply nested_swap_fresh_list.
   + apply nested_map_names_erased_context.
   + induction X0 as [|b l [_ hb] hl ih]; cbn in *; constructor;
     repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end.
     * split; [apply nested_map_names_erased_context|auto].
     * auto.
 - unfold nested_map_inductive. destruct s as [[mind i] np arg]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   constructor. auto.
 - constructor. induction X as [|d l [hty hbody] hl ih]; cbn in *; constructor;
   repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   unfold test_def in *; repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   cbn; auto.
 - constructor. induction X as [|d l [hty hbody] hl ih]; cbn in *; constructor;
   repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   unfold test_def in *; repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   cbn; auto.
 - apply le_prim. exact (nested_swap_fresh_skeleton left right (tPrim p) first second).
 - unfold nested_map_inductive. destruct ind as [mind member]; cbn in *.
   rewrite nested_swap_name_fresh by assumption. constructor.
 - destruct n as [[sS iS] [sC iC] [sL iL] sU sN sO sF]; cbn in *.
   repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end.
   unfold nested_map_string_names, nested_map_inductive; cbn.
   rewrite ?nested_swap_name_fresh by assumption. constructor. auto.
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

(** Definition values need not be free of recursive occurrences: lift
    erasure is preserved when both values are substituted. The target may
    have fewer lifts than the source: a dropped lift is read through, as
    [pos_arg_up] does, and a kept one is read through on both sides. *)
Theorem positive_argument_annotation_transport kn md Γ t
    (positive : positive_cstr_arg Σ kn md Γ t) :
  forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
    positive_cstr_arg Σ kn md Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - apply pos_arg_closed.
    exact (same_annotations_block_absence kn Γ Γ' ty t' (lift_erasure_skeleton _ _ same) closed i).
  - destruct (lift_erasure_ind_inv _ _ _ _ same) as [l' [-> args]].
    apply pos_arg_concl with (idecl := idecl).
    + now rw -(All2_length args).
    + eapply lift_erasure_arguments; [exact args|exact closed|exact a].
    + exact m.
  - destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
    apply pos_arg_let. apply IHpositive.
    + apply lift_erasure_subst; [now repeat constructor|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_arg_ass.
    + exact (same_annotations_block_absence kn Γ Γ' ty A1 (lift_erasure_skeleton _ _ types) domain i).
    + apply IHpositive; [exact bodies|exact body].
  - change (positivity_reduction Σ Γ ty ty') in p.
    destruct (lift_erasure_reduction_simulation Σ Γ Γ' ty ty' t' p same) as [u' [red' eu]].
    eapply pos_arg_red; [exact red'|].
    apply IHpositive; [exact eu|].
    exact (positivity_reduction_closed Σ Γ' t' u' red' _ closed).
  - destruct (lift_erasure_up_inv _ _ _ _ same) as [dropped|[r [r' [A1 [-> kept]]]]].
    + exact (IHpositive _ _ dropped closed).
    + apply pos_arg_up. apply IHpositive; [exact kept|exact closed].
Qed.

Theorem positive_constructor_annotation_transport kn md i Γ t
    (positive : positive_cstr Σ kn md i Γ t) :
  forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
    positive_cstr Σ kn md i Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - destruct (lift_erasure_ind_inv _ _ _ _ same) as [l' [-> args]].
    apply pos_concl. eapply lift_erasure_arguments; [exact args|exact closed|exact a].
  - destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
    apply pos_let. apply IHpositive.
    + apply lift_erasure_subst; [now repeat constructor|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_ass.
    + exact (positive_argument_annotation_transport kn md Γ ty p Γ' A1 types domain).
    + apply IHpositive; [exact bodies|exact body].
Qed.

(** Unlike equality of declaration fields, this relation allows all hidden
    term annotations and declaration sorts to be reconstructed, and lifts to
    be removed. *)
Definition same_annotation_fields :=
  All2 (fun d d' : context_decl =>
    (d.(decl_name) = d'.(decl_name)) *
    (body_erasure d d' * lift_erasure d.(decl_type) d'.(decl_type))).

Lemma same_annotation_fields_shape Δ Δ' (fields : same_annotation_fields Δ Δ') :
  same_context_definition_shape Δ Δ'.
Proof.
  eapply All2_impl; [exact fields|]. intros d d' [names [values types]].
  unfold body_erasure in values.
  destruct d.(decl_body), d'.(decl_body); cbn in values |- *; easy.
Qed.

Lemma same_annotation_fields_refl Δ : same_annotation_fields Δ Δ.
Proof.
  apply All2_refl. intros d. split; [reflexivity|]. split; [|apply lift_erasure_refl].
  unfold body_erasure. destruct (decl_body d); [apply lift_erasure_refl|exact I].
Qed.

Lemma same_annotation_telescope Δ Δ' (fields : same_annotation_fields Δ Δ') :
  forall s s' t t', lift_erasure t t' ->
    lift_erasure (it_mkProd_or_LetIn Δ s t) (it_mkProd_or_LetIn Δ' s' t').
Proof.
  induction fields as [|d d' Δ Δ' [names [values types]] fields ih]; intros s s' t t' same.
  - exact same.
  - rw !it_mkProd_or_LetIn_cons. apply ih.
    unfold body_erasure in values.
    destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd'];
      cbn in names, values, types |- *; try easy; subst; now constructor.
Qed.

Lemma same_annotation_canonical u kn i params args params' args' values values' s s'
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : All2 lift_erasure values values') :
  lift_erasure
    (cstr_canonical u kn i params args values s)
    (cstr_canonical u kn i params' args' values' s').
Proof.
  unfold cstr_canonical. apply same_annotation_telescope; [exact parameters|].
  apply same_annotation_telescope; [exact arguments|].
  constructor.
  rw -(All2_length arguments)
    -(same_context_definition_shape_variables _ _ _ (same_annotation_fields_shape _ _ parameters)).
  apply All2_app; [apply All2_refl; apply lift_erasure_refl|exact indices].
Qed.

Theorem positive_canonical_annotation_transport kn source target i params args params' args'
    values values' s s'
    (universes : source.(ind_universes) = target.(ind_universes))
    (arities : All2 (fun b b' => Box (ind_realargs b = ind_realargs b')) source.(ind_bodies) target.(ind_bodies))
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : All2 lift_erasure values values')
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
    [reflexivity| |exact parameters|apply same_annotation_fields_refl|
     apply All2_refl; apply lift_erasure_refl|exact target_closed|exact positive].
  apply All2_refl. intros. apply box. reflexivity.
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
  - apply/negP; intro same. apply eqb_eq in same; subst key.
    match goal with h : fresh_global kn _ |- _ => apply fresh_global_iff_lookup_global_None in h end.
    unfold lookup_env in *. congruence.
  - (* a literal names declared blocks only *)
    match goal with hr : is_true (string_registered _ _) |- _ => destruct (andb_prop _ _ hr) as [_ hb] end.
    apply/andP; split; [|assumption].
    have hf : forallb (fun k => ~~ (kn == k)) (string_names_blocks n).
    { rewrite string_names_blocks_inductives forallb_map.
      eapply forallb_impl; [|exact hb]. intros k _ hk. apply/negP; intro same.
      apply eqb_eq in same.
      match goal with h : fresh_global kn _ |- _ => have hn := h end.
      apply fresh_global_iff_lookup_global_None in hn.
      unfold registered_inductive, lookup_env in hk. rewrite -same hn in hk. discriminate. }
    cbn [string_names_blocks forallb] in hf. exact hf.
Qed.

Theorem typing_subject_fresh_absent {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    kn Γ t T (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (typed : Σ ⨾ Γ ⊢ t : T) : no_ind_occ kn t.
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
 (missing : lookup_env Σ kn = None) (typed : Σ ⨾ Γ ⊢ t : T) : no_ind_occ kn t.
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
 Σ ⨾ Γ ,,, Δ ⊢ t : T ->
 Σ ⨾ Γ ,,, smash_context [] Δ ⊢ expand_lets Δ t : expand_lets Δ T.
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
 ∑ T, Σ ⨾ smash_context [] md.(ind_params) ⊢
   nested_constructor_source kn md body cd : T.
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
 ∑ T, (Σ.1, md.(ind_universes)) ⨾ smash_context [] md.(ind_params) ⊢
   nested_constructor_source kn md body cd : T.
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
   (Σ.1, md.(ind_universes)) ⨾ smash_context [] md.(ind_params) ⊢
     nested_constructor_source kn md body cd : T) body.(ind_ctors).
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
 - apply pos_up_app.
 - eapply pos_up_case; eassumption.
 - apply pos_up_proj.
 - eapply pos_up_fix_arg; eassumption.
 - eapply pos_step_app; eassumption.
 - eapply pos_step_case; eassumption.
 - eapply pos_step_proj; eassumption.
 - eapply pos_step_upA; eassumption.
 - eapply pos_upA_beta; eassumption.
 - eapply pos_upA_app; eassumption.
 - eapply pos_upA_case; eassumption.
 - now apply pos_upA_proj.
 - eapply pos_upA_fix_arg; eassumption.
 - apply pos_upA_up.
 - eapply pos_upA_cofix; eassumption.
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
 Σ ⨾ Γ ⊢ tLetIn na sd b B t A : T -> Σ ⨾ Γ,,vdef na sd b B ⊢ t : A.
Proof. intro typed. depind typed; eauto. Qed.
Lemma nested_telescope_sorted_body (Δ:context):forall Γ s B u,
 Σ ⨾ Γ ⊢ it_mkProd_or_LetIn Δ s B : tSort u ->
 ∑ v,Σ ⨾ Γ,,,Δ ⊢ B : tSort v.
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
 ∑ s,Σ ⨾ smash_context [] md.(ind_params) ⊢ nested_constructor_source kn md body cd : tSort s.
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
 ∑ s,(Σ.1,md.(ind_universes)) ⨾ smash_context [] md.(ind_params) ⊢
   nested_constructor_source kn md body cd : tSort s.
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

Lemma nested_open_arguments_erasure container nrec args args'
 (erased : All2 lift_erasure (firstn nrec args) (firstn nrec args')) :
 All2 lift_erasure (nested_open_arguments container nrec args) (nested_open_arguments container nrec args').
Proof.
 unfold nested_open_arguments. apply All2_app.
 - apply All2_map. eapply All2_impl; [exact erased|]. intros t t' e. now apply lift_erasure_lift.
 - apply All2_refl. intros t. apply lift_erasure_refl.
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
Proof. induction Δ as [|d Δ ih]; cbn; [reflexivity|]. now rw ih. Qed.

Lemma nested_rec_flags_app Σ Γ Δ :
 nested_rec_flags Σ (Γ ,,, Δ) = nested_rec_flags_ext Σ (nested_rec_flags Σ Γ) Δ.
Proof. unfold app_context. induction Δ as [|d Δ ih]; cbn; [reflexivity|]. now rw ih. Qed.

Lemma nested_rec_flags_ext_length Σ flags Δ : #|nested_rec_flags_ext Σ flags Δ| = (#|Δ| + #|flags|)%nat.
Proof. induction Δ as [|d Δ ih]; cbn; [reflexivity|]. now rw ih. Qed.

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
 rw ih. f_equal. now apply nested_rec_flag_congr.
Qed.

Lemma nested_rec_flags_congr Σ Δ Δ' (same : All2 (nested_decl_flag_equiv Σ) Δ Δ') :
 nested_rec_flags Σ Δ = nested_rec_flags Σ Δ'.
Proof. rw -!nested_rec_flags_ext_nil. now apply nested_rec_flags_ext_congr. Qed.

Lemma nested_rec_flags_subst_context_annotations Σ flags σ τ k Γ
 (same : map annotation_skeleton σ = map annotation_skeleton τ) :
 nested_rec_flags_ext Σ flags (subst_context σ k Γ) = nested_rec_flags_ext Σ flags (subst_context τ k Γ).
Proof.
 apply nested_rec_flags_ext_congr.
 induction Γ as [|d Γ ih]; [constructor|]. rw !subst_context_snoc. constructor; [|exact ih].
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
 { rw map_map. apply map_ext => t. apply values. }
 induction Γ as [|d Γ ih]; [constructor|]. rw !subst_context_snoc. constructor; [|exact ih].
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
