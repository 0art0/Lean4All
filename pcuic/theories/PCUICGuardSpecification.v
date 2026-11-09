(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
     PCUICEquality PCUICTyping PCUICSigmaCalculus PCUICAnnotationSkeleton
     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv.

From MetaRocq.PCUIC Require Export PCUICGuard PCUICGuardObligations.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.

(** Required preservation properties for a Fix or CoFix acceptance predicate.
    The predicate parameter lets each implementation prove its own correctness,
    independently of the public selection in [PCUICGuard]. Typed premises use
    the existing PCUIC typing relation. *)

Definition tFixCoFix (b:FixCoFix) := match b with Fix => tFix | CoFix => tCoFix end.

Definition nl_mfix (mfix : mfixpoint) := map (map_def_anon nl nl) mfix.

(* [subst_instance_mfix], [inst_mfix] and [rename_mfix] are defined in
   [PCUICGuardCorrectSpec.v], which [PCUICGuardObligations.v] exports. *)

(* [guard_red1] is DROPPED while the reduction theory is out of this branch:
   it is stated with [red1], which lives in the legacy [PCUICReduction.v].
   Nothing in the build uses it, and [PCUICWeakeningEnvConv.v] already drops
   [weakening_env_red1] for the same reason. *)
Record GuardFixCofixCorrect {cf : checker_flags} {gc : GuardChecker}
    (b : FixCoFix)
    (guard_predicate : global_env_ext -> context -> mfixpoint -> Prop) :=
{
  (* Reconstructing typing annotations preserves guard acceptance. The term
     view retains saturation and computational syntax; the environment view
     retains the declaration data inspected by recursive-block checks. *)
  guard_term_reannotation_condition Σ Γ mfix out :
    map skeleton_def mfix = map skeleton_def out ->
    guard_predicate Σ Γ mfix -> guard_predicate Σ Γ out ;

  guard_environment_reannotation_condition (Σ Σ' : global_env_ext) Γ mfix :
    guard_annotation_lookup_agreement Σ.1 Σ'.1 ->
    guard_predicate Σ Γ mfix -> guard_predicate Σ' Γ mfix ;

  guard_eq_term_condition Σ Γ mfix mfix' idx :
    upto_names (tFixCoFix b mfix idx) (tFixCoFix b mfix' idx) ->
    guard_predicate Σ Γ mfix ->
    guard_predicate Σ Γ mfix' ;

  (* Stability along LOOKUP AGREEMENT rather than along [extends].  A guard
     condition reads the environment only to look declarations up, so it is
     stable under any environment that answers those lookups the same way and
     declares at least as much; every concrete checker satisfies that.  The
     weaker relation is what the ARITIES environments satisfy, and a constructor's
     type, its arguments and its indices are typed there, so weakening an
     [on_global_decl] needs the law at this shape.  [extends] does not do: its
     declaration component compares whole [lookup_globals] lists, and putting the
     same declaration in front of both sides makes the target's list at that name
     gain an entry. *)
  guard_extends_condition (Σ Σ':global_env_ext) Γ mfix :
    lookup_agree Σ.1 Σ'.1 ->
    guard_predicate Σ Γ mfix ->
    guard_predicate Σ' Γ mfix ;

  (* Finishing a block replaces its non-eliminable arity view with the
     checked declaration. The checker must not rely on the absence of its
     constructors while checking terms in the arity environment. *)
  guard_complete_condition (Σ : global_env_ext) kn md Γ mfix :
    declared_minductive Σ kn md ->
    guard_predicate (arities_env Σ kn md) Γ mfix ->
    guard_predicate Σ Γ mfix ;

  guard_context_cumulativity_condition `{checker_flags} Σ Γ Γ' mfix :
    All2_fold (cumul_decls (cumulSpec0 typing)
                (fun Σ => compare_sort Σ Conv) Σ) Γ' Γ ->
    guard_predicate Σ Γ mfix ->
    guard_predicate Σ Γ' mfix ;

  guard_subst_instance_condition `{checker_flags} Σ Γ mfix u univs :
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    guard_predicate Σ Γ mfix ->
    guard_predicate (Σ.1, univs) (subst_instance u Γ) (subst_instance_mfix mfix u) ;

  guard_inst_condition `{checker_flags} {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ mfix σ :
    Σ ;;; Γ ⊢ σ : Δ ->
    guard_predicate Σ Δ mfix ->
    guard_predicate Σ Γ (inst_mfix mfix σ) ;

  guard_rename_condition `{checker_flags} {pc : PositivityCriterion} P (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ mfix f :
    urenaming P Γ Δ f ->
    guard_predicate Σ Γ mfix ->
    guard_predicate Σ Δ (rename_mfix mfix f) ;

  (* Renaming global inductives along an injective [f]
     ([PCUICInductiveRenaming.rename_inductives_agree]): the target
     environment declares, at [f kn], the renamed block of every source block
     [kn], possibly with appended bodies preserving its uniform prefix. *)
  guard_rename_inductives_condition f (Σ Σ' : global_env) φ Γ mfix :
    rename_inductives_agree f Σ Σ' ->
    guard_predicate (Σ, φ) Γ mfix ->
    guard_predicate (Σ', φ) (nested_map_context f Γ) (map (nested_map_def f) mfix) ;

}.

(** The full specification packages separate Fix and CoFix evidence for the
    same guard parameter used by typing, and the laws of the obligations of
    guarded blocks ([PCUICGuardObligations.v]). No implementation is selected
    here. *)
Class GuardCheckerCorrect {cf : checker_flags} {gc : GuardChecker} := {
  fix_guard_correct : GuardFixCofixCorrect Fix (guard Fix);
  cofix_guard_correct : GuardFixCofixCorrect CoFix (guard CoFix);
  guard_obligations_correct :: GuardObligationsCorrect
}.

Definition guard_correct_kind {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (b : FixCoFix) :
    GuardFixCofixCorrect b (guard b) :=
  match b as kind return GuardFixCofixCorrect kind (guard kind) with
  | Fix => fix_guard_correct
  | CoFix => cofix_guard_correct
  end.

(** Compatibility projections retain the interface used by the metatheory. *)
Definition guard_term_reannotation {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (b : FixCoFix) :=
  @guard_term_reannotation_condition cf gc b (guard b) (guard_correct_kind b).
Arguments guard_term_reannotation {cf gc gcc} b.

Definition guard_environment_reannotation {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (b : FixCoFix) :=
  @guard_environment_reannotation_condition cf gc b (guard b) (guard_correct_kind b).
Arguments guard_environment_reannotation {cf gc gcc} b.

Definition guard_eq_term {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (b : FixCoFix) :=
  @guard_eq_term_condition cf gc b (guard b) (guard_correct_kind b).
Arguments guard_eq_term {cf gc gcc} b.

Definition guard_extends {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (b : FixCoFix) :=
  @guard_extends_condition cf gc b (guard b) (guard_correct_kind b).
Arguments guard_extends {cf gc gcc} b.

Definition guard_complete {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (b : FixCoFix) :=
  @guard_complete_condition cf gc b (guard b) (guard_correct_kind b).
Arguments guard_complete {cf gc gcc} b.

Definition guard_context_cumulativity {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {H : checker_flags} (b : FixCoFix) :=
  @guard_context_cumulativity_condition cf gc b (guard b) (guard_correct_kind b) H.
Arguments guard_context_cumulativity {cf gc gcc H} b.

Definition guard_subst_instance {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {H : checker_flags} (b : FixCoFix) :=
  @guard_subst_instance_condition cf gc b (guard b) (guard_correct_kind b) H.
Arguments guard_subst_instance {cf gc gcc H} b.

Definition guard_inst {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {H : checker_flags} {pc : PositivityCriterion} (b : FixCoFix) :=
  @guard_inst_condition cf gc b (guard b) (guard_correct_kind b) H pc.
Arguments guard_inst {cf gc gcc H pc} b Σ {wfΣ}.

Definition guard_rename {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} {H : checker_flags} {pc : PositivityCriterion} (b : FixCoFix) :=
  @guard_rename_condition cf gc b (guard b) (guard_correct_kind b) H pc.
Arguments guard_rename {cf gc gcc H pc} b P Σ {wfΣ}.

Definition guard_rename_inductives {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (b : FixCoFix) :=
  @guard_rename_inductives_condition cf gc b (guard b) (guard_correct_kind b).
Arguments guard_rename_inductives {cf gc gcc} b.

Definition fix_guard_eq_term `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_eq_term Fix.
Definition fix_guard_subst_instance `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_subst_instance Fix.
Definition fix_guard_complete `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_complete Fix.
Definition fix_guard_extends `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_extends Fix.
Definition fix_guard_context_cumulativity `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_context_cumulativity Fix.
Definition fix_guard_inst `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} := guard_inst Fix.
Definition fix_guard_rename `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} := guard_rename Fix.

Definition cofix_guard_eq_term `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_eq_term CoFix.
Definition cofix_guard_subst_instance `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_subst_instance CoFix.
Definition cofix_guard_complete `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_complete CoFix.
Definition cofix_guard_extends `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_extends CoFix.
Definition cofix_guard_context_cumulativity `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := guard_context_cumulativity CoFix.
Definition cofix_guard_inst `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} := guard_inst CoFix.
Definition cofix_guard_rename `{checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} := guard_rename CoFix.

(** ** Raised blocks (TO_REVIEW note 37)

    A raise lifts the type of a definition at its root and changes its
    sort, which the skeleton erases, so a raised block of a guarded block is
    guarded, and it has the same obligations ([guard_obligations_raise]). *)
Lemma up_def_skeleton s d : skeleton_def (up_def s d) = skeleton_def d.
Proof. reflexivity. Qed.

Lemma raised_mfix_skeleton mfix mfix' :
  raised_mfix mfix mfix' -> map skeleton_def mfix = map skeleton_def mfix'.
Proof.
  induction 1 as [|d d' l l' h _ IH]; cbn; [reflexivity|].
  f_equal; [|exact IH].
  destruct h as [-> | [s ->]]; [reflexivity|]. symmetry. exact (up_def_skeleton _ _).
Qed.

Lemma guard_raise {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    b (Σ : global_env_ext) Γ mfix mfix' :
  raised_mfix mfix mfix' -> guard b Σ Γ mfix -> guard b Σ Γ mfix'.
Proof. intros h. apply guard_term_reannotation, raised_mfix_skeleton, h. Qed.

(** A raised block of a guarded block is guarded, and its obligations are
    typed when those of the block are. *)
Lemma fix_guard_raise {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {P : fix_obligation -> Type} (Σ : global_env_ext) Γ mfix mfix' :
  raised_mfix mfix mfix' -> fix_guard Σ Γ mfix ->
  All P (guard_obligations Σ mfix) ->
  fix_guard Σ Γ mfix' × All P (guard_obligations Σ mfix').
Proof.
  intros hr hg hall. split; [exact (guard_raise Fix Σ Γ mfix mfix' hr hg)|].
  rewrite (guard_obligations_raise Σ Γ mfix mfix' hg hr). exact hall.
Qed.
