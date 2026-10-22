(* Distributed under the terms of the MIT license. *)
(** Turn recovery's semantic evidence into the instantiated comparisons needed
    by constant-environment transport. Squashed evidence stays squashed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICUnivSubst PCUICLiftSubst PCUICGlobalEnv PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICClosedTyp
  PCUICUnivSubstitutionTyp PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateConstantCompleteness
  PCUICConstantEnvironmentTransport.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition constant_semantic_data {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (old new : constant_body) : Type :=
  {s : sort &
    cumulSpec0 typing Σ [] Conv old.(cst_type) new.(cst_type) (tSort s) *
    match old.(cst_body), new.(cst_body) with
    | Some b, Some b' => cumulSpec0 typing Σ [] Conv b b' new.(cst_type)
    | None, None => unit
    | _, _ => False
    end}.

Lemma constant_semantic_data_from_agreement {cf : checker_flags} {gc : GuardChecker} Σ old new :
  constant_semantic_agreement Σ old new -> ∥ constant_semantic_data Σ old new ∥.
Proof.
  intros [s [[types] bodies]]. unfold constant_semantic_data.
  destruct old.(cst_body) as [b|]; destruct new.(cst_body) as [b'|];
    try contradiction.
  - destruct bodies as [bodies]. apply sq. exists s. exact (types, bodies).
  - apply sq. exists s. exact (types, tt).
Qed.

Lemma constant_empty_comparison_weaken {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ pb t v A (base : wf_local Σ Γ)
    (compared : cumulSpec0 typing Σ [] pb t v A) :
  cumulSpec0 typing Σ Γ pb t v A.
Proof.
  destruct (cumul_typing wfΣ _ _ _ _ _ compared) as [left right].
  pose proof (extended := weakening_cumulSpec0_0 (wfΣ := wfΣ)
    (Γ := []) (Γ' := Γ) ltac:(now rw app_context_nil_l) is_true_true compared).
  rw app_context_nil_l in extended. cbn in extended.
  rw (lift_closed _ _ _ (subject_closed (wfΣ := wfΣ) left))
     (lift_closed _ _ _ (subject_closed (wfΣ := wfΣ) right))
     (lift_closed _ _ _ (type_closed (wfΣ := wfΣ) left)) in extended.
  exact extended.
Qed.

Lemma constant_instance_agreement_from_data {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
    (Σ : global_env_ext) (wfΣ : wf Σ) kn old new
    (declared : declared_constant Σ kn new)
    (universes : new.(cst_universes) = old.(cst_universes))
    (data : constant_semantic_data (Σ.1, old.(cst_universes)) old new) :
  constant_instance_agreement Σ old new.
Proof.
  intros Γ u base consistent.
  destruct data as [s [types bodies]].
  rw -universes in types, bodies.
  pose proof (found := declared_constant_to_gen (wfΣ := wfΣ) declared).
  pose proof (instantiated := cumulSpec0_subst_instance_decl Σ [] Conv
    old.(cst_type) new.(cst_type) (tSort s) kn (ConstantDecl new) u
    wfΣ found types ltac:(cbn; now rw universes)).
  cbn in instantiated.
  exists (s@[u]). split.
  - exact (constant_empty_comparison_weaken wfΣ Γ _ _ _ _ base instantiated).
  - destruct old.(cst_body) as [b|]; destruct new.(cst_body) as [b'|];
      try contradiction; [|exact tt].
    pose proof (instantiated_body := cumulSpec0_subst_instance_decl Σ [] Conv
      b b' new.(cst_type) kn (ConstantDecl new) u
      wfΣ found bodies ltac:(cbn; now rw universes)).
    cbn in instantiated_body.
    exact (constant_empty_comparison_weaken wfΣ Γ _ _ _ _ base instantiated_body).
Qed.

Lemma constant_instance_agreement_from_recovery {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
    (Σ : global_env_ext) (wfΣ : wf Σ) kn old new
    (declared : declared_constant Σ kn new)
    (universes : new.(cst_universes) = old.(cst_universes))
    (agreement : constant_semantic_agreement (Σ.1, old.(cst_universes)) old new) :
  ∥ constant_instance_agreement Σ old new ∥.
Proof.
  destruct (constant_semantic_data_from_agreement _ _ _ agreement) as [data].
  apply sq. exact (constant_instance_agreement_from_data Σ wfΣ kn old new declared universes data).
Qed.

Definition constant_declaration_agreement {cf : checker_flags} {gc : GuardChecker} (Σ : global_env)
    (old new : kername * global_decl) : Type :=
  (old.1 = new.1) *
  match old.2, new.2 with
  | ConstantDecl cb, ConstantDecl cb' =>
      (cb'.(cst_universes) = cb.(cst_universes)) *
      constant_semantic_data (Σ, cb.(cst_universes)) cb cb'
  | InductiveDecl block, InductiveDecl block' => block = block'
  | _, _ => False
  end.

Lemma constant_declaration_agreement_lookup {cf : checker_flags} {gc : GuardChecker} Σ source target
    (paired : All2 (constant_declaration_agreement Σ) source target) kn old
    (found : lookup_global source kn = Some (ConstantDecl old)) :
  {new : constant_body &
    (lookup_global target kn = Some (ConstantDecl new)) *
    (new.(cst_universes) = old.(cst_universes)) *
    constant_semantic_data (Σ, old.(cst_universes)) old new}.
Proof.
  revert kn old found. induction paired as [|[name d] [name' d'] xs ys pair rest IH];
    intros kn old found; [discriminate found|].
  destruct pair as [names data]. cbn in names. subst name'.
  cbn [lookup_global fst snd] in found |- *.
  change ((if eq_kername kn name then Some d else lookup_global xs kn) = Some (ConstantDecl old)) in found.
  destruct (kn == name) eqn:same.
  - destruct d as [cb|block]; [|discriminate found]. injection found as <-.
    destruct d' as [cb'|block']; [|contradiction].
    exists cb'. destruct data as [universes agreement].
    exact ((eq_refl, universes), agreement).
  - destruct (IH kn old found) as [cb' [[lookup universes] agreement]].
    exists cb'. exact ((lookup, universes), agreement).
Qed.

Lemma constant_declaration_agreement_inductives {cf : checker_flags} {gc : GuardChecker} Σ source target
    (paired : All2 (constant_declaration_agreement Σ) source target) kn block :
  In (kn, InductiveDecl block) source -> In (kn, InductiveDecl block) target.
Proof.
  induction paired as [|[name d] [name' d'] xs ys pair rest IH];
    intros member; [contradiction|].
  destruct pair as [names data]. cbn in names. subst name'.
  destruct member as [head|tail]; [|right; now apply IH].
  injection head as name_equal decl_equal. subst name d.
  destruct d' as [cb'|block']; [contradiction|]. cbn in data. subst block'. now left.
Qed.

Lemma constant_declaration_agreement_inductive_lookups {cf : checker_flags} {gc : GuardChecker} Σ source target
    (paired : All2 (constant_declaration_agreement Σ) source target) kn :
  match lookup_global source kn with Some (InductiveDecl b) => Some b | _ => None end =
  match lookup_global target kn with Some (InductiveDecl b) => Some b | _ => None end.
Proof.
  induction paired as [|[name d] [name' d'] xs ys pair rest IH]; [reflexivity|].
  destruct pair as [names data]. cbn in names. subst name'.
  cbn [lookup_global fst snd]. destruct (kn == name); [|exact IH].
  destruct d as [cb|block]; destruct d' as [cb'|block']; try contradiction;
    [reflexivity|cbn in data; now subst block'].
Qed.

Lemma constant_semantic_data_weaken {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} Σ Σ' old new
    (wfΣ' : wf Σ') (extends : extends Σ Σ')
    (data : constant_semantic_data (Σ, old.(cst_universes)) old new) :
  constant_semantic_data (Σ', old.(cst_universes)) old new.
Proof.
  destruct data as [s [types bodies]]. exists s. split.
  - exact (weakening_env_cumulSpec0 _ _ _ _ _ _ types Σ' wfΣ' extends).
  - destruct old as [ty [body|] univs rel]; destruct new as [ty' [body'|] univs' rel'];
      cbn in bodies |- *; try contradiction; [|exact tt].
    exact (weakening_env_cumulSpec0 _ _ _ _ _ _ bodies Σ' wfΣ' extends).
Qed.

Theorem constant_environment_transport_from_recovery {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
    univs retro source target ud
    (source_wf : wf (mk_global_env univs source retro))
    (target_wf : wf (mk_global_env univs target retro))
    (paired : All2 (constant_declaration_agreement (mk_global_env univs target retro))
      source target)
    (accept_guard : forall (Σ : global_env_ext) kind Γ ds, guard kind Σ Γ ds) :
  (forall Γ t T, typing (mk_global_env univs source retro, ud) Γ t T ->
    typing (mk_global_env univs target retro, ud) Γ t T) *
  (forall Γ pb t v A, cumulSpec0 typing (mk_global_env univs source retro, ud) Γ pb t v A ->
    cumulSpec0 typing (mk_global_env univs target retro, ud) Γ pb t v A).
Proof.
  apply constant_env_typing_conversion_transport; try assumption.
  - intros kn block member.
    exact (constant_declaration_agreement_inductives _ _ _ paired kn block member).
  - intros kn. exact (constant_declaration_agreement_inductive_lookups _ _ _ paired kn).
  - intros kn old declared.
    pose proof (found := declared_constant_to_gen (wfΣ := source_wf) declared).
    destruct (constant_declaration_agreement_lookup _ _ _ paired kn old found)
      as [new [[lookup universes] data]].
    pose proof (member := lookup_global_Some_if_In _ _ _ lookup).
    exists new. split; [exact (member, universes)|].
    exact (constant_instance_agreement_from_data (mk_global_env univs target retro, ud)
      target_wf kn old new member universes data).
Qed.

Lemma constant_declaration_agreement_weaken {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} Σ Σ'
    (wfΣ' : wf Σ') (extension : extends Σ Σ') old new :
  constant_declaration_agreement Σ old new -> constant_declaration_agreement Σ' old new.
Proof.
  intros [names data]. split; [exact names|].
  destruct old as [name [cb|block]]; destruct new as [name' [cb'|block']];
    cbn in data |- *; try contradiction; [|exact data].
  destruct data as [universes agreement]. split; [exact universes|].
  exact (constant_semantic_data_weaken Σ Σ' cb cb' wfΣ' extension agreement).
Qed.

Lemma constant_declaration_agreement_fresh {cf : checker_flags} {gc : GuardChecker} Σ source target kn
    (paired : All2 (constant_declaration_agreement Σ) source target) :
  fresh_global kn source -> fresh_global kn target.
Proof.
  induction paired as [|[name d] [name' d'] xs ys pair rest IH]; intros fresh;
    [constructor|].
  inversion fresh; subst. destruct pair as [names data]. cbn in names. subst name'.
  constructor; [assumption|now apply IH].
Qed.
