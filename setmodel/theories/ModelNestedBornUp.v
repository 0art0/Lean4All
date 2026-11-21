(** * Run 99 (D98-1 (a')): the model reading of the lifted field view

    [nested_field_target_u] (NestedMvpBornUp.v) wraps a compiled field in
    [tUp s s'].  The model interpretation erases lifts ([interp] of
    [tUp _ _ A] is [interp] of [A]), so the lifted case reduces to the
    unlifted one:
    - [interp_nested_field_target_u];
    - [specialized_field_interpretation_monotone_u]: the run-1 monotonicity
      theorem ([specialized_field_interpretation_monotone]) for the
      underlying view [nfu_view w].
    No new hypothesis; the model files are unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelRecursive NestedMutualSyntax NestedMutualDeclarations
  ModelNestedSyntax NestedMvpBornUp.
Module ModelNestedBornUp (Import Z : IZFU).
Module Import S := ModelNestedSyntax.ModelNestedSyntax Z.
Import S.M.

Lemma interp_nested_field_target_u g v γ owner u o w :
  interp g v γ (nested_field_target_u owner u o w) = interp g v γ (nested_field_target owner u o (nfu_view w)).
Proof. now destruct w. Qed.

Theorem specialized_field_interpretation_monotone_u source target md originals (Σ : global_env_ext) Γ w
  (valid : nested_field_valid source target md originals Γ (nfu_view w)) g bound R R' :
  fam_le R R' -> forall v env,
  interp (gfam g target bound R) v env (nested_field_target_u target (abstract_ind_instance md) originals w) ⊂
  interp (gfam g target bound R') v env (nested_field_target_u target (abstract_ind_instance md) originals w).
Proof.
  intros hle v env. rewrite !interp_nested_field_target_u.
  exact (specialized_field_interpretation_monotone source target md originals Σ Γ _ valid g bound R R' hle v env).
Qed.
End ModelNestedBornUp.
