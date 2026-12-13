(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedDec ModelNestedShape.

(** * Nested blocks checked under the environment's constraints (run 260)

    [nested_okcb] is [nested_okgb] with the constraints [φ] of the
    environment and the earlier blocks [bf_of rest]: a free field may be an
    earlier inductive whose sort is below the block's, or propositional
    ([ModelNestedAuto.bndb]); levels are compared under [φ]
    ([ModelSatLvl.lvl_eqcb], [lvl_leqcb]).  The guard is [mono_sat] of the
    environment's constraints. *)

Module ModelNestedShapeC (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Import L.

Set Default Goal Selector "!".

(** ** Earlier recursive blocks (run 260)

    The first inductive declaration of a name in an environment, kept when
    its block is recursive: its types lie in the bound [bbnd] of the
    block. *)
Fixpoint ind_find (kn : kername) (decls : global_declarations) : option mutual_inductive_body :=
  match decls with
  | [] => None
  | (kn', InductiveDecl md) :: rest => if kn == kn' then Some md else ind_find kn rest
  | _ :: rest => ind_find kn rest
  end.

Definition bf_of (decls : global_declarations) (kn : kername) : option mutual_inductive_body :=
  match ind_find kn decls with
  | Some md => Some md
  | None => None
  end.

Lemma bf_of_ok decls kn md j idecl u w args : bf_of decls kn = Some md ->
  nth_error md.(ind_bodies) j = Some idecl ->
  block_noocc kn md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
  (genv_of decls).(g_ind) (mkInd kn j) u w args ⊂ bbnd md (subst_instance_valuation u w) j.
Proof.
  unfold bf_of. induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - exact IH.
  - unfold ind_of. cbn. destruct (kn == kn') eqn:e.
    + apply eqb_eq in e. subst kn'. intros h hj hc. injection h as e'. subst md'.
      unfold bbnd. rw hj. destruct (block_noocc kn md) eqn:hn.
      * destruct hc as [hc|hc]; [discriminate|]. intros x hx.
        apply ZFincomp in hx. destruct hx as [hx _]. apply ZFincomp in hx.
        destruct hx as [hx _]. unfold ind_carrier in hx. rw hc in hx. rw hc. exact hx.
      * intros x hx. apply ZFincomp in hx. rw hj in hx. exact (fstS hx).
    + exact IH.
Qed.


Definition nested_okcb (φ : UnivConstraintSet.t) (rest : global_declarations) kn mdecl : bool :=
  nested_okgb φ (bf_of rest) (cs_of rest) kn mdecl.

(** Under the environment's own constraints, with its earlier recursive
    blocks (run 260). *)
Theorem nested_shape_autoc {cf : checker_flags} univs retro rest kn mdecl :
  cont_okb ((kn, InductiveDecl mdecl) :: rest) -> nested_okcb (snd univs) rest kn mdecl ->
  GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.
Proof.
  apply nested_shape_gen.
  - intros w h. exact (h w (fun _ => eq_refl)).
  - intros kn' md j idecl u w args h. exact (bf_of_ok rest kn' md j idecl u w args h).
Qed.

Fixpoint nested_env_okcb (φ : UnivConstraintSet.t) (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (kn, InductiveDecl mdecl) :: rest =>
      supported_declb kn mdecl && sprop_elim_proofsb mdecl &&
      (plain_positivityb kn mdecl || nested_okcb φ rest kn mdecl) && nested_env_okcb φ rest
  | (_, ConstantDecl _) :: rest => nested_env_okcb φ rest
  end.

Theorem shape_env_autoc {cf : checker_flags} univs retro decls :
  cont_okb decls -> nested_env_okcb (snd univs) decls -> shape_env univs retro decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; [intros; exact I| |].
  - cbn. move=> /andP [_ hr] h. exact (IH hr h).
  - intros hc. have hr : cont_okb rest by (cbn in hc; move/andP: hc => [_ hr]; exact hr).
    cbn [nested_env_okcb shape_env]. move/andP => [/andP [/andP [hs hsp] hpn] hn].
    split; [|exact (IH hr hn)]. split; [exact (proj1 (supported_declb_spec _ _) hs)|].
    split; [|exact (proj1 (sprop_elim_proofsb_spec _) hsp)].
    move/orP: hpn => [hp|hp].
    + left. exact (proj1 (plain_positivityb_spec _ _) hp).
    + right. exact (nested_shape_autoc univs retro rest kn mdecl hc hp).
Qed.

Theorem env_model_wf_nestedc {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  cont_okb decls -> nested_env_okcb (snd univs) decls ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls hc hn hax.
  exact (env_model_wf_pos P univs retro decls comparison_positivity_sound hretro hval hu hdecls
    (shape_env_autoc univs retro decls hc hn) hax).
Qed.


End ModelNestedShapeC.
