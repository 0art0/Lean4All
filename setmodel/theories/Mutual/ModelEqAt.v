(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets
  ModelWfRec ConsistencySpec SupportedPositivity.

(** * Interpretation at one valuation (run 259)

    Split out of [ModelRecursive]: agreement of two environments at one
    valuation gives equal interpretations there. *)

Module ModelEqAt (Import Z : IZFU).
Include ModelWfRec.ModelWfRec Z.
Import L.

(** ** Interpretation at one valuation (run 259)

    [interp] never changes the valuation: two global interpretations that
    agree at the one valuation [v] (on every name and instance) interpret
    every term alike there. *)
Definition genv_eq_at (v : valuation) (g g' : genv) : SProp :=
  (forall c u, g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ∧
  (forall ind k u args, g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ∧
  (forall ind k u pv cv, g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv).

Lemma interp_eq_at_box g g' v t :
  genv_eq_at v g g' -> Box (forall γ, interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn in *; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u _)).
    apply map_eqS. solve_all. match goal with hB : Box _ |- _ => destruct hB as [h] end. constructor. now apply h.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u _)).
    apply map_eqS. solve_all. match goal with hB : Box _ |- _ => destruct hB as [h] end. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. match goal with hB : Box _ |- _ => destruct hB as [h] end. constructor. now apply h.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _)).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. exact (h γ).
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor.
      intros vals. exact (h _).
  - destruct IHt as [IHt]. exact (IHt γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ).
  - apply interp_native_ext. intros ctor arguments. now apply hk.
  - destruct IHt as [IHt]. first [exact (IHt γ) | apply IHt].
Qed.

Lemma interp_eq_at g g' v t γ : genv_eq_at v g g' -> interp g v γ t ≡ interp g' v γ t.
Proof. intros h. destruct (interp_eq_at_box g g' v t h) as [e]. exact (e γ). Qed.

Lemma tagree_eq_at g g' v T : genv_eq_at v g g' -> tagree g v g' v T.
Proof.
  intros h. induction T as [|d T IH]; cbn; [exact ttS|].
  split; [intros γ; exact (interp_eq_at _ _ _ _ γ h)|].
  destruct (decl_body d); [split; [intros γ; exact (interp_eq_at _ _ _ _ γ h)|exact IH]|exact IH].
Qed.

Lemma ind_agree_eq_at g g' v mdecl idecl : genv_eq_at v g g' -> ind_agree g v g' v mdecl idecl.
Proof.
  intros h. split; [exact (tagree_eq_at _ _ _ _ h)|].
  intros k cdecl _. split; [exact (tagree_eq_at _ _ _ _ h)|].
  intros γ. induction (cstr_indices cdecl) as [|t l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (interp_eq_at _ _ _ _ γ h) IH).
Qed.

End ModelEqAt.
