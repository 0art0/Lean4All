(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICInduction.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

(* ---- run 212: merged from NestedMvpRechain.v ---- *)
Module NestedMvpRechain.
(** * Run 104 (D103-1): a lift chain whose sorts are all recomputed

    [mvp_rechain c u t] rebuilds every sort of the lift chain heading [t]:
    the innermost lift goes from [c] (the declared sort of the lifted
    inductive, at its instance) to [u] (the declared sort of the parameter
    the argument fills), and each outer lift goes from [u] to [u].  The
    shape is kept (same number of lifts, same core), so the structural
    facts used by the gate ([mvp_strip_up], [mvp_noup], closedness) carry
    over unchanged; [ModelNestedRechain] shows the model reading is
    unchanged too.  Every lift it builds still has to pass the oracle
    ([mvp_upb c u], [mvp_upb u u]); nothing here is trusted.

    [mvp_rc_arg] picks [c] and [u] decidably: [u] when the parameter type
    is a sort, [c] when the core is an inductive found in the target block
    or in the environment; otherwise the argument is returned unchanged.
    Not wired into a gate arm (see the run 104 RESUME block). *)

Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICInduction.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

Fixpoint mvp_rechain (c u : sort) (t : term) : term :=
  match t with
  | tUp _ _ b => if mvp_noup b then tUp c u b else tUp u u (mvp_rechain c u b)
  | _ => t
  end.

Lemma mvp_rechain_noup c u x : mvp_noup x = true -> mvp_rechain c u x = x.
Proof. by destruct x. Qed.

Lemma mvp_noup_rechain c u x : mvp_noup (mvp_rechain c u x) = mvp_noup x.
Proof. destruct x; try reflexivity. cbn [mvp_rechain]. by match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end. Qed.

Lemma mvp_strip_up_rechain c u x : mvp_strip_up (mvp_rechain c u x) = mvp_strip_up x.
Proof.
  induction x; try reflexivity. cbn [mvp_rechain].
  match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end; cbn [mvp_strip_up]; [reflexivity|assumption].
Qed.

Lemma mvp_rechain_closed c u x M : closedn M (mvp_rechain c u x) = closedn M x.
Proof.
  induction x in M |- *; try reflexivity. cbn [mvp_rechain].
  match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end; cbn; [reflexivity|]. auto.
Qed.

(** The declared sort of an inductive core, at its instance: in the target
    block [mt] when the name is [tg], in [Σ] otherwise. *)
Definition mvp_rc_src (Σ : global_declarations) (tg : kername) (mt : mutual_inductive_body) (x : term) : option sort :=
  match x with
  | tInd ind ui _ =>
    if ind.(inductive_mind) == tg
    then option_map (fun b => subst_instance ui b.(ind_sort)) (nth_error mt.(ind_bodies) ind.(inductive_ind))
    else match lookup_global Σ ind.(inductive_mind) with
         | Some (InductiveDecl cmd) => option_map (fun b => subst_instance ui b.(ind_sort)) (nth_error cmd.(ind_bodies) ind.(inductive_ind))
         | _ => None
         end
  | _ => None
  end.

(** The declared sort of the parameter [p], at the container instance. *)
Definition mvp_rc_tgt (ui : Instance.t) (p : context_decl) : option sort :=
  match subst_instance ui p.(decl_type) with tSort u => Some u | _ => None end.

Definition mvp_rc_arg (Σ : global_declarations) (tg : kername) (mt : mutual_inductive_body)
  (ui : Instance.t) (p : context_decl) (a : term) : term :=
  if mvp_noup a then a else
  match mvp_rc_src Σ tg mt (mvp_strip_up a), mvp_rc_tgt ui p with
  | Some c, Some u => mvp_rechain c u a
  | _, _ => a
  end.

Lemma mvp_rc_arg_noup Σ tg mt ui p a : mvp_noup a = true -> mvp_rc_arg Σ tg mt ui p a = a.
Proof. by rw /mvp_rc_arg => ->. Qed.

Lemma mvp_strip_up_rc_arg Σ tg mt ui p a : mvp_strip_up (mvp_rc_arg Σ tg mt ui p a) = mvp_strip_up a.
Proof.
  rw /mvp_rc_arg. destruct (mvp_noup a); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [apply mvp_strip_up_rechain|reflexivity..].
Qed.

Lemma mvp_noup_rc_arg Σ tg mt ui p a : mvp_noup (mvp_rc_arg Σ tg mt ui p a) = mvp_noup a.
Proof.
  rw /mvp_rc_arg. destruct (mvp_noup a) eqn:e; [exact e|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [rw mvp_noup_rechain; exact e|exact e..].
Qed.

Lemma mvp_rc_arg_closed Σ tg mt ui p a M : closedn M (mvp_rc_arg Σ tg mt ui p a) = closedn M a.
Proof.
  rw /mvp_rc_arg. destruct (mvp_noup a); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [apply mvp_rechain_closed|reflexivity..].
Qed.
End NestedMvpRechain.

(* ---- run 212: host file NestedMvpRechainD.v ---- *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint.
Require MetaRocq.SetModel.ModelSets MetaRocq.SetModel.ModelPCUICLemmas MetaRocq.SetModel.ModelInterp.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.PCUIC.Syntax.PCUICInduction.
(** * Run 105 (item 2, C5): re-chaining the lift chains under binders

    [mvp_rcd t] walks [t] through products, abstractions, let-ins,
    applications and the arguments of inductive and constructor nodes, and
    in every chain of two lifts [tUp s s' (tUp c _ b)] it replaces the
    target of the inner lift by the source [s] of the outer one: the outer
    source is the reference.  Only the sort annotations of lifts change, so
    the shape and the core of every chain are kept and the model reading is
    unchanged ([ModelNestedRechainD.tau_interp_rcd]); every lift it builds
    still has to be accepted by the checker ([mvp_upb c s] for the inner
    lift).  Nothing here is trusted.  Not wired into a gate arm. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICInduction PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
Import NestedMvpRechainD.NestedMvpRechain.
From Stdlib Require Import ssreflect ssrbool.

Fixpoint mvp_rcd (t : term) : term :=
  match t with
  | tProd na s1 s2 A B => tProd na s1 s2 (mvp_rcd A) (mvp_rcd B)
  | tLambda na s1 s2 A B u => tLambda na s1 s2 (mvp_rcd A) (mvp_rcd B) (mvp_rcd u)
  | tLetIn na s b B u T => tLetIn na s (mvp_rcd b) (mvp_rcd B) (mvp_rcd u) (mvp_rcd T)
  | tApp na sA sB A B f a => tApp na sA sB (mvp_rcd A) (mvp_rcd B) (mvp_rcd f) (mvp_rcd a)
  | tInd i u args => tInd i u (map mvp_rcd args)
  | tConstruct i k u args => tConstruct i k u (map mvp_rcd args)
  | tUp s s' A =>
    match mvp_rcd A with
    | tUp c _ b => tUp s s' (tUp c s b)
    | A' => tUp s s' A'
    end
  | _ => t
  end.

(** The argument transformation of the measurement: re-chain under binders,
    then the top chain at the declared sorts ([mvp_rc_arg]). *)
Definition mvp_rcd_arg (Σ : global_declarations) (tg : kername) (mt : mutual_inductive_body)
  (ui : Instance.t) (p : context_decl) (a : term) : term :=
  mvp_rc_arg Σ tg mt ui p (mvp_rcd a).

Lemma mvp_rcd_closed t M : closedn M (mvp_rcd t) = closedn M t.
Proof.
  induction t in M |- * using term_forall_list_ind; cbn [mvp_rcd]; try reflexivity.
  - cbn. now rw IHt1 IHt2.
  - cbn. now rw IHt1 IHt2 IHt3.
  - cbn. now rw IHt1 IHt2 IHt3 IHt4.
  - cbn. now rw IHt1 IHt2 IHt3 IHt4.
  - cbn. rw forallb_map. apply All_forallb_eq_forallb with (1 := X). intros x h. apply h.
  - cbn. rw forallb_map. apply All_forallb_eq_forallb with (1 := X). intros x h. apply h.
  - specialize (IHt M). cbn. rw -IHt. destruct (mvp_rcd t); reflexivity.
Qed.

(* ---- run 212: merged from ModelNestedRechain.v ---- *)
Module ModelNestedRechain.
(** * Run 104: the recomputed lift chain has the same model reading

    [interp] of [tUp _ _ A] is [interp] of [A], so [mvp_rechain] and
    [mvp_rc_arg] are transparent to the model. *)

Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.ModelSets MetaRocq.SetModel.ModelPCUICLemmas MetaRocq.SetModel.ModelInterp MetaRocq.SetModel.Nested.NestedMvpIContainer NestedMvpRechainD.NestedMvpRechain.

Module ModelNestedRechain (Import Z : IZFU).
Module Import M := ModelInterp.ModelInterp Z.

Lemma tau_interp_rechain gg vv EE c u x : interp gg vv EE (mvp_rechain c u x) ≡ interp gg vv EE x.
Proof.
  induction x; cbn [mvp_rechain]; try reflexivity.
  match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end; [reflexivity|assumption].
Qed.

Lemma tau_interp_rc_arg gg vv EE Σ tg mt ui p a : interp gg vv EE (mvp_rc_arg Σ tg mt ui p a) ≡ interp gg vv EE a.
Proof.
  rw /mvp_rc_arg. destruct (mvp_noup a); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [apply tau_interp_rechain|reflexivity..].
Qed.

End ModelNestedRechain.

(* ---- run 211: merged from ModelNestedRechainD.v ---- *)
(** * Run 105: the model reading ignores the re-chaining under binders

    [mvp_rcd] only rewrites sort annotations of lifts, which [interp]
    ignores ([tUp _ _ A] reads as [A]). *)

Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICInduction.
Import Stdlib.ssr.ssreflect.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.ModelSets MetaRocq.SetModel.ModelPCUICLemmas MetaRocq.SetModel.ModelInterp MetaRocq.SetModel.Nested.NestedMvpIContainer NestedMvpRechainD.NestedMvpRechain.

Module ModelNestedRechainD (Import Z : IZFU).
Module Import M := ModelInterp.ModelInterp Z.

Lemma tau_interp_rcd_box gg vv t : Box (forall EE, interp gg vv EE (mvp_rcd t) ≡ interp gg vv EE t).
Proof.
  induction t using term_forall_list_ind; constructor; intros EE; cbn [mvp_rcd]; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2]. cbn.
    destruct Sort.is_propositional.
    + apply propPi_ext; [apply IHt1|intros a _; apply IHt2].
    + apply setPi_ext; [apply IHt1|intros a _; apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn.
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [apply IHt1|intros a _; apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn.
    refine (trans (IHt3 _) _). apply interp_ext. intros [|j]; [apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4]. cbn.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 EE) (IHt4 EE)).
  - cbn. rw map_map. apply fequal. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h EE).
  - cbn. rw map_map. apply fequal. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h EE).
  - destruct IHt as [IHt]. specialize (IHt EE).
    destruct (mvp_rcd t); exact IHt.
Qed.

Lemma tau_interp_rcd gg vv EE t : interp gg vv EE (mvp_rcd t) ≡ interp gg vv EE t.
Proof. destruct (tau_interp_rcd_box gg vv t) as [h]. exact (h EE). Qed.

Lemma tau_interp_rcd_arg gg vv EE Σ tg mt ui p a :
  interp gg vv EE (mvp_rcd_arg Σ tg mt ui p a) ≡ interp gg vv EE a.
Proof.
  rw /mvp_rcd_arg. refine (trans _ (tau_interp_rcd gg vv EE a)).
  rw /mvp_rc_arg. destruct (mvp_noup (mvp_rcd a)); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up (mvp_rcd a))) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; try reflexivity.
  generalize (mvp_rcd a) as x. intros x.
  induction x; cbn [mvp_rechain]; try reflexivity.
  match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end; [reflexivity|assumption].
Qed.

End ModelNestedRechainD.
End ModelNestedRechain.
