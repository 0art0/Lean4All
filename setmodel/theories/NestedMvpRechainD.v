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
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpRechain.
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
  - cbn. now rewrite IHt1 IHt2.
  - cbn. now rewrite IHt1 IHt2 IHt3.
  - cbn. now rewrite IHt1 IHt2 IHt3 IHt4.
  - cbn. now rewrite IHt1 IHt2 IHt3 IHt4.
  - cbn. rewrite forallb_map. apply All_forallb_eq_forallb with (1 := X). intros x h. apply h.
  - cbn. rewrite forallb_map. apply All_forallb_eq_forallb with (1 := X). intros x h. apply h.
  - specialize (IHt M). cbn. rewrite -IHt. destruct (mvp_rcd t); reflexivity.
Qed.
