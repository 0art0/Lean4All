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

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICInduction.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
From Stdlib Require Import ssreflect ssrbool.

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
Proof. by rewrite /mvp_rc_arg => ->. Qed.

Lemma mvp_strip_up_rc_arg Σ tg mt ui p a : mvp_strip_up (mvp_rc_arg Σ tg mt ui p a) = mvp_strip_up a.
Proof.
  rewrite /mvp_rc_arg. destruct (mvp_noup a); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [apply mvp_strip_up_rechain|reflexivity..].
Qed.

Lemma mvp_noup_rc_arg Σ tg mt ui p a : mvp_noup (mvp_rc_arg Σ tg mt ui p a) = mvp_noup a.
Proof.
  rewrite /mvp_rc_arg. destruct (mvp_noup a) eqn:e; [exact e|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [rewrite mvp_noup_rechain; exact e|exact e..].
Qed.

Lemma mvp_rc_arg_closed Σ tg mt ui p a M : closedn M (mvp_rc_arg Σ tg mt ui p a) = closedn M a.
Proof.
  rewrite /mvp_rc_arg. destruct (mvp_noup a); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [apply mvp_rechain_closed|reflexivity..].
Qed.
