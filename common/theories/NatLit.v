(* Distributed under the terms of the MIT license. *)
(** * Natural number literals

    The carrier of the kernel's natural number literals (Lean's [natVal]),
    the operations Lean's kernel accelerates on them
    ([type_checker.cpp]: [g_nat_add] ... [g_nat_shiftRight], [reduce_nat]),
    and the size caps under which it accelerates them
    ([g_nat_max_size], [check_nat_size], [get_count_arg]).

    [natlit] wraps [N]; every operation is defined through [to_N], so its
    meaning is the one of the [N] operation.  The extraction
    ([pipeline/NatLitExtract.v], loaded by [pipeline/Driver.v]) realizes [natlit] by Zarith's [Z.t] and each of
    [to_N of_N succ add sub mul div modulo gcd land lor lxor shiftl shiftr
    pow eqb leb pred_view bits] by the corresponding Zarith function
    ([pipeline/natlit_glue.ml]); that realization is trusted, and checked
    against the plain extraction of this file by
    [pipeline/natlit_tests.ml].

    [nat_op_checked] evaluates the size guards on [bits] in Rocq first and
    declines ([None]) when the result could exceed [nat_max_bits]. This
    module supplies the carrier and its operation specifications; literal
    AST nodes and checker integration are separate developments. *)
From Stdlib Require Import NArith.
From Equations.Prop Require Import Classes EqDecInstances.
From MetaRocq.Utils Require Import ReflectEq.
Local Open Scope bool_scope.

Local Unset Allow StrictProp.

Inductive natlit : Set := NatLit (n : N).

Definition to_N (x : natlit) : N := match x with NatLit n => n end.
Definition of_N (n : N) : natlit := NatLit n.

Lemma NatLit_inj n m : NatLit n = NatLit m -> n = m.
Proof. now intros [= ->]. Qed.

Lemma to_N_of_N n : to_N (of_N n) = n.
Proof. reflexivity. Qed.

Lemma of_N_to_N x : of_N (to_N x) = x.
Proof. now destruct x. Qed.

Lemma to_N_inj x y : to_N x = to_N y -> x = y.
Proof. destruct x, y; cbn; now intros ->. Qed.

(** ** Operations *)

Definition succ (a : natlit) : natlit := of_N (N.succ (to_N a)).
Definition add (a b : natlit) : natlit := of_N (N.add (to_N a) (to_N b)).
Definition sub (a b : natlit) : natlit := of_N (N.sub (to_N a) (to_N b)).
Definition mul (a b : natlit) : natlit := of_N (N.mul (to_N a) (to_N b)).
Definition div (a b : natlit) : natlit := of_N (N.div (to_N a) (to_N b)).
Definition modulo (a b : natlit) : natlit := of_N (N.modulo (to_N a) (to_N b)).
Definition gcd (a b : natlit) : natlit := of_N (N.gcd (to_N a) (to_N b)).
Definition land (a b : natlit) : natlit := of_N (N.land (to_N a) (to_N b)).
Definition lor (a b : natlit) : natlit := of_N (N.lor (to_N a) (to_N b)).
Definition lxor (a b : natlit) : natlit := of_N (N.lxor (to_N a) (to_N b)).
Definition shiftl (a b : natlit) : natlit := of_N (N.shiftl (to_N a) (to_N b)).
Definition shiftr (a b : natlit) : natlit := of_N (N.shiftr (to_N a) (to_N b)).
Definition pow (a b : natlit) : natlit := of_N (N.pow (to_N a) (to_N b)).
Definition eqb (a b : natlit) : bool := N.eqb (to_N a) (to_N b).
Definition leb (a b : natlit) : bool := N.leb (to_N a) (to_N b).

(** The predecessor view: [None] on [0], [Some n] on [n + 1].  Not an
    accelerated operation (Lean does not accelerate [Nat.pred]); it reads a
    literal as [Nat.zero] or [Nat.succ] of a literal. *)
Definition pred_view (a : natlit) : option natlit :=
  match to_N a with
  | N0 => None
  | Npos p => Some (of_N (Pos.pred_N p))
  end.

(** The number of binary digits ([0] for [0]). *)
Definition bits (a : natlit) : N := N.size (to_N a).

Lemma to_N_succ a : to_N (succ a) = N.succ (to_N a). Proof. reflexivity. Qed.
Lemma to_N_add a b : to_N (add a b) = N.add (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_sub a b : to_N (sub a b) = N.sub (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_mul a b : to_N (mul a b) = N.mul (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_div a b : to_N (div a b) = N.div (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_modulo a b : to_N (modulo a b) = N.modulo (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_gcd a b : to_N (gcd a b) = N.gcd (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_land a b : to_N (land a b) = N.land (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_lor a b : to_N (lor a b) = N.lor (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_lxor a b : to_N (lxor a b) = N.lxor (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_shiftl a b : to_N (shiftl a b) = N.shiftl (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_shiftr a b : to_N (shiftr a b) = N.shiftr (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma to_N_pow a b : to_N (pow a b) = N.pow (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma eqb_spec' a b : eqb a b = N.eqb (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma leb_spec' a b : leb a b = N.leb (to_N a) (to_N b). Proof. reflexivity. Qed.
Lemma bits_spec a : bits a = N.size (to_N a). Proof. reflexivity. Qed.

Lemma eqb_eq a b : eqb a b = true <-> a = b.
Proof.
  unfold eqb. rewrite N.eqb_eq. split; [apply to_N_inj|now intros ->].
Qed.

#[global, program] Instance reflect_natlit : ReflectEq natlit := { eqb := eqb }.
Next Obligation.
  destruct (eqb x y) eqn:e; constructor.
  - now apply eqb_eq.
  - intros ->. assert (eqb y y = true) by now apply eqb_eq. congruence.
Qed.

Lemma pred_view_zero : pred_view (of_N 0) = None.
Proof. reflexivity. Qed.

Lemma pred_view_succ a : pred_view (succ a) = Some a.
Proof.
  destruct a as [n]; unfold pred_view, succ; cbn.
  destruct (N.succ n) eqn:e; [now destruct n|].
  f_equal. unfold of_N; f_equal.
  rewrite <- (N.pred_succ n), e. now destruct p.
Qed.

Lemma pred_view_spec a :
  match pred_view a with
  | None => a = of_N 0
  | Some b => a = succ b
  end.
Proof.
  destruct a as [[|p]]; cbn; [reflexivity|].
  unfold succ, of_N; cbn. f_equal.
  rewrite N.succ_pos_pred. reflexivity.
Qed.

(** ** Size caps

    Lean's kernel refuses to build a literal of more than [g_nat_max_size]
    bytes (128 MB, i.e. [2^30] bits) and refuses counts ([pow]'s exponent,
    [shiftLeft]'s amount) of [2^32] or more. *)
Definition nat_max_bits : N := 2 ^ 30.
Definition nat_max_count : natlit := of_N (2 ^ 32).

Definition fits (a : natlit) : bool := N.leb (bits a) nat_max_bits.

(** ** The accelerated binary operations

    Lean's [Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq
    Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight].  [Nat.succ]
    is the constructor, not an operation: its cap is [succ_checked]. *)
Inductive nat_op : Set :=
  | NatAdd | NatSub | NatMul | NatPow | NatGcd | NatMod | NatDiv
  | NatBeq | NatBle | NatLand | NatLor | NatXor | NatShiftLeft | NatShiftRight.
Derive NoConfusion for nat_op.
Definition nat_op_eqdec (x y : nat_op) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
#[global] Instance nat_op_EqDec : Classes.EqDec nat_op := nat_op_eqdec.
#[global] Instance reflect_nat_op : ReflectEq nat_op := EqDec_ReflectEq nat_op.

Inductive nat_result : Set := RNat (n : natlit) | RBool (b : bool).

(** The unguarded meaning of an operation. *)
Definition nat_op_eval (op : nat_op) (a b : natlit) : nat_result :=
  match op with
  | NatAdd => RNat (add a b)
  | NatSub => RNat (sub a b)
  | NatMul => RNat (mul a b)
  | NatPow => RNat (pow a b)
  | NatGcd => RNat (gcd a b)
  | NatMod => RNat (modulo a b)
  | NatDiv => RNat (div a b)
  | NatBeq => RBool (eqb a b)
  | NatBle => RBool (leb a b)
  | NatLand => RNat (land a b)
  | NatLor => RNat (lor a b)
  | NatXor => RNat (lxor a b)
  | NatShiftLeft => RNat (shiftl a b)
  | NatShiftRight => RNat (shiftr a b)
  end.

(** [Nat.succ] of a literal, under Lean's cap ([reduce_nat], succ case). *)
Definition succ_checked (a : natlit) : option natlit :=
  if N.ltb (bits a) nat_max_bits then Some (succ a) else None.

(** The guarded evaluation.  All guards are computed on [bits] and on
    comparisons of literals, before the operation runs:
    - [add], [mul]: [bits a + bits b <= nat_max_bits] (sufficient for the
      result to fit; Lean checks the result);
    - [pow]: exponent [< 2^32] ([get_count_arg]) and
      [max 64 (bits a) * k <= nat_max_bits] ([reduce_pow]);
    - [shiftLeft]: amount [< 2^32] and [bits a + k <= nat_max_bits];
    - [shiftRight]: an amount of at least [bits a] gives [0] without running
      the shift;
    - the others never grow their operands and are not guarded. *)
Definition nat_op_checked (op : nat_op) (a b : natlit) : option nat_result :=
  match op with
  | NatAdd =>
    if N.leb (bits a + bits b) nat_max_bits then Some (RNat (add a b)) else None
  | NatMul =>
    if N.leb (bits a + bits b) nat_max_bits then Some (RNat (mul a b)) else None
  | NatPow =>
    if negb (leb nat_max_count b) && N.leb (N.max 64 (bits a) * to_N b) nat_max_bits
    then Some (RNat (pow a b)) else None
  | NatShiftLeft =>
    if negb (leb nat_max_count b) && N.leb (bits a + to_N b) nat_max_bits
    then Some (RNat (shiftl a b)) else None
  | NatShiftRight =>
    if leb (of_N (bits a)) b then Some (RNat (of_N 0)) else Some (RNat (shiftr a b))
  | op => Some (nat_op_eval op a b)
  end.

Lemma shiftr_large a b : N.le (bits a) (to_N b) -> shiftr a b = of_N 0.
Proof.
  destruct a as [n], b as [k]. unfold bits, shiftr; cbn. intros hle.
  unfold of_N; f_equal.
  destruct n as [|p]; [apply N.shiftr_0_l|].
  apply N.shiftr_eq_0.
  rewrite N.size_log2 in hle by discriminate. apply N.lt_le_trans with (2 := hle).
  apply N.lt_succ_diag_r.
Qed.

Lemma nat_op_checked_spec op a b r :
  nat_op_checked op a b = Some r -> r = nat_op_eval op a b.
Proof.
  destruct op; cbn; try (now intros [= <-]);
    repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
    try discriminate; intros [= <-]; try reflexivity.
  (* shiftRight by at least [bits a] *)
  f_equal. symmetry. apply shiftr_large.
  match goal with h : leb _ _ = true |- _ => unfold leb in h; apply N.leb_le in h; exact h end.
Qed.

Lemma succ_checked_spec a r : succ_checked a = Some r -> r = succ a.
Proof. unfold succ_checked. destruct N.ltb; congruence. Qed.
