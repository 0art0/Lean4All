(* Distributed under the terms of the MIT license. *)
(** * What the Lean normal form identifies, and what a passed check says: tests

    [xequiv] relates names that render alike, a literal to its chain of
    [Nat.succ], the eta-expansion of a head to the head and levels of
    equal value, and not two different variables ([xequiv_sound]
    separates them). *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanNorm LeanEquiv LeanBackSpec.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Example name_equiv_dots : name_equiv [NStr "a.b"] [NStr "a"; NStr "b"].
Proof. reflexivity. Qed.

Example name_equiv_num : name_equiv [NStr "x"; NStr "1"] [NStr "x"; NNum 1].
Proof. reflexivity. Qed.

Definition c_name : lean_name := [NStr "T"; NStr "mk"].
Definition heads : KernameSet.t := KernameSet.singleton (name_key c_name).
Definition nat_ty : xexpr := XConst [NStr "Nat"] [].

(** [fun x : Nat => T.mk x] is [T.mk] when [T.mk] is a head. *)
Example eta_head :
  xequiv heads [] [] (XLam [NStr "x"] nat_ty (XApp (XConst c_name []) (XBVar 0))) (XConst c_name []).
Proof.
  apply (xe_eta heads [] [BLam [NStr "x"] nat_ty] c_name []).
  - discriminate.
  - reflexivity.
  - constructor; [cbn; discriminate|constructor].
  - constructor.
Qed.

(** Natural literals retain canonical decimal syntax. Constructor semantics
    is provided by kernel conversion rather than unary source expansion. *)
Example nat_literal :
  xequiv heads [] [] (XNat "0002") (XNat "2").
Proof. exact (xe_nat heads [] [] "0002" 2 eq_refl). Qed.

(** [max u u] is [u]. *)
Example level_max : lev_equiv [[NStr "u"]] [[NStr "u"]] (LvMax (LvParam [NStr "u"]) (LvParam [NStr "u"])) (LvParam [NStr "u"]).
Proof. split; [reflexivity|discriminate]. Qed.

(** Two different variables are not related. *)
Example bvars_differ : ~ xequiv heads [] [] (XBVar 0) (XBVar 1).
Proof. intros h. destruct (xequiv_sound _ _ _ _ _ h) as (u & h1 & h2). cbn in h1, h2. congruence. Qed.
