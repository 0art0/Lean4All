(* Distributed under the terms of the MIT license. *)
(** Explicit compatibility assumption for Lean's old accessibility equation.
    This changes the input theory: it does not verify the old proof and does
    not add a conversion rule. The public checker still checks the axiom's
    translated type. Only the exact standard signature (up to binder names
    and universe-parameter names) is admitted by the opt-in entry point. *)
From Stdlib Require Import List Bool NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanNorm.
Import ListNotations.
Local Open Scope bs_scope.

Definition accessibility_equation_name := [NStr "WellFounded"; NStr "fixF_eq"].
Fixpoint accessibility_erase_binder_names (e : xexpr) : xexpr :=
 match e with
 | XApp f a => XApp (accessibility_erase_binder_names f) (accessibility_erase_binder_names a)
 | XLam _ a b => XLam [] (accessibility_erase_binder_names a) (accessibility_erase_binder_names b)
 | XPi _ a b => XPi [] (accessibility_erase_binder_names a) (accessibility_erase_binder_names b)
 | XLet _ a v b => XLet [] (accessibility_erase_binder_names a)
     (accessibility_erase_binder_names v) (accessibility_erase_binder_names b)
 | XProj n i a => XProj n i (accessibility_erase_binder_names a)
 | _ => e
 end.

(** Lean 4.34's polymorphic [WellFounded.fixF_eq] signature:
    [forall alpha r C F x hx, fixF F x hx =
       F x (fun y hy => fixF F y (Acc.inv hx hy))].
    No proof body participates in this schema. *)
Definition accessibility_apps (f : xexpr) (args : list xexpr) := fold_left XApp args f.
Definition accessibility_equation_type (u v : lean_name) : xexpr :=
 XPi [] (XSort (LvParam u))
  (XPi [] (XPi [] (XBVar 0)
      (XPi [] (XBVar 1)
        (XSort (LvZero))))
    (XPi [] (XPi [] (XBVar 1)
        (XSort (LvParam v)))
      (XPi [] (XPi [] (XBVar 2)
          (XPi [] (XPi [] (XBVar 3)
              (XPi [] (accessibility_apps (XBVar 3) [(XBVar 0); (XBVar 1)])
                (accessibility_apps (XBVar 3) [(XBVar 1)])))
            (accessibility_apps (XBVar 2) [(XBVar 1)])))
        (XPi [] (XBVar 3)
          (XPi [] (accessibility_apps (XConst [NStr "Acc"] [(LvParam u)]) [(XBVar 4); (XBVar 3); (XBVar 0)])
            (accessibility_apps (XConst [NStr "Eq"] [(LvParam v)]) [(accessibility_apps (XBVar 3) [(XBVar 1)]); (accessibility_apps (XConst [NStr "WellFounded"; NStr "fixF"] [(LvParam u); (LvParam v)]) [(XBVar 5); (XBVar 4); (XBVar 3); (XBVar 2); (XBVar 1); (XBVar 0)]); (accessibility_apps (XBVar 2) [(XBVar 1); (XLam [] (XBVar 5)
                  (XLam [] (accessibility_apps (XBVar 5) [(XBVar 0); (XBVar 2)])
                    (accessibility_apps (XConst [NStr "WellFounded"; NStr "fixF"] [(LvParam u); (LvParam v)]) [(XBVar 7); (XBVar 6); (XBVar 5); (XBVar 4); (XBVar 1); (accessibility_apps (XConst [NStr "Acc"; NStr "inv"] [(LvParam u)]) [(XBVar 7); (XBVar 6); (XBVar 3); (XBVar 1); (XBVar 2); (XBVar 0)])])))])])))))).
Definition accessibility_equation_shape c :=
 match c.(xc_univs) with
 | [u;v] => negb (name_eqb u v) &&
   xexpr_eqb (accessibility_erase_binder_names c.(xc_type)) (accessibility_equation_type u v)
 | _ => false
 end.
Definition accessibility_assume_declaration d : ires xdecl :=
 match d with
 | XDConst c =>
   if name_eqb c.(xc_name) accessibility_equation_name then
     if c.(xc_theorem) && accessibility_equation_shape c then
       IOk (XDConst {| xc_name := c.(xc_name); xc_univs := c.(xc_univs);
         xc_type := c.(xc_type); xc_body := None; xc_theorem := true; xc_irreducible := false |})
     else IReject "fixF_eq compatibility assumption: unexpected theorem signature"
   else IOk d
 | _ => IOk d
 end.

Lemma accessibility_assume_signature c c' :
 accessibility_assume_declaration (XDConst c) = IOk (XDConst c') ->
 c'.(xc_name) = c.(xc_name) /\ c'.(xc_univs) = c.(xc_univs) /\
 c'.(xc_type) = c.(xc_type).
Proof.
 unfold accessibility_assume_declaration.
 destruct (name_eqb _ _); [destruct (xc_theorem c && accessibility_equation_shape c)|];
   intro same; try discriminate; injection same as <-; repeat split; reflexivity.
Qed.
Lemma accessibility_assume_other d :
 (match d with XDConst c => name_eqb c.(xc_name) accessibility_equation_name | _ => false end) = false ->
 accessibility_assume_declaration d = IOk d.
Proof. destruct d; cbn; try reflexivity. intro other. now rewrite other. Qed.
Lemma accessibility_assume_bodyless c c' :
 name_eqb c.(xc_name) accessibility_equation_name = true ->
 accessibility_assume_declaration (XDConst c) = IOk (XDConst c') ->
 c'.(xc_body) = None /\ accessibility_equation_shape c = true.
Proof.
 intro named. unfold accessibility_assume_declaration. rewrite named.
 destruct (xc_theorem c) eqn:theorem; cbn; [|discriminate].
 destruct (accessibility_equation_shape c) eqn:shape; [|discriminate].
 intro same. injection same as <-. split; reflexivity.
Qed.

Lemma accessibility_shape_signature c :
 accessibility_equation_shape c = true ->
 exists u v, c.(xc_univs) = [u;v] /\
  accessibility_erase_binder_names c.(xc_type) = accessibility_equation_type u v.
Proof.
 unfold accessibility_equation_shape.
 destruct (xc_univs c) as [|u rest] eqn:params; [discriminate|].
 destruct rest as [|v rest]; [discriminate|].
 destruct rest; [|discriminate].
 intro checked. apply Bool.andb_true_iff in checked as [_ checked].
 apply xexpr_eqb_eq in checked. exists u,v. now split.
Qed.
