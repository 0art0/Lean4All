(* Distributed under the terms of the MIT license. *)
(** Literal typing witnesses respect the existing inductive-renaming relation,
    including its permission to append unrelated mutual members. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import NatRegistration.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICAst PCUICNatRegistration
 PCUICNatLiteralShape PCUICInductiveRenaming.

Lemma literal_self_rename f key A (view : literal_self_view key A) :
 literal_self_view (f key) (nested_map_names f A).
Proof. induction view;cbn;constructor;assumption. Qed.

Lemma literal_field_rename f key c (view : literal_constructor_view key c) :
 literal_constructor_view (f key) (rename_cstr f c).
Proof.
 destruct view as [d args body indices self].
 refine {| literal_field := map_decl (nested_map_names f) d |}.
 - change (map_context (nested_map_names f) c.(cstr_args) = [map_decl (nested_map_names f) d]).
   now rewrite args.
 - change (option_map (nested_map_names f) d.(decl_body) = None). now rewrite body.
 - change (map (nested_map_names f) c.(cstr_indices) = []). now rewrite indices.
 - change (literal_self_view (f key) (nested_map_names f d.(decl_type))).
   exact (literal_self_rename f key _ self).
Defined.

Lemma literal_header_rename f md md' b :
 rename_mib_agree f md md' -> PCUICLiteralRegistration.header md b ->
 PCUICLiteralRegistration.header md' (rename_oib f b).
Proof.
 intros [finite npars nrec params univs variance bodies] header.
 unfold PCUICLiteralRegistration.header in *.
 unfold rename_oib;cbn. rewrite finite,npars,params,univs,variance.
 destruct header as [hf [hn [hp [hu [hv [hi [hs [hr [he hproj]]]]]]]]].
 rewrite hp,hi,hproj. cbn [nested_map_context map_context].
 repeat split;assumption.
Qed.

Lemma literal_rule_rename f key md md' (view : literal_nat_rule_view key md) :
 rename_mib_agree f md md' -> literal_nat_rule_view (f key) md'.
Proof.
 intros agreement. destruct view as [b zero next found header ctors empty successor].
 refine {| literal_rule_body := rename_oib f b;
   literal_rule_zero := rename_cstr f zero;
   literal_rule_next := rename_cstr f next |}.
 - exact (rma_bodies _ _ _ agreement 0 _ found).
 - exact (literal_header_rename f _ _ _ agreement header).
 - change (map (rename_cstr f) b.(ind_ctors) = [rename_cstr f zero;rename_cstr f next]).
   now rewrite ctors.
 - destruct empty as [args indices].
   unfold PCUICLiteralRegistration.nullary.
   change (map_context (nested_map_names f) zero.(cstr_args) = [] /\
     map (nested_map_names f) zero.(cstr_indices) = []).
   now rewrite args,indices.
 - exact (literal_field_rename f _ _ successor).
Defined.

Lemma nested_rename_nat_literal_view f ind value :
 nested_map_names f (nat_literal_view ind value) =
 nat_literal_view (nested_map_inductive f ind) value.
Proof. unfold nat_literal_view; destruct (NatLit.pred_view value); reflexivity. Qed.
