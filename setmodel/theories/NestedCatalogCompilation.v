(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompositionalShape NestedPositivityExpansion
 NestedExpansionNumbering NestedNumberedCompilation NestedHeadTranslation NestedHeadCaptureSupport
 NestedLexicalHeadBindings NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nullary_numbered_field f := nullary_expanded_field (nested_numbered_field_erase f).
Definition nullary_numbered_constructor c := nullary_expanded_constructor (nested_numbered_constructor_erase c).
Lemma nullary_numbering_field bindings next source numbered :
 nested_field_numbering bindings next source numbered -> nullary_expanded_field source -> nullary_numbered_field numbered.
Proof. intros numbering shape. unfold nullary_numbered_field. now rw (proj1 nested_numbering_erases _ _ _ _ numbering). Qed.
Lemma nullary_numbering_constructor bindings next source numbered :
 nested_constructor_numbering bindings next source numbered -> nullary_expanded_constructor source -> nullary_numbered_constructor numbered.
Proof. intros numbering shape. unfold nullary_numbered_constructor. now rw (proj1 (proj2 nested_numbering_erases) _ _ _ _ numbering). Qed.
Definition nullary_head t := match t with tInd _ _ [] => true | _ => false end.
Fixpoint nullary_constructor t :=
 match t with tProd _ _ _ A B => nullary_head A && nullary_constructor B | _ => nullary_head t end.
Lemma nullary_head_constructor t : nullary_head t -> nullary_constructor t.
Proof. destruct t; cbn; try discriminate; auto. Qed.
Definition empty_head_prefixes (bindings : nested_head_bindings) := forallb (fun entry => entry.2.(nht_prefix) == []) bindings.
Lemma empty_head_lookup bindings ind u target : empty_head_prefixes bindings ->
 nested_head_lookup bindings ind u = Some target -> target.(nht_prefix) = [].
Proof.
 induction bindings as [|[head value] rest IH]; cbn; [discriminate|].
 move=> /andP [first tail]. destruct (eqb (ind,u) head).
 - intro found. inversion found; subst. now apply eqb_eq.
 - now apply IH.
Qed.
Lemma empty_head_prefixes_lift bindings n : empty_head_prefixes bindings -> empty_head_prefixes (nested_lift_head_bindings n bindings).
Proof.
 induction bindings as [|[head value] rest IH]; cbn; [reflexivity|].
 move=> /andP [first tail]. apply eqb_eq in first. cbn in first.
 cbn [nested_lift_head_target]. rw first. cbn. exact (IH tail).
Qed.
Lemma nullary_compile_head bindings ind u : empty_head_prefixes bindings ->
 nullary_head (nested_compile_term bindings (tInd ind u [])).
Proof.
 intro empty. unfold nested_compile_term. cbn [nested_translate_heads]. unfold nested_lift_head_translation.
 destruct (nested_head_lookup bindings ind u) as [target|] eqn:found; cbn; [|reflexivity].
 rw (empty_head_lookup _ _ _ _ empty found). reflexivity.
Qed.
Definition nullary_call_table table := forall id call, nested_call_lookup id table = Some call ->
 ncall_uniform call = 1 /\ ncall_mask call = [].
Lemma nullary_compile_field target u originals table bindings f t :
 nullary_numbered_field f -> empty_head_prefixes bindings -> nullary_call_table table ->
 nested_compile_numbered_field target u originals table bindings f = Some t -> nullary_head t.
Proof.
 destruct f; cbn; try discriminate.
 - intro shape. apply eqb_eq in shape. subst args. intros empty calls emitted. inversion emitted; reflexivity.
 - intro shape. apply eqb_eq in shape. subst args. intros empty calls emitted. inversion emitted; subst. now apply nullary_compile_head.
 - move=> /andP [arity children] empty calls.
   destruct (nested_call_lookup copy table) as [call|] eqn:found; [|discriminate].
   destruct (calls _ _ found) as [uniform mask]. rw uniform mask.
   apply eqb_eq in arity. destruct args as [|arg [|extra args]]; cbn in arity; try discriminate.
   intro emitted. inversion emitted; reflexivity.
Qed.
Lemma nullary_compile_constructor target u originals table c :
 nullary_numbered_constructor c -> nullary_call_table table -> forall bindings result ui t,
 empty_head_prefixes bindings ->
 nested_compile_numbered_constructor target u originals table bindings result ui c = Some t -> nullary_constructor t.
Proof.
 induction c as [args|na sA sB A B IH]; cbn.
 - intro shape. apply eqb_eq in shape. subst args. intros calls bindings result ui t empty emitted.
   inversion emitted; subst. apply nullary_head_constructor. now apply nullary_compile_head.
 - move=> /andP [field rest] calls bindings result ui t empty.
   destruct (nested_compile_numbered_field target u originals table bindings A) as [a|] eqn:field_emitted; [|discriminate].
   destruct (nested_compile_numbered_constructor target u originals table (nested_lift_head_bindings 1 bindings) result ui B) as [b|] eqn:rest_emitted; [|discriminate].
   intro emitted. inversion emitted; subst. cbn. apply andb_true_intro. split.
   + eapply nullary_compile_field; eassumption.
   + eapply IH; [exact rest|exact calls|now apply empty_head_prefixes_lift|exact rest_emitted].
Qed.

Lemma nullary_compile_constructors target u originals table cs :
 forallb nullary_numbered_constructor cs -> nullary_call_table table -> forall bindings result ui output,
 empty_head_prefixes bindings ->
 nested_compile_numbered_constructors target u originals table bindings result ui cs = Some output ->
 forallb nullary_constructor output.
Proof.
 induction cs as [|c cs IH]; cbn.
 - intros shape calls bindings result ui output empty emitted. inversion emitted; reflexivity.
 - move=> /andP [first rest] calls bindings result ui output empty.
   destruct (nested_compile_numbered_constructor target u originals table bindings result ui c) as [a|] eqn:first_emitted; [|discriminate].
   destruct (nested_compile_numbered_constructors target u originals table bindings result ui cs) as [others|] eqn:rest_emitted; [|discriminate].
   intro emitted. inversion emitted; subst. cbn. apply andb_true_intro. split.
   + eapply nullary_compile_constructor; eassumption.
   + eapply IH; eassumption.
Qed.

Definition nullary_copy_shape (entry : nat * nested_numbered_copy) :=
 forallb nullary_numbered_constructor entry.2.(nncopy_constructors).
Fixpoint nullary_field_inventory f (shape : nullary_numbered_field f) {struct f} :
 forallb nullary_copy_shape (nested_numbered_field_copies f)
with nullary_constructor_inventory c (shape : nullary_numbered_constructor c) {struct c} :
 forallb nullary_copy_shape (nested_numbered_constructor_copies c).
Proof.
 - destruct f; cbn in shape |- *; try discriminate; try reflexivity.
   move/andP: shape=> [arity children]. rw forallb_map in children.
   apply andb_true_intro. split; [exact children|].
   induction constructors as [|c cs IH]; cbn in *; [reflexivity|].
   move/andP: children=> [first rest]. rw forallb_app.
   apply andb_true_intro. split; [now apply nullary_constructor_inventory|now apply IH].
 - destruct c; cbn in shape |- *; [reflexivity|].
   move/andP: shape=> [field rest]. rw forallb_app. apply andb_true_intro. split.
   + now apply nullary_field_inventory.
   + now apply nullary_constructor_inventory.
Defined.
Definition nullary_copy_calls entries : nested_call_table :=
 map (fun entry : nat * nested_numbered_copy => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) entries.
Lemma nullary_copy_calls_valid entries : nullary_call_table (nullary_copy_calls entries).
Proof.
 induction entries as [|[key value] entries IH]; intros id call; cbn; [discriminate|].
 destruct (Nat.eqb id key); [intro found; inversion found; auto|apply IH].
Qed.
Lemma empty_copy_bindings target u entries : empty_head_prefixes
 (map (fun entry : nat * nested_numbered_copy => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd target entry.1;nht_instance:=u;nht_prefix:=[]|})) entries).
Proof. induction entries; cbn; [reflexivity|exact IHentries]. Qed.
Definition nullary_compiled_sources (outputs : list (option (list term))) :=
 flat_map (fun output => match output with Some sources => sources | None => [] end) outputs.
Lemma nullary_compiled_sources_shape outputs :
 forallb (fun output => match output with Some sources => forallb nullary_constructor sources | None => false end) outputs ->
 forallb nullary_constructor (nullary_compiled_sources outputs).
Proof.
 induction outputs as [|[sources|] outputs IH]; cbn; [reflexivity| |discriminate].
 move=> /andP [first rest]. rw forallb_app first (IH rest). reflexivity.
Qed.
