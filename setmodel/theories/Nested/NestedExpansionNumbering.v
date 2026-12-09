(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICClosed.
Require MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICCaseInstantiation MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SafeChecker.PCUICNestedPositivitySyntax.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
(** Assign globally distinct copy numbers to finite expansion trees. Active
    marker references use lexical bindings: fresh markers need not be distinct
    in sibling openings. This pass preserves all terms and constructor trees;
    it neither selects captures nor translates residual heads in closed fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
#[local] Arguments existT {A P}.

Inductive nested_numbered_field :=
| nnf_closed (t : term)
| nnf_recursive (i : nat) (args : list term)
| nnf_active (ind : inductive) (u : Instance.t) (args : list term) (copy : nat)
| nnf_product (na : aname) (sA sB : sort) (A : term) (B : nested_numbered_field)
| nnf_open (ind : inductive) (u : Instance.t) (args : list term)
    (marker : inductive) (copy : nat) (constructors : list nested_numbered_constructor)
| nnf_up (s s' : sort) (A : nested_numbered_field)
| nnf_upA (T : term) (s' : sort) (A : nested_numbered_field)
with nested_numbered_constructor :=
| nnc_result (args : list term)
| nnc_field (na : aname) (sA sB : sort) (A : nested_numbered_field) (B : nested_numbered_constructor).

Fixpoint nested_field_copy_count f : nat :=
 match f with
 | nef_product _ _ _ _ B => nested_field_copy_count B
 | nef_up _ _ B => nested_field_copy_count B
 | nef_upA _ _ B => nested_field_copy_count B
 | nef_open _ _ _ _ cs => S (fold_right (fun c n => nested_constructor_copy_count c + n) 0 cs)
 | _ => 0
 end
with nested_constructor_copy_count c : nat :=
 match c with
 | nec_result _ => 0
 | nec_field _ _ _ A B => nested_field_copy_count A + nested_constructor_copy_count B
 end.
Definition nested_constructors_copy_count cs := fold_right (fun c n => nested_constructor_copy_count c + n) 0 cs.

Definition nested_copy_bindings := list (nesting_head * nat).
Fixpoint nested_copy_lookup (head : nesting_head) (bindings : nested_copy_bindings) : option nat :=
 match bindings with
 | [] => None
 | (key,copy) :: rest => if eqb head key then Some copy else nested_copy_lookup head rest
 end.
Definition nested_copy_bindings_cover heads bindings :=
 forall h, In h heads -> ∑ copy, nested_copy_lookup h bindings = Some copy.
Lemma nested_copy_bindings_push heads bindings head copy :
 nested_copy_bindings_cover heads bindings ->
 nested_copy_bindings_cover (head :: heads) ((head,copy) :: bindings).
Proof.
 intros cover h member. cbn. destruct (eqb h head) eqn:same.
 - now exists copy.
 - apply cover. destruct member as [equal|member]; [subst; now rw eqb_refl in same|exact member].
Qed.

Inductive nested_field_numbering : nested_copy_bindings -> nat -> nested_expanded_field -> nested_numbered_field -> Type :=
| nfn_closed bindings next t : nested_field_numbering bindings next (nef_closed t) (nnf_closed t)
| nfn_recursive bindings next i args : nested_field_numbering bindings next (nef_recursive i args) (nnf_recursive i args)
| nfn_active bindings next ind u args copy : nested_copy_lookup (ind,u) bindings = Some copy ->
 nested_field_numbering bindings next (nef_active ind u args) (nnf_active ind u args copy)
| nfn_product bindings next na sA sB A B numbered : nested_field_numbering bindings next B numbered ->
 nested_field_numbering bindings next (nef_product na sA sB A B) (nnf_product na sA sB A numbered)
| nfn_open bindings next ind u args marker children numbered :
 nested_constructors_numbering (((marker,u),next)::bindings) (S next) children numbered ->
 nested_field_numbering bindings next (nef_open ind u args marker children) (nnf_open ind u args marker next numbered)
| nfn_up bindings next s s' A numbered : nested_field_numbering bindings next A numbered ->
 nested_field_numbering bindings next (nef_up s s' A) (nnf_up s s' numbered)
| nfn_upA bindings next T s' A numbered : nested_field_numbering bindings next A numbered ->
 nested_field_numbering bindings next (nef_upA T s' A) (nnf_upA T s' numbered)
with nested_constructor_numbering : nested_copy_bindings -> nat -> nested_expanded_constructor -> nested_numbered_constructor -> Type :=
| ncn_result bindings next args : nested_constructor_numbering bindings next (nec_result args) (nnc_result args)
| ncn_field bindings next na sA sB A B field rest :
 nested_field_numbering bindings next A field ->
 nested_constructor_numbering bindings (next + nested_field_copy_count A) B rest ->
 nested_constructor_numbering bindings next (nec_field na sA sB A B) (nnc_field na sA sB field rest)
with nested_constructors_numbering : nested_copy_bindings -> nat -> list nested_expanded_constructor -> list nested_numbered_constructor -> Type :=
| ncns_nil bindings next : nested_constructors_numbering bindings next [] []
| ncns_cons bindings next c cs numbered rest :
 nested_constructor_numbering bindings next c numbered ->
 nested_constructors_numbering bindings (next + nested_constructor_copy_count c) cs rest ->
 nested_constructors_numbering bindings next (c::cs) (numbered::rest).

(** A partial executable pass for arbitrary trees; the totality theorem below
    shows that a production expansion with covered active heads cannot fail. *)
Fixpoint nested_number_field f bindings next {struct f} :
 option (∑ numbered, nested_field_numbering bindings next f numbered)
with nested_number_constructor c bindings next {struct c} :
 option (∑ numbered, nested_constructor_numbering bindings next c numbered).
Proof.
 - destruct f as [t|i args|ind u args|na sA sB A B|ind u args marker children|s s' A|T s' A].
   + exact (Some (existT (nnf_closed t) (nfn_closed bindings next t))).
   + exact (Some (existT (nnf_recursive i args) (nfn_recursive bindings next i args))).
   + destruct (nested_copy_lookup (ind,u) bindings) as [copy|] eqn:found; [|exact None].
     refine (Some (existT (nnf_active ind u args copy) _)). now constructor.
   + destruct (nested_number_field B bindings next) as [[numbered evidence]|]; [|exact None].
     refine (Some (existT (nnf_product na sA sB A numbered) _)). now constructor.
   + assert (number : forall cs start, option (∑ numbered,
       nested_constructors_numbering (((marker,u),next)::bindings) start cs numbered)).
     { fix number 1. intros cs start. destruct cs as [|c cs].
       - refine (Some (existT [] _)). constructor.
       - destruct (nested_number_constructor c (((marker,u),next)::bindings) start) as [[numbered evidence]|]; [|exact None].
         destruct (number cs (start + nested_constructor_copy_count c)) as [[rest rest_ok]|]; [|exact None].
         refine (Some (existT (numbered::rest) _)). now constructor. }
     destruct (number children (S next)) as [[numbered evidence]|]; [|exact None].
     refine (Some (existT (nnf_open ind u args marker next numbered) _)). now constructor.
   + destruct (nested_number_field A bindings next) as [[numbered evidence]|]; [|exact None].
     refine (Some (existT (nnf_up s s' numbered) _)). now constructor.
   + destruct (nested_number_field A bindings next) as [[numbered evidence]|]; [|exact None].
     refine (Some (existT (nnf_upA T s' numbered) _)). now constructor.
 - destruct c as [args|na sA sB A B].
   + refine (Some (existT (nnc_result args) _)). constructor.
   + destruct (nested_number_field A bindings next) as [[field field_ok]|]; [|exact None].
     destruct (nested_number_constructor B bindings (next + nested_field_copy_count A)) as [[rest rest_ok]|]; [|exact None].
     refine (Some (existT (nnc_field na sA sB field rest) _)). now constructor.
Defined.

Definition nested_number_constructors cs bindings next :
 option (∑ numbered, nested_constructors_numbering bindings next cs numbered).
Proof.
 revert cs next. fix number 1. intros cs start. destruct cs as [|c cs].
 - refine (Some (existT [] _)). constructor.
 - destruct (nested_number_constructor c bindings start) as [[numbered evidence]|]; [|exact None].
   destruct (number cs (start + nested_constructor_copy_count c)) as [[rest rest_ok]|]; [|exact None].
   refine (Some (existT (numbered::rest) _)). now constructor.
Defined.

Lemma nested_number_constructors_cons c cs bindings next :
 nested_number_constructors (c::cs) bindings next =
 match nested_number_constructor c bindings next with
 | Some (existT numbered evidence) =>
   match nested_number_constructors cs bindings (next + nested_constructor_copy_count c) with
   | Some (existT rest rest_ok) =>
     Some (existT (numbered::rest) (ncns_cons bindings next c cs numbered rest evidence rest_ok))
   | None => None
   end
 | None => None
 end.
Proof. reflexivity. Qed.

Fixpoint nested_numbered_field_erase f : nested_expanded_field :=
 match f with
 | nnf_closed t => nef_closed t
 | nnf_recursive i args => nef_recursive i args
 | nnf_active ind u args _ => nef_active ind u args
 | nnf_product na sA sB A B => nef_product na sA sB A (nested_numbered_field_erase B)
 | nnf_open ind u args marker _ cs => nef_open ind u args marker (map nested_numbered_constructor_erase cs)
 | nnf_up s s' A => nef_up s s' (nested_numbered_field_erase A)
 | nnf_upA T s' A => nef_upA T s' (nested_numbered_field_erase A)
 end
with nested_numbered_constructor_erase c : nested_expanded_constructor :=
 match c with
 | nnc_result args => nec_result args
 | nnc_field na sA sB A B => nec_field na sA sB (nested_numbered_field_erase A) (nested_numbered_constructor_erase B)
 end.

Scheme nested_field_numbering_ind' := Induction for nested_field_numbering Sort Prop
with nested_constructor_numbering_ind' := Induction for nested_constructor_numbering Sort Prop
with nested_constructors_numbering_ind' := Induction for nested_constructors_numbering Sort Prop.
Combined Scheme nested_numbering_ind from nested_field_numbering_ind', nested_constructor_numbering_ind', nested_constructors_numbering_ind'.

Theorem nested_numbering_erases :
 (forall bindings next source numbered, nested_field_numbering bindings next source numbered ->
    nested_numbered_field_erase numbered = source) /\
 (forall bindings next source numbered, nested_constructor_numbering bindings next source numbered ->
    nested_numbered_constructor_erase numbered = source) /\
 (forall bindings next source numbered, nested_constructors_numbering bindings next source numbered ->
    map nested_numbered_constructor_erase numbered = source).
Proof. apply nested_numbering_ind; intros; cbn; congruence. Qed.

Record nested_numbered_copy := {
 nncopy_ind : inductive;
 nncopy_instance : Instance.t;
 nncopy_arguments : list term;
 nncopy_marker : inductive;
 nncopy_constructors : list nested_numbered_constructor
}.
Fixpoint nested_numbered_field_copies f : list (nat * nested_numbered_copy) :=
 match f with
 | nnf_product _ _ _ _ B => nested_numbered_field_copies B
 | nnf_up _ _ B => nested_numbered_field_copies B
 | nnf_upA _ _ B => nested_numbered_field_copies B
 | nnf_open ind u args marker copy cs =>
   (copy, {| nncopy_ind := ind; nncopy_instance := u; nncopy_arguments := args;
             nncopy_marker := marker; nncopy_constructors := cs |}) ::
   fold_right (fun c rest => nested_numbered_constructor_copies c ++ rest) [] cs
 | _ => []
 end
with nested_numbered_constructor_copies c : list (nat * nested_numbered_copy) :=
 match c with
 | nnc_result _ => []
 | nnc_field _ _ _ A B => nested_numbered_field_copies A ++ nested_numbered_constructor_copies B
 end.
Definition nested_numbered_constructors_copies cs :=
 fold_right (fun c rest => nested_numbered_constructor_copies c ++ rest) [] cs.

Theorem nested_numbering_dense :
 (forall bindings next source numbered, nested_field_numbering bindings next source numbered ->
   map fst (nested_numbered_field_copies numbered) = seq next (nested_field_copy_count source)) /\
 (forall bindings next source numbered, nested_constructor_numbering bindings next source numbered ->
   map fst (nested_numbered_constructor_copies numbered) = seq next (nested_constructor_copy_count source)) /\
 (forall bindings next source numbered, nested_constructors_numbering bindings next source numbered ->
   map fst (nested_numbered_constructors_copies numbered) = seq next (nested_constructors_copy_count source)).
Proof.
 apply nested_numbering_ind; intros; unfold nested_constructors_copy_count, nested_numbered_constructors_copies in *; cbn in *; try reflexivity; try congruence.
 - now rw map_app H H0 -seq_app.
 - now rw map_app H H0 -seq_app.
Qed.

Definition nested_copy_targets copies : nested_copy_bindings :=
 map (fun p : nat * nested_numbered_copy => ((p.2.(nncopy_marker),p.2.(nncopy_instance)),p.1)) copies.
Fixpoint nested_numbered_field_references f : nested_copy_bindings :=
 match f with
 | nnf_active ind u _ copy => [((ind,u),copy)]
 | nnf_product _ _ _ _ B => nested_numbered_field_references B
 | nnf_up _ _ B => nested_numbered_field_references B
 | nnf_upA _ _ B => nested_numbered_field_references B
 | nnf_open _ _ _ _ _ cs => fold_right (fun c rest => nested_numbered_constructor_references c ++ rest) [] cs
 | _ => []
 end
with nested_numbered_constructor_references c : nested_copy_bindings :=
 match c with
 | nnc_result _ => []
 | nnc_field _ _ _ A B => nested_numbered_field_references A ++ nested_numbered_constructor_references B
 end.
Definition nested_numbered_constructors_references cs :=
 fold_right (fun c rest => nested_numbered_constructor_references c ++ rest) [] cs.

Lemma nested_copy_lookup_member head bindings copy :
 nested_copy_lookup head bindings = Some copy -> In (head,copy) bindings.
Proof.
 induction bindings as [|[key value] rest IH]; cbn; [discriminate|].
 destruct (eqb_spec head key); [subst; injection 1 as ->; now left|]. intro found. right. now apply IH.
Qed.

(** Every explicit active reference points to a matching opening in the
    enclosing bindings or this tree's inventory, including universe instance. *)
Theorem nested_numbering_links :
 (forall bindings next source numbered, nested_field_numbering bindings next source numbered ->
   forall ref, In ref (nested_numbered_field_references numbered) ->
    In ref (bindings ++ nested_copy_targets (nested_numbered_field_copies numbered))) /\
 (forall bindings next source numbered, nested_constructor_numbering bindings next source numbered ->
   forall ref, In ref (nested_numbered_constructor_references numbered) ->
    In ref (bindings ++ nested_copy_targets (nested_numbered_constructor_copies numbered))) /\
 (forall bindings next source numbered, nested_constructors_numbering bindings next source numbered ->
   forall ref, In ref (nested_numbered_constructors_references numbered) ->
    In ref (bindings ++ nested_copy_targets (nested_numbered_constructors_copies numbered))).
Proof.
 apply nested_numbering_ind; intros; unfold nested_numbered_constructors_references, nested_numbered_constructors_copies in *; cbn in *; try contradiction; try solve [auto].
 - destruct H as [<-|[]]. apply in_or_app. left. now apply nested_copy_lookup_member.
 - specialize (H _ H0). unfold nested_copy_targets in *. cbn in *.
   rw !in_app_iff in H |- *. cbn in *. tauto.
 - unfold nested_copy_targets in *. rw map_app. rw !in_app_iff in H H0 H1 |- *.
   destruct H1; [specialize (H _ H1)|specialize (H0 _ H1)].
   + rw in_app_iff in H. tauto.
   + rw in_app_iff in H0. tauto.
 - unfold nested_copy_targets in *. rw map_app. rw !in_app_iff in H H0 H1 |- *.
   destruct H1.
   + specialize (H _ H1). rw in_app_iff in H. tauto.
   + specialize (H0 _ H1). rw in_app_iff in H0. tauto.
Qed.

Lemma nested_isSome_dependent {A B : Type} (o : option A)
 (some : forall a, o = Some a -> B) :
 isSome (match o as p return o = p -> option B with
 | Some a => fun equal => Some (some a equal)
 | None => fun _ => None
 end eq_refl) = isSome o.
Proof. destruct o; reflexivity. Qed.

Section Totality.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Fixpoint nested_number_field_total heads Γ t f
 (checked : nested_field_expansion Σ owner md heads Γ t f) {struct checked} :
 forall bindings next, nested_copy_bindings_cover heads bindings ->
 isSome (nested_number_field f bindings next)
with nested_number_constructor_total heads Γ marker u t c
 (checked : nested_container_expansion Σ owner md heads Γ marker u t c) {struct checked} :
 forall bindings next, nested_copy_bindings_cover heads bindings ->
 isSome (nested_number_constructor c bindings next).
Proof.
 - destruct checked as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent checked |
    heads Γ na s b A B T f checked |heads Γ t reduct f reduced checked |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed capture_free fresh children_ok |
    heads Γ s s' A f checked | heads Γ T s' A f checked];
    intros bindings next cover.
   + reflexivity.
   + reflexivity.
   + destruct (cover _ member) as [copy lookup]. cbn [nested_number_field]. rw nested_isSome_dependent lookup. reflexivity.
   + pose proof (nested_number_field_total _ _ _ _ checked bindings next cover) as ready.
     cbn [nested_number_field]. destruct (nested_number_field f bindings next) as [[numbered evidence]|];
       [reflexivity|discriminate].
   + exact (nested_number_field_total _ _ _ _ checked bindings next cover).
   + exact (nested_number_field_total _ _ _ _ checked bindings next cover).
   + assert (ready : forall start, isSome (nested_number_constructors children (((marker,u),next)::bindings) start)).
     { revert children children_ok. generalize body.(ind_ctors). fix loop 3.
       intros cds cs checked start. destruct checked as [|cd c cds cs [abstracted [abstracted_ok checked]] rest].
       - reflexivity.
       - pose proof (nested_number_constructor_total _ _ _ _ _ _ checked
           (((marker,u),next)::bindings) start (nested_copy_bindings_push _ _ _ _ cover)) as first.
         pose proof (loop _ _ rest (start + nested_constructor_copy_count c)) as tail.
         rw nested_number_constructors_cons.
         destruct (nested_number_constructor c (((marker,u),next)::bindings) start) as [[numbered evidence]|]; [|discriminate].
         destruct (nested_number_constructors cs (((marker,u),next)::bindings) (start + nested_constructor_copy_count c)) as [[others others_ok]|];
           [reflexivity|discriminate]. }
     specialize (ready (S next)).
     cbn [nested_number_field].
     change (isSome (match nested_number_constructors children (((marker,u),next)::bindings) (S next) with
       | Some (existT numbered evidence) => Some (existT _ (nfn_open bindings next ind u args marker children numbered evidence))
       | None => None end)).
     destruct (nested_number_constructors children (((marker,u),next)::bindings) (S next)) as [[numbered evidence]|];
       [reflexivity|discriminate].
   + pose proof (nested_number_field_total _ _ _ _ checked bindings next cover) as ready.
     cbn [nested_number_field]. destruct (nested_number_field f bindings next) as [[numbered evidence]|];
       [reflexivity|discriminate].
   + pose proof (nested_number_field_total _ _ _ _ checked bindings next cover) as ready.
     cbn [nested_number_field]. destruct (nested_number_field f bindings next) as [[numbered evidence]|];
       [reflexivity|discriminate].
 - destruct checked as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c checked |heads Γ marker u t reduct c reduced checked];
    intros bindings next cover.
   + reflexivity.
   + pose proof (nested_number_field_total _ _ _ _ field_ok bindings next cover) as first.
     pose proof (nested_number_constructor_total _ _ _ _ _ _ rest_ok bindings (next + nested_field_copy_count field) cover) as tail.
     cbn [nested_number_constructor].
     destruct (nested_number_field field bindings next) as [[numbered evidence]|]; [|discriminate].
     destruct (nested_number_constructor rest bindings (next + nested_field_copy_count field)) as [[others others_ok]|];
       [reflexivity|discriminate].
   + exact (nested_number_constructor_total _ _ _ _ _ _ checked bindings next cover).
   + exact (nested_number_constructor_total _ _ _ _ _ _ checked bindings next cover).
Qed.
End Totality.

(** Constructor order and original family numbers are retained while the copy
    counter runs across the entire block, not separately for each body. *)
Definition nested_block_constructor_sources (md : mutual_inductive_body) :=
 concat (mapi (fun result body => map (fun cd => (result,cd)) body.(ind_ctors)) md.(ind_bodies)).

Section CheckedBlock.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Let expanded_source (source : nat * constructor_body) c :=
 nested_container_expansion Σ owner md [] [] (mkInd owner source.1)
   (abstract_ind_instance md) source.2.(cstr_type) c.

Lemma nested_block_expanded_sources : on_inductive (lift_typing typing) Σ owner md ->
 All (fun source => ∑ c, expanded_source source c) (nested_block_constructor_sources md).
Proof.
 intro checked. pose proof (nested_expand_checked_block Σ owner md checked) as expanded.
 unfold nested_block_constructor_sources, mapi.
 revert expanded. generalize 0, md.(ind_bodies). intros bodies start expanded.
 induction expanded as [start|start body bodies first rest IH]; cbn; [constructor|].
 apply All_app_inv; [|exact IH]. apply All_map. exact first.
Defined.

Theorem nested_number_checked_block : on_inductive (lift_typing typing) Σ owner md ->
 ∑ expanded numbered,
   (All2 expanded_source (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered)%type.
Proof.
 intro checked.
 assert (expanded : ∑ cs, All2 expanded_source (nested_block_constructor_sources md) cs).
 { pose proof (nested_block_expanded_sources checked) as all.
   induction all as [|source sources [c first] rest [cs tail]].
   - exists []. constructor.
   - exists (c::cs). now constructor. }
 destruct expanded as [expanded sources].
 assert (ready : forall next, isSome (nested_number_constructors expanded [] next)).
 { induction sources as [|source c sources cs first rest IH]; intro next; [reflexivity|].
   assert (cover : nested_copy_bindings_cover [] []).
   { intros head absent. contradiction. }
   pose proof (nested_number_constructor_total Σ owner md _ _ _ _ _ _ first [] next cover) as first_ready.
   specialize (IH (next + nested_constructor_copy_count c)).
   rw nested_number_constructors_cons.
   destruct (nested_number_constructor c [] next) as [[numbered evidence]|]; [|discriminate].
   destruct (nested_number_constructors cs [] (next + nested_constructor_copy_count c)) as [[others others_ok]|];
     [reflexivity|discriminate]. }
 specialize (ready 0).
 destruct (nested_number_constructors expanded [] 0) as [[numbered evidence]|]; [|discriminate].
 exists expanded, numbered. now split.
Defined.
End CheckedBlock.

Corollary nested_numbered_copies_unique bindings next source numbered :
 nested_constructors_numbering bindings next source numbered ->
 NoDup (map fst (nested_numbered_constructors_copies numbered)).
Proof.
 intro checked. rw ((proj2 (proj2 nested_numbering_dense)) _ _ _ _ checked).
 apply seq_NoDup.
Qed.

Corollary nested_numbered_references_resolved source numbered ref :
 nested_constructors_numbering [] 0 source numbered ->
 In ref (nested_numbered_constructors_references numbered) ->
 exists copy, In (ref.2,copy) (nested_numbered_constructors_copies numbered) /\
   (copy.(nncopy_marker),copy.(nncopy_instance)) = ref.1.
Proof.
 intros checked referenced.
 pose proof ((proj2 (proj2 nested_numbering_links)) _ _ _ _ checked _ referenced) as found.
 unfold nested_copy_targets in found. cbn in found. apply in_map_iff in found.
 destruct found as [[index copy] [equal member]]. cbn in equal. subst ref.
 exists copy. now split.
Qed.

Lemma nested_numbered_copy_position bindings next source numbered offset index copy :
 nested_constructors_numbering bindings next source numbered ->
 nth_error (nested_numbered_constructors_copies numbered) offset = Some (index,copy) ->
 index = next + offset.
Proof.
 intros checked found.
 assert (position : nth_error (map fst (nested_numbered_constructors_copies numbered)) offset = Some index).
 { now rw nth_error_map found. }
 rw ((proj2 (proj2 nested_numbering_dense)) _ _ _ _ checked) nth_error_seq in position.
 destruct (offset <? nested_constructors_copy_count source); congruence.
Qed.

Corollary nested_numbered_copy_lookup bindings source numbered index copy :
 nested_constructors_numbering bindings 0 source numbered ->
 In (index,copy) (nested_numbered_constructors_copies numbered) ->
 nth_error (map snd (nested_numbered_constructors_copies numbered)) index = Some copy.
Proof.
 intros checked member. apply In_nth_error in member as [offset found].
 pose proof (nested_numbered_copy_position _ _ _ _ _ _ _ checked found) as position.
 cbn in position. subst index. now rw nth_error_map found.
Qed.

Corollary nested_numbered_reference_lookup source numbered ref :
 nested_constructors_numbering [] 0 source numbered ->
 In ref (nested_numbered_constructors_references numbered) ->
 exists copy, nth_error (map snd (nested_numbered_constructors_copies numbered)) ref.2 = Some copy /\
   (copy.(nncopy_marker),copy.(nncopy_instance)) = ref.1.
Proof.
 intros checked referenced.
 destruct (nested_numbered_references_resolved _ _ _ checked referenced) as [copy [member head]].
 exists copy. split; [eapply nested_numbered_copy_lookup; eassumption|exact head].
Qed.

(* ---- run 212: merged from NestedCaptureSourceScope.v ---- *)
Module NestedCaptureSourceScope.
(** Source scope from checked declaration metadata, shared by actual and generic
    opening. Parameter lets are eliminated syntactically. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICCaseInstantiation MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SafeChecker.PCUICNestedPositivitySyntax.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".

Lemma nested_capture_let_scoped k na s b A B T :
 closedn k (tLetIn na s b A B T) -> closedn k (subst [b] 0 B).
Proof.
 cbn. move/andP=> [/andP [/andP [body domain] codomain] annotation].
 apply closedn_subst0; [now cbn; rw body|]. cbn. now rw Nat.add_1_r.
Qed.

Section Sources.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
(** Read scope from stored constructor metadata and eliminate parameter lets
    syntactically; no typing-completion theorem is needed for this step. *)
Lemma nested_copy_sources_scoped ind (args : list term) container body :
 declared_inductive Σ ind container body -> ind.(inductive_ind) = 0 ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 #|args| = ind_realargs body ->
 All (fun cd => closedn #|firstn container.(ind_npars) args|
   (nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors).
Proof.
 intros declared zero parameters arity.
 assert (head : mkInd ind.(inductive_mind) 0 = ind) by (destruct ind; cbn in *; now subst).
 assert (declared' : declared_inductive Σ (mkInd ind.(inductive_mind) 0) container body) by now rw head.
 pose proof (declared_inductive_closed_constructors (wfΣ := wfΣ) declared') as scoped.
 pose proof (declared_inductive_closed_params (wfΣ := wfΣ) declared') as params_scoped.
 destruct (on_declared_inductive (wfΣ := wfΣ) declared') as [formed body_checked].
 pose proof (All2_All_mix_left scoped (onConstructors body_checked)) as constructors.
 assert (count : #|firstn container.(ind_npars) args| = #|smash_context [] container.(ind_params)|).
 { rw length_firstn smash_context_length -parameters. apply Nat.min_l.
   rw arity (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared'). rw -parameters. cbn. lia. }
 rw count smash_context_length.
 eapply All2_All_left; [exact constructors|]. intros cd sorts [ctor_scoped checked].
 unfold nested_constructor_source, expand_lets.
 rw (closedn_expand_lets_eq 0 _ 0 _ params_scoped).
 move/andP: ctor_scoped=> [_ type_scoped].
 rw (cstr_eq checked) closedn_it_mkProd_or_LetIn in type_scoped.
 now move/andP: type_scoped=> [_ result].
Qed.

End Sources.
Section Roots.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (owner : kername) (md : mutual_inductive_body).
Let Σ := (base, md.(ind_universes)).
Lemma nested_checked_constructor_scopes :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md).
Proof.
 intros fresh universes checked.
 assert (staged : wf (arities_env Σ owner md).1).
 { destruct base as [univs declarations retro]. destruct wfbase as [univs_wf decls_wf].
   exact (wf_arities_env (unbox univs_wf) decls_wf fresh universes checked). }
 assert (scopes : Alli (fun _ body => All (fun cd => closedn 0 cd.(cstr_type)) body.(ind_ctors)) 0 md.(ind_bodies)).
 { eapply Alli_impl; [exact (onInductives checked)|]. intros result body formed.
   eapply All2_All_left; [exact (onConstructors formed)|].
   intros cd sorts constructor_ok.
   destruct (on_ctype constructor_ok) as [_ [s [typed relevance]]].
   exact (subject_closed (Σ := arities_env Σ owner md) (wfΣ := staged) typed). }
 assert (all : All (fun body => All (fun cd => closedn 0 cd.(cstr_type)) body.(ind_ctors)) md.(ind_bodies)).
 { eapply Alli_All; [exact scopes|]. intros i body scoped. exact scoped. }
 assert (flatten : forall start, All (fun source => closedn 0 source.2.(cstr_type))
   (concat (mapi_rec (fun result body => map (fun cd => (result,cd)) body.(ind_ctors)) md.(ind_bodies) start))).
 { clear scopes. induction all as [|body bodies first rest IH]; intro start; cbn; [constructor|].
   apply All_app_inv; [|exact (IH (S start))]. apply All_map. exact first. }
 exact (flatten 0).
Qed.

End Roots.
End NestedCaptureSourceScope.
