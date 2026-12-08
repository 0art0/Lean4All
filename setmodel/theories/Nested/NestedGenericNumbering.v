(* Distributed under the terms of the MIT license. *)
(** Generic expansion exposes positive active-head spines before executable
    copy numbering. Refinement retains the exact material source and allocation
    counts; numbering retains erasure, density, uniqueness and lookup guarantees. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedExpansionNumbering
 NestedGenericPositivity NestedGenericExpansion NestedGenericActiveRefinement.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
#[local] Arguments existT {A P}.
Section Totality.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Fixpoint generic_number_field_total heads Γ t f
 (checked : generic_field_expansion Σ owner md heads Γ t f) {struct checked} :
 forall bindings next, nested_copy_bindings_cover heads bindings ->
 isSome (nested_number_field f bindings next)
with generic_number_constructor_total heads Γ marker u t c
 (checked : generic_container_expansion Σ owner md heads Γ marker u t c) {struct checked} :
 forall bindings next, nested_copy_bindings_cover heads bindings ->
 isSome (nested_number_constructor c bindings next).
Proof.
 - destruct checked as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent checked |
    heads Γ na s b A B T f checked |heads Γ t reduct f reduced checked |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed missing different fresh_heads fresh_args children_ok |
    heads Γ s s' A f checked |heads Γ T s' A f checked];
    intros bindings next cover.
   + reflexivity.
   + reflexivity.
   + destruct (cover _ member) as [copy lookup]. cbn [nested_number_field]. rw nested_isSome_dependent lookup. reflexivity.
   + pose proof (generic_number_field_total _ _ _ _ checked bindings next cover) as ready.
     cbn [nested_number_field]. destruct (nested_number_field f bindings next) as [[numbered evidence]|];
       [reflexivity|discriminate].
   + exact (generic_number_field_total _ _ _ _ checked bindings next cover).
   + exact (generic_number_field_total _ _ _ _ checked bindings next cover).
   + assert (ready : forall start, isSome (nested_number_constructors children (((marker,u),next)::bindings) start)).
     { revert children children_ok. generalize body.(ind_ctors). fix loop 3.
       intros cds cs checked start. destruct checked as [|cd c cds cs [abstracted [abstracted_ok checked]] rest].
       - reflexivity.
       - pose proof (generic_number_constructor_total _ _ _ _ _ _ checked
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
   + pose proof (generic_number_field_total _ _ _ _ checked bindings next cover) as ready.
     cbn [nested_number_field]. destruct (nested_number_field f bindings next) as [[numbered evidence]|];
       [reflexivity|discriminate].
   + pose proof (generic_number_field_total _ _ _ _ checked bindings next cover) as ready.
     cbn [nested_number_field]. destruct (nested_number_field f bindings next) as [[numbered evidence]|];
       [reflexivity|discriminate].
 - destruct checked as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c checked |heads Γ marker u t reduct c reduced checked];
    intros bindings next cover.
   + reflexivity.
   + pose proof (generic_number_field_total _ _ _ _ field_ok bindings next cover) as first.
     pose proof (generic_number_constructor_total _ _ _ _ _ _ rest_ok bindings (next + nested_field_copy_count field) cover) as tail.
     cbn [nested_number_constructor].
     destruct (nested_number_field field bindings next) as [[numbered evidence]|]; [|discriminate].
     destruct (nested_number_constructor rest bindings (next + nested_field_copy_count field)) as [[others others_ok]|];
       [reflexivity|discriminate].
   + exact (generic_number_constructor_total _ _ _ _ _ _ checked bindings next cover).
   + exact (generic_number_constructor_total _ _ _ _ _ _ checked bindings next cover).
Qed.
End Totality.
Section CheckedBlock.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Let expanded_source (source : nat * constructor_body) c :=
 generic_container_expansion Σ owner md [] [] (mkInd owner source.1)
   (abstract_ind_instance md) source.2.(cstr_type) c.

Lemma generic_block_expanded_sources : generic_block_positive Σ owner md ->
 All (fun source => ∑ c, expanded_source source c) (nested_block_constructor_sources md).
Proof.
 intro checked. pose proof (generic_expand_block Σ owner md checked) as expanded.
 unfold nested_block_constructor_sources, mapi.
 revert expanded. generalize 0, md.(ind_bodies). intros bodies start expanded.
 induction expanded as [start|start body bodies first rest IH]; cbn; [constructor|].
 apply All_app_inv; [|exact IH].
 induction first as [|cd cds [c evidence] remaining IHfields]; cbn; constructor.
 - exists (refine_active_constructor [] c).
   exact (generic_refine_active_constructor _ _ _ _ _ _ _ _ _ _ evidence).
 - exact IHfields.
Defined.

Theorem generic_number_expanded_sources :
 All (fun source => ∑ c, expanded_source source c) (nested_block_constructor_sources md) ->
 ∑ expanded numbered,
   (All2 expanded_source (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered)%type.
Proof.
 intro checked.
 assert (expanded : ∑ cs, All2 expanded_source (nested_block_constructor_sources md) cs).
 { pose proof checked as all. clear checked.
   induction all as [|source sources [c first] rest [cs tail]].
   - exists []. constructor.
   - exists (c::cs). now constructor. }
 clear checked. destruct expanded as [expanded sources].
 assert (ready : forall next, isSome (nested_number_constructors expanded [] next)).
 { induction sources as [|source c sources cs first rest IH]; intro next; [reflexivity|].
   assert (cover : nested_copy_bindings_cover [] []).
   { intros head absent. contradiction. }
   pose proof (generic_number_constructor_total Σ owner md _ _ _ _ _ _ first [] next cover) as first_ready.
   specialize (IH (next + nested_constructor_copy_count c)).
   rw nested_number_constructors_cons.
   destruct (nested_number_constructor c [] next) as [[numbered evidence]|]; [|discriminate].
   destruct (nested_number_constructors cs [] (next + nested_constructor_copy_count c)) as [[others others_ok]|];
     [reflexivity|discriminate]. }
 specialize (ready 0).
 destruct (nested_number_constructors expanded [] 0) as [[numbered evidence]|]; [|discriminate].
 exists expanded, numbered. now split.
Defined.
Theorem generic_number_block : generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 expanded_source (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered)%type.
Proof. intro checked. apply generic_number_expanded_sources. now apply generic_block_expanded_sources. Defined.
End CheckedBlock.
