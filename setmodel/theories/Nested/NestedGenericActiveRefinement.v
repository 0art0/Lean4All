(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.Nested.NestedPositivityExpansion.
Require MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericPositivity.
Require MetaRocq.SetModel.Nested.NestedGenericExpansion Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** Recover active auxiliary calls hidden by the owner-relative closed rule.
    Refinement preserves the exact material term and its finite source
    certificate. It does not declare arbitrary closed leaves simultaneously
    positive: a negative active occurrence remains a closed leaf. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericExpansion
 NestedGenericMaterialReduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition active_headb (heads : list nesting_head) ind u :=
 existsb (fun h => (ind == h.1) && (u == h.2)) heads.
Definition active_absent (heads : list nesting_head) t :=
 forallb (fun h => no_ind_occ h.1.(inductive_mind) t) heads.
Lemma active_headb_spec heads ind u : active_headb heads ind u -> In (ind,u) heads.
Proof.
 unfold active_headb. intros checked. apply existsb_exists in checked.
 destruct checked as [[head instance] [present same]]. cbn in same.
 apply andb_prop in same as [same_ind same_instance].
 apply eqb_eq in same_ind. apply eqb_eq in same_instance. now subst.
Qed.
Fixpoint refine_active_closed heads t : nested_expanded_field :=
 match t with
 | tInd ind u args => if active_headb heads ind u then nef_active ind u args else nef_closed t
 | tProd na sa sb A B => if active_absent heads A
     then nef_product na sa sb A (refine_active_closed heads B) else nef_closed t
 | _ => nef_closed t
 end.
Lemma refine_active_closed_material owner ui heads t :
 material_field_term owner ui (refine_active_closed heads t) = t.
Proof.
 induction t; cbn; try reflexivity.
 - destruct (active_absent heads t1); cbn; [now rw IHt2|reflexivity].
 - match goal with |- context [active_headb heads ?ind ?inst] => destruct (active_headb heads ind inst); reflexivity end.
Qed.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
(** Kept transparent: downstream capture planning computes by inspecting
    these finite source certificates. *)
Lemma refine_active_closed_checked heads t : forall Γ,
 no_block_occ owner Γ t ->
 generic_field_expansion_using abstracts Σ owner md heads Γ t (refine_active_closed heads t).
Proof.
 induction t; intros Γ free; cbn; try (apply gfe_closed; exact free).
 - destruct (active_absent heads t1); [|apply gfe_closed; exact free].
   unfold no_block_occ in free. cbn in free.
   apply andb_prop in free as [closed absent].
   apply andb_prop in closed as [domain_scope body_scope].
   apply andb_prop in absent as [domain_free body_free].
   apply gfe_product.
   + unfold no_block_occ. now apply andb_true_intro.
   + apply IHt2. unfold no_block_occ. cbn. now apply andb_true_intro.
 - match goal with |- context [active_headb heads ?ind ?inst] => destruct (active_headb heads ind inst) eqn:active end; [|apply gfe_closed; exact free].
   apply gfe_active; [now apply active_headb_spec|].
   unfold no_block_occ in free. cbn in free.
   apply andb_prop in free as [closed absent].
   apply andb_prop in absent as [_ absent].
   induction args as [|a args ih]; [constructor|].
   apply andb_prop in closed as [scoped closed].
   apply andb_prop in absent as [free absent].
   constructor.
   + unfold no_block_occ. now apply andb_true_intro.
   + exact (ih closed absent).
Defined.
End Certificates.
Fixpoint refine_active_field heads f : nested_expanded_field :=
 match f with
 | nef_closed t => refine_active_closed heads t
 | nef_recursive i args => nef_recursive i args
 | nef_active ind u args => nef_active ind u args
 | nef_product na sa sb A B => nef_product na sa sb A (refine_active_field heads B)
 | nef_open ind u args marker children => nef_open ind u args marker
     (map (refine_active_constructor ((marker,u)::heads)) children)
 | nef_up s s' A => nef_up s s' (refine_active_field heads A)
 | nef_upA T s' A => nef_upA T s' (refine_active_field heads A)
 end
with refine_active_constructor heads c : nested_expanded_constructor :=
 match c with
 | nec_result args => nec_result args
 | nec_field na sa sb A B => nec_field na sa sb (refine_active_field heads A)
     (refine_active_constructor heads B)
 end.
Lemma refine_active_field_material owner ui heads f :
 material_field_term owner ui (refine_active_field heads f) = material_field_term owner ui f.
Proof.
 induction f; cbn; try reflexivity.
 - apply refine_active_closed_material.
 - now rw IHf.
 - now rw IHf.
 - now rw IHf.
Qed.
Lemma refine_active_constructor_material owner ui heads marker u c :
 material_constructor_term owner ui marker u (refine_active_constructor heads c) =
 material_constructor_term owner ui marker u c.
Proof.
 induction c; cbn; [reflexivity|]. now rw refine_active_field_material IHc.
Qed.
Section Expansion.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Fixpoint generic_refine_active_field heads Γ t f
 (checked : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct checked} :
 generic_field_expansion_using abstracts Σ owner md heads Γ t (refine_active_field heads f)
with generic_refine_active_constructor heads Γ marker u t c
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct checked} :
 generic_container_expansion_using abstracts Σ owner md heads Γ marker u t (refine_active_constructor heads c).
Proof.
 - destruct checked; cbn.
   + apply refine_active_closed_checked. assumption.
   + eapply gfe_recursive; eassumption.
   + eapply gfe_active; eassumption.
   + apply gfe_product; [assumption|eapply generic_refine_active_field; eassumption].
   + apply gfe_let. eapply generic_refine_active_field; eassumption.
   + eapply gfe_reduction; [eassumption|eapply generic_refine_active_field; eassumption].
   + eapply gfe_open; try eassumption.
     match goal with H : All2 _ _ children |- _ => revert H end.
     generalize body.(ind_ctors). generalize children. fix fields 3.
     intros kids cds evidence. destruct evidence as [|cd child cds kids [abstracted [abstraction expanded]] tail]; cbn; constructor.
     * exists abstracted. split; [exact abstraction|]. eapply generic_refine_active_constructor; exact expanded.
     * exact (fields _ _ tail).
   + apply gfe_up. eapply generic_refine_active_field; eassumption.
   + apply gfe_upA. eapply generic_refine_active_field; eassumption.
 - destruct checked; cbn.
   + apply gce_result. assumption.
   + apply gce_field; [eapply generic_refine_active_field|eapply generic_refine_active_constructor]; eassumption.
   + apply gce_let. eapply generic_refine_active_constructor; eassumption.
   + eapply gce_reduction; [eassumption|eapply generic_refine_active_constructor; eassumption].
Defined.
End Expansion.

(** Copy allocation depends only on opening nodes. Recovering a product spine
    or an active call neither inserts nor removes an opening. *)
From MetaRocq.SetModel Require Import NestedExpansionNumbering.
Lemma refine_active_closed_copy_count heads t :
 nested_field_copy_count (refine_active_closed heads t) = 0.
Proof.
 induction t; cbn; try reflexivity.
 - destruct (active_absent heads t1); cbn; [exact IHt2|reflexivity].
 - match goal with |- context [active_headb heads ?ind ?inst] => destruct (active_headb heads ind inst); reflexivity end.
Qed.
Fixpoint refine_active_field_copy_count heads f {struct f} :
 nested_field_copy_count (refine_active_field heads f) = nested_field_copy_count f
with refine_active_constructor_copy_count heads c {struct c} :
 nested_constructor_copy_count (refine_active_constructor heads c) = nested_constructor_copy_count c.
Proof.
 - destruct f; cbn; try reflexivity.
   + apply refine_active_closed_copy_count.
   + apply refine_active_field_copy_count.
   + f_equal. induction constructors as [|c cs IH]; cbn; [reflexivity|].
     now rw refine_active_constructor_copy_count IH.
   + apply refine_active_field_copy_count.
   + apply refine_active_field_copy_count.
 - destruct c; cbn; [reflexivity|]. now rw refine_active_field_copy_count refine_active_constructor_copy_count.
Qed.

(* ---- run 212: merged from NestedGenericNumbering.v ---- *)
Module NestedGenericNumbering.
(** Generic expansion exposes positive active-head spines before executable
    copy numbering. Refinement retains the exact material source and allocation
    counts; numbering retains erasure, density, uniqueness and lookup guarantees. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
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
End NestedGenericNumbering.

(* ---- run 212: merged from NestedRepeatedSpecialization.v ---- *)
Module NestedRepeatedSpecialization.
(** PLDI 2026, section 3.1: specialization removes one layer of nesting.
    Revisit specialized constructor views before numbering. Newly opened
    children are processed on the next pass, so each pass is structurally
    recursive. Source evidence records the chosen uniform count; it is never
    recomputed from an apparently larger uniform prefix. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion NestedGenericActiveRefinement.NestedGenericNumbering MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
#[local] Arguments existT {A P}.
Local Open Scope type_scope.
Section Specialize.
Context {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

(** The provider inspects checked source views. Its result must justify the
    replacement for this exact source and lexical context. Returning a closed
    leaf is permitted, but is not a claim that all nesting has been removed. *)
Record generic_reopening := {
 reopening_view : list nesting_head -> term -> nested_expanded_field;
 reopening_checked : forall heads Γ t, no_block_occ owner Γ t ->
   generic_field_expansion_using abstracts Σ owner md heads Γ t (reopening_view heads t)
}.
Context (reopen : generic_reopening).
Fixpoint respecialize_field heads f :=
 match f with
 | nef_closed t => reopening_view reopen heads t
 | nef_recursive i args => nef_recursive i args
 | nef_active ind u args => nef_active ind u args
 | nef_product na sA sB A B => nef_product na sA sB A (respecialize_field heads B)
 | nef_open ind u args marker children => nef_open ind u args marker
     (map (respecialize_constructor ((marker,u)::heads)) children)
 | nef_up s s' B => nef_up s s' (respecialize_field heads B)
 | nef_upA T s' B => nef_upA T s' (respecialize_field heads B)
 end
with respecialize_constructor heads c :=
 match c with
 | nec_result args => nec_result args
 | nec_field na sA sB A B => nec_field na sA sB
     (respecialize_field heads A) (respecialize_constructor heads B)
 end.

Fixpoint generic_respecialize_field heads Γ t f
 (checked : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct checked} :
 generic_field_expansion_using abstracts Σ owner md heads Γ t (respecialize_field heads f)
with generic_respecialize_constructor heads Γ marker u t c
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct checked} :
 generic_container_expansion_using abstracts Σ owner md heads Γ marker u t (respecialize_constructor heads c).
Proof.
 - destruct checked as [heads Γ t absent |heads Γ i args body found count absent |
    heads Γ ind u args member absent |heads Γ na sA sB A B f absent checked |
    heads Γ na s b A B T f checked |heads Γ t reduct f reduced checked |
    heads Γ ind u args container body nrec marker children declared single independent zero foreign parameters prefix count absent closed missing different fresh_heads fresh_args children_ok marker_zero |
    heads Γ s s' A f checked |heads Γ T s' A f checked].
   + exact (reopening_checked reopen heads Γ t absent).
   + eapply gfe_recursive; eassumption.
   + eapply gfe_active; eassumption.
   + cbn. apply gfe_product; [exact absent|]. exact (generic_respecialize_field _ _ _ _ checked).
   + apply gfe_let. exact (generic_respecialize_field _ _ _ _ checked).
   + eapply gfe_reduction; [exact reduced|]. exact (generic_respecialize_field _ _ _ _ checked).
   + assert (new_children : All2 (fun cd child => ∑ abstracted,
       abstracts Σ ind marker container body cd nrec abstracted *
       generic_container_expansion_using abstracts Σ owner md ((marker,u)::heads) Γ marker u
         (nested_generic_constructor_instance u nrec args container body abstracted) child)
       body.(ind_ctors) (map (respecialize_constructor ((marker,u)::heads)) children)).
     { revert children children_ok. generalize body.(ind_ctors). fix loop 3.
       intros cds cs evidence. destruct evidence as [|cd child cds cs [abstracted [abstraction expanded]] tail].
       - constructor.
       - constructor; [|exact (loop _ _ tail)]. exists abstracted. split; [exact abstraction|].
         exact (generic_respecialize_constructor _ _ _ _ _ _ expanded). }
     eapply gfe_open; eassumption.
   + cbn. apply gfe_up. exact (generic_respecialize_field _ _ _ _ checked).
   + cbn. apply gfe_upA. exact (generic_respecialize_field _ _ _ _ checked).
 - destruct checked as [heads Γ marker u args absent |
    heads Γ marker u na sA sB A B field rest field_ok rest_ok |
    heads Γ marker u na s b A B T c checked |heads Γ marker u t reduct c reduced checked].
   + now apply gce_result.
   + apply gce_field.
     * exact (generic_respecialize_field _ _ _ _ field_ok).
     * exact (generic_respecialize_constructor _ _ _ _ _ _ rest_ok).
   + apply gce_let. exact (generic_respecialize_constructor _ _ _ _ _ _ checked).
   + eapply gce_reduction; [exact reduced|]. exact (generic_respecialize_constructor _ _ _ _ _ _ checked).
Defined.

(** A finite schedule of source-preserving passes. This does not assert a
    universal bound on the number of passes needed for arbitrary declarations. *)
Fixpoint generic_specialize_passes passes heads Γ marker u t
 (input : ∑ c, generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) :=
 match passes with
 | 0 => input
 | S n => generic_specialize_passes n heads Γ marker u t
     (existT (respecialize_constructor heads input.π1) (generic_respecialize_constructor heads Γ marker u t input.π1 input.π2))
 end.
End Specialize.

(** Detect the particular loss of structure addressed here: no constant leaf,
    product domain, direct-call argument or result index hides an active name.
    Opening arguments are represented by their specialized children. This
    inspection does not validate residual arguments or capture admissibility. *)
Fixpoint nested_active_field_exposed heads f : bool :=
 match f with
 | nef_closed t => active_absent heads t
 | nef_recursive _ args | nef_active _ _ args => forallb (active_absent heads) args
 | nef_product _ _ _ A B => active_absent heads A && nested_active_field_exposed heads B
 | nef_open _ u _ marker children => forallb (nested_active_constructor_exposed ((marker,u)::heads)) children
 | nef_up _ _ B => nested_active_field_exposed heads B
 | nef_upA _ _ B => nested_active_field_exposed heads B
 end
with nested_active_constructor_exposed heads c : bool :=
 match c with
 | nec_result args => forallb (active_absent heads) args
 | nec_field _ _ _ A B => nested_active_field_exposed heads A && nested_active_constructor_exposed heads B
 end.

Section Block.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 (reopen : generic_reopening generic_reduction_abstraction Σ owner md).
Definition generic_specialized_block_sources (passes : nat) (checked : generic_block_positive Σ owner md) :
 All (fun source => ∑ c, generic_container_expansion Σ owner md [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
   (nested_block_constructor_sources md).
Proof.
 pose proof (generic_block_expanded_sources Σ owner md checked) as sources.
 induction sources as [|source sources [c evidence] tail IH]; constructor; [|exact IH].
 exact (generic_specialize_passes _ Σ owner md reopen passes [] []
   (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) (existT c evidence)).
Defined.
Theorem generic_number_specialized_block (passes : nat) : generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
     (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
     (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered)%type.
Proof.
 intro checked. apply generic_number_expanded_sources.
 exact (generic_specialized_block_sources passes checked).
Defined.
End Block.
End NestedRepeatedSpecialization.
