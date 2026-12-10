(* Distributed under the terms of the MIT license. *)
(** Ordinary mutual targets for the nullary catalog fragment. Family numbers
    are retained verbatim; original/copy provenance is external to this backend.
    No parameter, capture, index or non-nullary field is silently erased. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations
 NestedMutualChecking SupportedSpec SupportedDec.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition finite_field := (aname * nat)%type.
Record finite_family := { ff_name : ident; ff_constructors : list (ident * list finite_field) }.
Fixpoint finite_constructor_view (fields : list finite_field) :=
 match fields with [] => ncv_result []
 | (na,i)::rest => ncv_argument na Sort.type0 Sort.type0 (nfv_recursive i []) (finite_constructor_view rest)
 end.
Definition finite_family_view b : nested_body_view :=
 {| nbv_name := b.(ff_name); nbv_captures := []; nbv_indices := [];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := map (fun c => (c.1,finite_constructor_view c.2)) b.(ff_constructors) |}.
Definition finite_target target bs :=
 nested_declaration_block target Monomorphic_ctx [] (map finite_family_view bs) [].
Definition finite_fields_bounded n (fields : list finite_field) := forallb (fun field => (binder_relevance field.1 == Relevant) && (field.2 <? n)) fields.
Definition finite_target_bounded bs :=
 forallb (fun b => forallb (fun c => finite_fields_bounded #|bs| c.2) b.(ff_constructors)) bs.
Lemma finite_constructor_result fields : nested_constructor_result (finite_constructor_view fields) = [].
Proof. induction fields as [|[na i] rest IH]; cbn; auto. Qed.
Lemma finite_body_lookup target bs i b : nth_error bs i = Some b ->
 nth_error (finite_target target bs).(ind_bodies) i =
 Some (nested_declaration_body target [] #|bs| [] i (finite_family_view b)).
Proof.
 intro found. unfold finite_target, nested_declaration_block. cbn [ind_bodies].
 rw length_map app_nil_r nth_error_mapi nth_error_map found. reflexivity.
Qed.
Lemma finite_body_count target bs : #|(finite_target target bs).(ind_bodies)| = #|bs|.
Proof. unfold finite_target, nested_declaration_block; cbn. now rw mapi_length length_app length_map Nat.add_0_r. Qed.
Section Target.
Context (source target : kername) (bs : list finite_family).
Let md := finite_target target bs.
Lemma finite_ref_valid Γ i : i < #|bs| -> nested_field_valid source target md #|bs| Γ (nfv_recursive i []).
Proof.
 intro bound. destruct (nth_error bs i) as [b|] eqn:found.
 - apply nfv_valid_recursive with (body := nested_declaration_body target [] #|bs| [] i (finite_family_view b));
   [exact bound|now apply finite_body_lookup|reflexivity|constructor].
 - apply nth_error_None in found. lia.
Qed.
Lemma finite_constructor_valid Γ fields : finite_fields_bounded #|bs| fields ->
 nested_constructor_valid source target md #|bs| Γ (finite_constructor_view fields).
Proof.
 induction fields as [|[na i] rest IH] in Γ |- *; cbn; [intro; constructor; constructor|].
 move=> /andP [/andP [relevant first] others]. apply ncv_valid_argument;
 [apply finite_ref_valid; now apply Nat.ltb_lt|now apply IH].
Qed.
Section Checking.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Let staged := arities_env Σ target md.
Lemma finite_family_typed Γ i : i < #|bs| -> wf_local staged Γ ->
 staged ⨾ Γ ⊢ tInd (mkInd target i) [] [] : tSort Sort.type0.
Proof.
 intros bound local. destruct (nth_error bs i) as [b|] eqn:found; [|apply nth_error_None in found; lia].
 replace Sort.type0 with (subst_instance_sort [] Sort.type0) by
   (apply closedu_subst_instance_univ; reflexivity).
 eapply type_Ind with (mdecl := arities_decl md)
   (idecl := arities_body (nested_declaration_body target [] #|bs| [] i (finite_family_view b)));
 [exact local| |reflexivity|constructor].
 split; [left; reflexivity|]. cbn [arities_decl ind_bodies].
 rw nth_error_map. unfold md. rw (finite_body_lookup _ _ _ _ found). reflexivity.
Qed.
Lemma finite_field_typed Γ (na : aname) i : binder_relevance na = Relevant -> i < #|bs| -> wf_local staged Γ ->
 lift_typing typing staged Γ (j_vass_s na (tInd (mkInd target i) [] []) Sort.type0).
Proof. intros relevant bound local. split; [exact tt|]. exists Sort.type0. split; [now apply finite_family_typed|constructor; split; [reflexivity|now rw relevant]]. Qed.
Lemma finite_constructor_typed Γ fields result : finite_fields_bounded #|bs| fields -> result < #|bs| ->
 wf_local staged Γ -> nested_constructor_typed staged target [] #|bs| result Sort.type0 Γ (finite_constructor_view fields).
Proof.
 induction fields as [|[na i] rest IH] in Γ |- *; cbn.
 - intros bounded result_bound local. apply nct_result. now apply finite_family_typed.
 - move=> /andP [/andP [relevant first] others] result_bound local. apply Nat.ltb_lt in first. apply eqb_eq in relevant.
   apply nct_argument; [now apply finite_field_typed|].
   apply IH; [exact others|exact result_bound|].
   apply localenv_cons_abs; [exact local|now apply finite_field_typed].
Qed.
Lemma finite_constructor_small fields :
 Forall (fun s => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) s Sort.type0) (nested_constructor_universes (finite_constructor_view fields)).
Proof.
 induction fields as [|[na i] rest IH]; cbn; [constructor|].
 apply List.Forall_app. split; [exact IH|]. constructor; [right; reflexivity|constructor].
Qed.
Lemma finite_body_checked result b : result < #|bs| ->
 forallb (fun c => finite_fields_bounded #|bs| c.2) b.(ff_constructors) ->
 nested_body_check Σ source target md #|bs| [] result (finite_family_view b).
Proof.
 intros result_bound bounded. constructor.
 - apply type_Sort; [constructor|apply wf_sort_type0].
 - cbn [finite_family_view nbv_constructors]. apply All_map. apply forall_nth_error_All.
   intros k [name fields] found. have fields_bound : finite_fields_bounded #|bs| fields.
   { apply (proj1 (forallb_forall _ _) bounded (name,fields)). now apply nth_error_In in found. }
   constructor.
   + now apply finite_constructor_valid.
   + unfold nested_constructor_parameters. cbn. now rw finite_constructor_result.
   + apply finite_constructor_typed; [exact fields_bound|exact result_bound|constructor].
   + cbn. rw finite_constructor_result. constructor.
 - split; [constructor; left; reflexivity|constructor]. unfold check_constructors_smaller. cbn.
   repeat apply Forall_map. apply Forall_forall. intros [name fields] member. apply finite_constructor_small.
 - reflexivity.
Qed.
Theorem finite_bodies_checked : finite_target_bounded bs ->
 Alli (nested_body_check Σ source target md #|bs| []) 0 (map finite_family_view bs).
Proof.
 intro bounded. apply forall_nth_error_Alli. intros i view found. cbn.
 rw nth_error_map in found. destruct (nth_error bs i) as [b|] eqn:body; [|discriminate].
 inversion found; subst view. apply finite_body_checked.
 - apply nth_error_Some. rw body. discriminate.
 - apply (proj1 (forallb_forall _ _) bounded b). now apply nth_error_In in body.
Qed.
Theorem finite_target_checked : finite_target_bounded bs ->
 on_inductive (lift_typing typing) Σ target md.
Proof.
 intro bounded. unfold md, finite_target.
 apply (nested_declaration_block_checked Σ source target Monomorphic_ctx [] (map finite_family_view bs) []);
 [repeat constructor|constructor; constructor|constructor; constructor|].
 rw length_map app_nil_r. now apply finite_bodies_checked.
Qed.
End Checking.
End Target.

Definition finite_context target (fields : list finite_field) :=
 map (fun field => vass field.1 Sort.type0 (tInd (mkInd target field.2) [] [])) fields.
Lemma finite_constructor_fields target n fields :
 nested_constructor_fields target [] n (finite_constructor_view fields) = finite_context target fields.
Proof. induction fields as [|[na i] rest IH]; cbn; [reflexivity|now rw IH]. Qed.
Lemma finite_context_recursive target fields recs : rec_args_ok target recs (finite_context target fields).
Proof.
 induction fields as [|[na i] rest IH] in recs |- *; cbn; [reflexivity|].
 have all_true : forallb (fun _ : nat => true) recs = true.
 { apply forallb_forall. reflexivity. }
 rw all_true. apply IH.
Qed.
Lemma finite_context_plain target fields : plain_telb target (List.rev (finite_context target fields)).
Proof.
 unfold plain_telb. rw forallb_rev forallb_map. apply forallb_forall.
 intros [na i] member. cbn. now rw eqb_refl.
Qed.
Lemma finite_context_lets target fields :
 forallb (fun d => option_default (no_ind_occ target) d.(decl_body) true) (List.rev (finite_context target fields)).
Proof. rw forallb_rev forallb_map. apply forallb_forall. intros [na i] member. reflexivity. Qed.
Lemma finite_bodies_forallb target bs (P : one_inductive_body -> bool) :
 (forall i b, P (nested_declaration_body target [] #|bs| [] i (finite_family_view b))) ->
 forallb P (finite_target target bs).(ind_bodies).
Proof.
 intro each. unfold finite_target, nested_declaration_block. cbn [ind_bodies]. rw length_map app_nil_r.
 apply forallb_forall. intros body member. apply In_nth_error in member. destruct member as [i found].
 rw nth_error_mapi nth_error_map in found.
 destruct (nth_error bs i) as [b|]; [|discriminate]. inversion found; subst. apply each.
Qed.
Theorem finite_target_supported target bs : supported_declb target (finite_target target bs).
Proof.
 unfold supported_declb. apply orb_true_intro. right. unfold rel_blockb. apply finite_bodies_forallb.
 intros i b. cbn. rw !forallb_map. apply forallb_forall. intros [name fields] member. cbn.
 rw finite_constructor_fields List.rev_involutive.
 change (forallb (fun d => option_default (no_ind_occ target) d.(decl_body) true)
   (List.rev (finite_context target fields)) && rec_args_ok target [] (finite_context target fields) = true).
 now rw finite_context_lets finite_context_recursive.
Qed.
Theorem finite_target_plain target bs : plain_declb target (finite_target target bs).
Proof.
 unfold plain_declb. apply andb_true_intro. split.
 - unfold plain_positivityb. cbn [finite_target nested_declaration_block ind_params nested_binders_context].
   apply finite_bodies_forallb. intros i b. cbn. rw !forallb_map.
   apply forallb_forall. intros [name fields] member. cbn. rw finite_constructor_fields.
   apply finite_context_plain.
 - unfold sprop_elim_proofsb. apply finite_bodies_forallb. reflexivity.
Qed.

(** Read actual emitted constructor terms into the ordinary finite backend.
    Equality with the assembled constructor type checks all annotations. This
    is a target reader, not a restriction on production source positivity. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICReflect.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualSyntax.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition finite_constructor_type target n result fields :=
 nested_constructor_target target [] n result (nested_constructor_canonical Sort.type0 (finite_constructor_view fields)).
Fixpoint read_finite_fields target result t : option (list finite_field) :=
 match t with
 | tProd na _ _ (tInd ind [] []) B =>
   if ind.(inductive_mind) == target then
     option_map (cons (na,ind.(inductive_ind))) (read_finite_fields target result B) else None
 | tInd ind [] [] => if (ind.(inductive_mind) == target) && (ind.(inductive_ind) == result) then Some [] else None
 | _ => None
 end.
Definition read_finite_constructor target n result t :=
 match read_finite_fields target result t with
 | Some fields => if finite_fields_bounded n fields && (t == finite_constructor_type target n result fields)
     then Some fields else None
 | None => None
 end.
Lemma read_finite_constructor_sound target n result t fields :
 read_finite_constructor target n result t = Some fields ->
 finite_fields_bounded n fields /\ t = finite_constructor_type target n result fields.
Proof.
 unfold read_finite_constructor. destruct (read_finite_fields target result t) as [parsed|]; [|discriminate].
 destruct (finite_fields_bounded n parsed && (t == finite_constructor_type target n result parsed)) eqn:valid; [|discriminate].
 intro found. inversion found; subst parsed. move/andP: valid=> [bounds same]. split; [exact bounds|now apply eqb_eq].
Qed.
Fixpoint read_finite_constructors target n result (sources : list (ident * term)) :=
 match sources with
 | [] => Some []
 | (name,t)::rest =>
   match read_finite_constructor target n result t, read_finite_constructors target n result rest with
   | Some fields, Some others => Some ((name,fields)::others)
   | _,_ => None end
 end.
Definition finite_constructor_sources target n result cs :=
 map (fun c : ident * list finite_field => (c.1,finite_constructor_type target n result c.2)) cs.
Lemma read_finite_constructors_sound target n result sources cs :
 read_finite_constructors target n result sources = Some cs ->
 forallb (fun c => finite_fields_bounded n c.2) cs /\ finite_constructor_sources target n result cs = sources.
Proof.
 induction sources as [|[name t] rest IH] in cs |- *; cbn; [intro found; inversion found; split; reflexivity|].
 destruct (read_finite_constructor target n result t) as [fields|] eqn:first; [|discriminate].
 destruct (read_finite_constructors target n result rest) as [others|] eqn:tail; [|discriminate].
 intro found. inversion found; subst cs. destruct (read_finite_constructor_sound _ _ _ _ _ first) as [bounds same].
 destruct (IH others eq_refl) as [bounded exact]. split.
 - change (finite_fields_bounded n fields && forallb (fun c => finite_fields_bounded n c.2) others = true).
   now rw bounds bounded.
 - change ((name,finite_constructor_type target n result fields)::finite_constructor_sources target n result others = (name,t)::rest).
   now rw -same exact.
Qed.
Definition finite_family_sources := list (ident * list (ident * term)).
Fixpoint read_finite_families target n start (sources : finite_family_sources) :=
 match sources with
 | [] => Some []
 | (name,ctors)::rest =>
   match read_finite_constructors target n start ctors, read_finite_families target n (S start) rest with
   | Some cs, Some bs => Some ({|ff_name:=name;ff_constructors:=cs|}::bs)
   | _,_ => None end
 end.
Fixpoint finite_sources target n start bs : finite_family_sources :=
 match bs with
 | [] => []
 | b::rest => (b.(ff_name),finite_constructor_sources target n start b.(ff_constructors))::finite_sources target n (S start) rest
 end.
Lemma read_finite_families_sound target n sources : forall start bs,
 read_finite_families target n start sources = Some bs ->
 #|bs| = #|sources| /\
 forallb (fun b => forallb (fun c => finite_fields_bounded n c.2) b.(ff_constructors)) bs /\
 finite_sources target n start bs = sources.
Proof.
 induction sources as [|[name ctors] rest IH]; intros start bs; cbn; [intro found; inversion found; repeat split; reflexivity|].
 destruct (read_finite_constructors target n start ctors) as [cs|] eqn:parsed; [|discriminate].
 destruct (read_finite_families target n (S start) rest) as [others|] eqn:tail; [|discriminate].
 intro found. inversion found; subst bs.
 destruct (read_finite_constructors_sound _ _ _ _ _ parsed) as [bounded exact].
 destruct (IH _ _ tail) as [size [bounds same]]. cbn [length finite_sources ff_name ff_constructors forallb]. repeat split.
 - now rw size.
 - now rw bounded bounds.
 - now rw exact same.
Qed.
Definition read_finite_target target sources := read_finite_families target #|sources| 0 sources.
Theorem read_finite_target_sound target sources bs : read_finite_target target sources = Some bs ->
 finite_target_bounded bs /\ finite_sources target #|bs| 0 bs = sources.
Proof.
 intro found. destruct (read_finite_families_sound _ _ _ _ _ found) as [size [bounded same]].
 unfold finite_target_bounded. rw size. split; assumption.
Qed.
(** The reconstructed terms are the actual constructor types in metadata. *)
Lemma finite_constructor_metadata target n result name fields :
 (nested_declaration_constructor target [] n [] result Sort.type0 (name,finite_constructor_view fields)).(cstr_type) =
 finite_constructor_type target n result fields.
Proof. reflexivity. Qed.
Lemma finite_target_sources target bs :
 mapi (fun i b => (b.(ind_name),map (fun cd => (cd.(cstr_name),cd.(cstr_type))) b.(ind_ctors)))
   (finite_target target bs).(ind_bodies) = finite_sources target #|bs| 0 bs.
Proof.
 unfold finite_target, nested_declaration_block. cbn [ind_bodies]. rw length_map app_nil_r.
 unfold mapi. generalize #|bs| as n. intro n. generalize 0 as start.
 induction bs as [|b bs IH]; intro start; cbn; [reflexivity|].
 rw !map_map IH. reflexivity.
Qed.
Theorem read_finite_target_exact target sources bs : read_finite_target target sources = Some bs ->
 mapi (fun i b => (b.(ind_name),map (fun cd => (cd.(cstr_name),cd.(cstr_type))) b.(ind_ctors)))
   (finite_target target bs).(ind_bodies) = sources.
Proof. intro parsed. rw finite_target_sources. exact (proj2 (read_finite_target_sound _ _ _ parsed)). Qed.

Fixpoint name_finite_terms (names : list ident) (terms : list term) : option (list (ident * term)) :=
 match names,terms with
 | [],[] => Some []
 | name::names,t::terms => option_map (cons (name,t)) (name_finite_terms names terms)
 | _,_ => None
 end.
Lemma name_finite_terms_exact names terms named : name_finite_terms names terms = Some named ->
 map fst named = names /\ map snd named = terms.
Proof.
 induction names as [|name names IH] in terms,named |- *; destruct terms as [|t terms]; cbn; try discriminate.
 - intro found. inversion found; split; reflexivity.
 - destruct (name_finite_terms names terms) as [tail|] eqn:rest; [|discriminate].
   intro found. inversion found; subst named. destruct (IH _ _ rest) as [left right].
   cbn. split; [now rw left|now rw right].
Qed.
Fixpoint name_finite_emissions (labels : list (ident * list ident)) (outputs : list (option (list term))) : option finite_family_sources :=
 match labels,outputs with
 | [],[] => Some []
 | (name,names)::labels,Some terms::outputs =>
   match name_finite_terms names terms,name_finite_emissions labels outputs with
   | Some cs,Some bs => Some ((name,cs)::bs)
   | _,_ => None end
 | _,_ => None
 end.
Lemma name_finite_emissions_exact labels outputs named : name_finite_emissions labels outputs = Some named ->
 map (fun b => (b.1,map fst b.2)) named = labels /\
 map (fun b => Some (map snd b.2)) named = outputs.
Proof.
 induction labels as [|[name names] labels IH] in outputs,named |- *;
 destruct outputs as [|[terms|] outputs]; cbn; try discriminate.
 - intro found. inversion found; split; reflexivity.
 - destruct (name_finite_terms names terms) as [cs|] eqn:terms_named; [|discriminate].
   destruct (name_finite_emissions labels outputs) as [bs|] eqn:rest; [|discriminate].
   intro found. inversion found; subst named.
   destruct (name_finite_terms_exact _ _ _ terms_named) as [names_same terms_same].
   destruct (IH _ _ rest) as [labels_same outputs_same]. cbn.
   split; [now rw names_same labels_same|now rw terms_same outputs_same].
Qed.
Definition read_finite_emissions target labels outputs :=
 match name_finite_emissions labels outputs with
 | Some sources => read_finite_target target sources
 | None => None end.
Lemma finite_metadata_names bodies :
 map (fun b => (b.1,map fst b.2))
   (mapi (fun i b => (b.(ind_name),map (fun cd => (cd.(cstr_name),cd.(cstr_type))) b.(ind_ctors))) bodies) =
 map (fun b => (b.(ind_name),map cstr_name b.(ind_ctors))) bodies.
Proof.
 unfold mapi. generalize 0 as start. induction bodies as [|b rest IH]; intro start; cbn; [reflexivity|].
 rw map_map IH. reflexivity.
Qed.
Lemma finite_metadata_terms bodies :
 map (fun b => Some (map snd b.2))
   (mapi (fun i b => (b.(ind_name),map (fun cd => (cd.(cstr_name),cd.(cstr_type))) b.(ind_ctors))) bodies) =
 map (fun b => Some (map cstr_type b.(ind_ctors))) bodies.
Proof.
 unfold mapi. generalize 0 as start. induction bodies as [|b rest IH]; intro start; cbn; [reflexivity|].
 rw map_map IH. reflexivity.
Qed.
Theorem read_finite_emissions_sound target labels outputs bs : read_finite_emissions target labels outputs = Some bs ->
 finite_target_bounded bs /\
 map (fun b => (b.(ind_name),map cstr_name b.(ind_ctors))) (finite_target target bs).(ind_bodies) = labels /\
 map (fun b => Some (map cstr_type b.(ind_ctors))) (finite_target target bs).(ind_bodies) = outputs.
Proof.
 unfold read_finite_emissions. destruct (name_finite_emissions labels outputs) as [sources|] eqn:named; [|discriminate].
 intro parsed. split; [exact (proj1 (read_finite_target_sound _ _ _ parsed))|].
 pose proof (read_finite_target_exact _ _ _ parsed) as same.
 destruct (name_finite_emissions_exact _ _ _ named) as [names terms].
 rw -same in names,terms. split.
 - now rw finite_metadata_names in names.
 - now rw finite_metadata_terms in terms.
Qed.
