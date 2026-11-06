(* Distributed under the terms of the MIT license. *)
(** Read actual emitted constructor terms into the ordinary finite backend.
    Equality with the assembled constructor type checks all annotations. This
    is a target reader, not a restriction on production source positivity. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICReflect.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedFiniteTarget NestedMutualDeclarations NestedMutualSyntax.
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
