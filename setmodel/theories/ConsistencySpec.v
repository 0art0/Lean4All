(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Export SupportedSpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

(** * Consistency

    REVIEW SURFACE.  Proved in [Consistency.v] for every model of
    [SetTheory.IZFU], for typing at the structural guard
    [structural_guard_checker]: an environment with supported inductive
    types ([only_supported]) and no axioms proves neither [forall P : SProp, P]
    nor [forall P : Prop, P], and no empty inductive type has a closed
    inhabitant.  Below, the same with the axioms of [safe_axiom_type]. *)

(** No constant without a body, but the quotient constants. *)
Definition axiom_free (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with
                   | ConstantDecl cb => cb.(cst_quot) = None -> cb.(cst_body) <> None
                   | InductiveDecl _ => True end)
    Σ.(declarations).

(** Consistency statements for the explicitly annotated product
    [forall P, P] at each propositional sort. *)
Module Type ConsistencySig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> axiom_free Σ.1 ->
    @typing sprop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> axiom_free Σ.1 ->
    @typing prop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> axiom_free Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.

End ConsistencySig.

(** ** Axioms

    An axiom is admitted when its type, read in the declarations before it,
    has one of the shapes below.  The inductive types and constants a shape
    mentions are recognised by the shape of their declarations, not by name.
    Names, universes and the annotations the model does not read are not
    matched (exceptions: [streicher_k_type], [funext_type],
    [quot_sound_type]).  Other axioms, e.g. Rocq's [eq_rect_eq], are not
    covered. *)

Definition prop_sort (s : sort) : bool := Sort.is_propositional s.
Definition type_sort (s : sort) : bool := negb (Sort.is_propositional s).

(** The only inductive type of a block of shape [shape] in [decls]. *)
Definition ind_shaped (shape : mutual_inductive_body -> bool) (decls : global_declarations)
    (ind : inductive) : bool :=
  match lookup_global decls ind.(inductive_mind), ind.(inductive_ind) with
  | Some (InductiveDecl mdecl), 0 => shape mdecl
  | _, _ => false
  end.

(** A constant of shape [shape] in [decls]. *)
Definition const_shaped (shape : constant_body -> bool) (decls : global_declarations) (c : kername) : bool :=
  match lookup_global decls c with
  | Some (ConstantDecl cb) => shape cb
  | _ => false
  end.

(** [Inductive eq (A : Type) (x : A) : A -> Prop := eq_refl : eq A x x], [A] in any sort. *)
Definition eq_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tRel 0 |};
                      {| decl_body := None; decl_type := tSort _ |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [{| decl_body := None; decl_type := tRel 1 |}];
                        ind_ctors := [{| cstr_args := []; cstr_indices := [tRel 0] |}] |}] |} =>
    prop_sort s
  | _ => false
  end.

(** [Inductive Nonempty (A : Sort u) : Prop := intro : A -> Nonempty A] (Lean),
    or Rocq's [inhabited]; [A] in any sort. *)
Definition nonempty_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 1;
       ind_params := [{| decl_body := None; decl_type := tSort _ |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None; decl_type := tRel 0 |}];
                                         cstr_indices := [] |}] |}] |} =>
    prop_sort s
  | _ => false
  end.

(** [Inductive I (A B : Prop) : Prop := c : a -> b -> I A B], [ta a], [tb b]. *)
Definition two_field_shape (ta tb : term -> bool) (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tSort sB |};
                      {| decl_body := None; decl_type := tSort sA |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None; decl_type := b |};
                                                       {| decl_body := None; decl_type := a |}];
                                         cstr_indices := [] |}] |}] |} =>
    forallb prop_sort [sA; sB; s] && ta a && tb b
  | _ => false
  end.

(** [Inductive and (A B : Prop) : Prop := conj : A -> B -> and A B]. *)
Definition and_shape : mutual_inductive_body -> bool :=
  two_field_shape (fun a => match a with tRel 1 => true | _ => false end)
                  (fun b => match b with tRel 1 => true | _ => false end).

(** Lean's [structure Iff (a b : Prop) : Prop where intro :: mp : a -> b mpr : b -> a],
    possibly with primitive projections. *)
Definition Iff_shape : mutual_inductive_body -> bool :=
  two_field_shape (fun a => match a with tProd _ _ s (tRel 1) (tRel 1) => prop_sort s | _ => false end)
                  (fun b => match b with tProd _ _ s (tRel 1) (tRel 3) => prop_sort s | _ => false end).

(** [Definition iff (A B : Prop) : Prop := and (A -> B) (B -> A)]. *)
Definition iff_shape (decls : global_declarations) (cb : constant_body) : bool :=
  match cb.(cst_body) with
  | Some (tLambda _ _ l1 (tSort sA) _ (tLambda _ _ l2 (tSort sB) _
      (tInd a _ [tProd _ _ s1 (tRel 1) (tRel 1); tProd _ _ s2 (tRel 0) (tRel 2)]))) =>
    forallb prop_sort [sA; sB; s1; s2] && type_sort l1 && type_sort l2 && ind_shaped and_shape decls a
  | _ => false
  end.

(** [tRel 1 <-> tRel 0], with Rocq's [iff] or Lean's [Iff]. *)
Definition is_iff (decls : global_declarations) (t : term) : bool :=
  match t with
  | tApp _ _ a1 _ _ (tApp _ _ a2 _ _ (tConst c _) (tRel 1)) (tRel 0) =>
    type_sort a1 && type_sort a2 && const_shaped (iff_shape decls) decls c
  | tInd i _ [tRel 1; tRel 0] => ind_shaped Iff_shape decls i
  | _ => false
  end.

(** [forall (P : Prop) (p q : P), p = q] *)
Definition proof_irrelevance_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sP) (tProd _ _ s2 (tRel 0) (tProd _ _ s3 (tRel 1)
      (tInd e _ [tRel 2; tRel 1; tRel 0]))) =>
    forallb prop_sort [sP; s1; s2; s3] && ind_shaped eq_shape decls e
  | _ => false
  end.

(** [forall (U : Type) (x y : U) (p q : x = y), p = q] *)
Definition uip_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tRel 0) (tProd _ _ s3 (tRel 1)
      (tProd _ _ s4 (tInd e1 _ [tRel 2; tRel 1; tRel 0])
      (tProd _ _ s5 (tInd e2 _ [tRel 3; tRel 2; tRel 1])
        (tInd e3 _ [tInd e4 _ [tRel 4; tRel 3; tRel 2]; tRel 1; tRel 0]))))) =>
    forallb prop_sort [s1; s2; s3; s4; s5] && forallb (ind_shaped eq_shape decls) [e1; e2; e3; e4]
  | _ => false
  end.

(** [forall (U : Type) (x : U) (p : x = x), p = eq_refl x] *)
Definition uip_refl_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tRel 0)
      (tProd _ _ s3 (tInd e1 _ [tRel 1; tRel 0; tRel 0])
        (tInd e2 _ [tInd e3 _ [tRel 2; tRel 1; tRel 1]; tRel 0; tConstruct e4 0 _ [tRel 2; tRel 1]]))) =>
    forallb prop_sort [s1; s2; s3] && forallb (ind_shaped eq_shape decls) [e1; e2; e3; e4]
  | _ => false
  end.

(** [forall (U : Type) (x : U) (P : x = x -> Prop), P (eq_refl x) -> forall p, P p];
    the premise [P (eq_refl x)] must be annotated as a proposition. *)
Definition streicher_k_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tRel 0)
      (tProd _ _ s3 (tProd _ _ _ (tInd e1 _ [tRel 1; tRel 0; tRel 0]) (tSort sP))
      (tProd _ sh s4 (tApp _ _ a1 _ _ (tRel 0) (tConstruct e2 0 _ [tRel 2; tRel 1]))
      (tProd _ _ s5 (tInd e3 _ [tRel 3; tRel 2; tRel 2]) (tApp _ _ a2 _ _ (tRel 2) (tRel 0)))))) =>
    forallb prop_sort [s1; s2; s3; s4; s5; sP; sh] && type_sort a1 && type_sort a2 &&
    forallb (ind_shaped eq_shape decls) [e1; e2; e3]
  | _ => false
  end.

(** [forall P Q : Prop, (P <-> Q) -> P = Q] *)
Definition propext_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sP) (tProd _ _ s2 (tSort sQ)
      (tProd _ _ s3 H (tInd e _ [tSort sR; tRel 2; tRel 1]))) =>
    forallb prop_sort [sP; sQ; sR; s1; s2; s3] && is_iff decls H && ind_shaped eq_shape decls e
  | _ => false
  end.

(** [forall (A : Type) (B : A -> Type) (f g : forall x, B x), (forall x, f x = g x) -> f = g];
    the types of [f] and [g] must carry equal annotations. *)
Definition funext_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tProd _ _ _ (tRel 0) (tSort _))
      (tProd _ _ s3 (tProd _ fA fB (tRel 1) (tApp _ _ af _ _ (tRel 1) (tRel 0)))
      (tProd _ _ s4 (tProd _ gA gB (tRel 2) (tApp _ _ ag _ _ (tRel 2) (tRel 0)))
      (tProd _ _ s5 (tProd _ _ s6 (tRel 3)
          (tInd e1 _ [tApp _ _ _ _ _ (tRel 3) (tRel 0); tApp _ _ a1 _ _ (tRel 2) (tRel 0);
                      tApp _ _ a2 _ _ (tRel 1) (tRel 0)]))
        (tInd e2 _ [tProd _ _ _ (tRel 4) (tApp _ _ _ _ _ (tRel 4) (tRel 0)); tRel 2; tRel 1]))))) =>
    forallb prop_sort [s1; s2; s3; s4; s5; s6] && forallb type_sort [fB; af; ag; a1; a2] &&
    (fA == gA) && (fB == gB) && forallb (ind_shaped eq_shape decls) [e1; e2]
  | _ => false
  end.

(** [Inductive or (A B : Prop) : Prop := or_introl : A -> or A B | or_intror : B -> or A B]. *)
Definition or_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tSort sB |};
                      {| decl_body := None; decl_type := tSort sA |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None; decl_type := tRel 1 |}];
                                         cstr_indices := [] |};
                                      {| cstr_args := [{| decl_body := None; decl_type := tRel 0 |}];
                                         cstr_indices := [] |}] |}] |} =>
    forallb prop_sort [sA; sB; s]
  | _ => false
  end.

(** [Inductive False : Prop :=]. *)
Definition False_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 0; ind_params := [];
       ind_bodies := [{| ind_sort := s; ind_indices := []; ind_ctors := [] |}] |} => prop_sort s
  | _ => false
  end.

(** [Definition not (A : Prop) : Prop := A -> False]. *)
Definition not_shape (decls : global_declarations) (cb : constant_body) : bool :=
  match cb.(cst_body) with
  | Some (tLambda _ _ l (tSort sA) _ (tProd _ _ s (tRel 0) (tInd f _ []))) =>
    prop_sort sA && prop_sort s && type_sort l && ind_shaped False_shape decls f
  | _ => false
  end.

(** [~ tRel 0], as [not] or [-> False]. *)
Definition is_not (decls : global_declarations) (t : term) : bool :=
  match t with
  | tApp _ _ a _ _ (tConst c _) (tRel 0) => type_sort a && const_shaped (not_shape decls) decls c
  | tProd _ _ s (tRel 0) (tInd f _ []) => prop_sort s && ind_shaped False_shape decls f
  | _ => false
  end.

(** [forall P : Prop, P \/ ~ P] *)
Definition classic_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sP) (tInd o _ [tRel 0; N]) =>
    prop_sort s1 && prop_sort sP && is_not decls N && ind_shaped or_shape decls o
  | _ => false
  end.

(** [forall (A : Sort u), Nonempty A -> A] (Lean's [Classical.choice], or Rocq's
    with [inhabited]), [A] in [Type] or in a propositional sort. *)
Definition choice_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sA) (tProd _ s2 s3 (tInd n _ [tRel 0]) (tRel 1)) =>
    prop_sort s2 && ind_shaped nonempty_shape decls n &&
    ((type_sort s1 && type_sort s3) || (prop_sort sA && prop_sort s1 && prop_sort s3))
  | _ => false
  end.

(** [Inductive ex (A : Type) (P : A -> Prop) : Prop := ex_intro : forall x, P x -> ex A P]
    for [prop_sort], [sig] (in [Type]) for [type_sort]. *)
Definition sigma_shape (ps : sort -> bool) (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tProd _ _ _ (tRel 0) (tSort sP) |};
                      {| decl_body := None; decl_type := tSort _ |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None;
                                                          decl_type := tApp _ _ sa _ _ (tRel 1) (tRel 0) |};
                                                       {| decl_body := None; decl_type := tRel 1 |}];
                                         cstr_indices := [] |}] |}] |} =>
    ps s && prop_sort sP && type_sort sa
  | _ => false
  end.

Definition ex_shape : mutual_inductive_body -> bool := sigma_shape prop_sort.
Definition sig_shape : mutual_inductive_body -> bool := sigma_shape type_sort.

(** [forall (A : Type) (P : A -> Prop), (exists x, P x) -> {x | P x}]
    (Rocq's [constructive_indefinite_description]) *)
Definition indefinite_description_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tProd _ _ _ (tRel 0) (tSort sP))
      (tProd _ s3 s4 (tInd e _ [tRel 1; tRel 0]) (tInd g _ [tRel 2; tRel 1]))) =>
    forallb type_sort [s1; s2; s4] && forallb prop_sort [s3; sP] &&
    ind_shaped ex_shape decls e && ind_shaped sig_shape decls g
  | _ => false
  end.

(** [forall (A : Type) (P : A -> Prop), inhabited A -> {x | (exists x, P x) -> P x}]
    (Rocq's [epsilon_statement]) *)
Definition epsilon_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tProd _ _ sQ (tRel 0) (tSort sP))
      (tProd _ s3 s4 (tInd n _ [tRel 1])
        (tInd g _ [tRel 2; tLambda _ _ sL (tRel 2) _
                     (tProd _ _ s5 (tInd e _ [tRel 3; tRel 2]) (tApp _ _ sa _ _ (tRel 3) (tRel 1)))]))) =>
    forallb type_sort [s1; s2; s4; sQ; sL; sa] && forallb prop_sort [s3; sP; s5] &&
    ind_shaped nonempty_shape decls n && ind_shaped ex_shape decls e && ind_shaped sig_shape decls g
  | _ => false
  end.

Definition choice_axiom_type (decls : global_declarations) (T : term) : bool :=
  choice_type decls T || indefinite_description_type decls T || epsilon_type decls T.

(** The quotient constructor [Quot.mk]: a quotient declaration of kind
    [QuotMk] (there is one, the one [retro_quot_mk] names, by
    [quot_names_kinds]). *)
Definition quot_mk_shape (cb : constant_body) : bool :=
  match cb.(cst_quot) with Some QuotMk => true | _ => false end.

(** [forall (α : Sort u) (r : α -> α -> Prop) (a b : α), r a b ->
    @eq (Quot α r) (Quot.mk α r a) (Quot.mk α r b)] (Lean's [Quot.sound]),
    with the two [Quot.mk] at the same universe instance.  The type of the
    equality is not matched. *)
Definition quot_sound_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tProd _ _ t1 (tRel 0) (tProd _ _ t2 (tRel 1) (tSort sP)))
      (tProd _ _ s3 (tRel 1) (tProd _ _ s4 (tRel 2)
        (tProd _ _ s5 (tApp _ _ ra _ _ (tApp _ _ rb _ _ (tRel 2) (tRel 1)) (tRel 0))
          (tInd e _ [_;
            tApp _ _ ma1 _ _ (tApp _ _ ma2 _ _ (tApp _ _ ma3 _ _ (tConst mk1 u1) (tRel 4)) (tRel 3)) (tRel 2);
            tApp _ _ mb1 _ _ (tApp _ _ mb2 _ _ (tApp _ _ mb3 _ _ (tConst mk2 u2) (tRel 4)) (tRel 3)) (tRel 1)]))))) =>
    forallb prop_sort [s1; s2; s3; s4; s5; sP] &&
    forallb type_sort [t1; t2; ra; rb; ma1; ma2; ma3; mb1; mb2; mb3] &&
    (mk1 == mk2) && (u1 == u2) && const_shaped quot_mk_shape decls mk1 && ind_shaped eq_shape decls e
  | _ => false
  end.

(** [eq] at a type in a propositional sort ([A : SProp]); this is the shape
    of Lean's [Eq] specialised to an [SProp] argument. *)
Definition sprop_eq_shape (mdecl : mutual_inductive_body) : bool :=
  eq_shape mdecl &&
  match mdecl.(ind_params) with
  | [_; {| decl_type := tSort s |}] => prop_sort s
  | _ => false
  end.

(** [forall (x1 : A1) ... (xn : An), @eq A x y] with propositional codomains
    and [A] in a propositional sort: [x] and [y] are proofs of the same
    proposition, hence equal.  This covers the specialisation of
    [Quot.sound] to [α : SProp], where the quotient of a proposition is that
    proposition. *)
Fixpoint sprop_eq_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s2 _ B => prop_sort s2 && sprop_eq_type decls B
  | tInd e _ [_; _; _] => ind_shaped sprop_eq_shape decls e
  | _ => false
  end.

Definition safe_axiom_type (em ac : bool) (decls : global_declarations) (T : term) : bool :=
  proof_irrelevance_type decls T || uip_type decls T || uip_refl_type decls T ||
  streicher_k_type decls T || propext_type decls T || funext_type decls T || quot_sound_type decls T ||
  sprop_eq_type decls T ||
  (em && classic_type decls T) || (ac && choice_axiom_type decls T).

(** Every constant without a body, but the quotient constants, has a safe
    type, read in the declarations before it. *)
Fixpoint safe_axioms_decls (em ac : bool) (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl cb) :: rest =>
    (cb.(cst_body) = None -> cb.(cst_quot) = None -> safe_axiom_type em ac rest cb.(cst_type)) /\
    safe_axioms_decls em ac rest
  | (_, InductiveDecl _) :: rest => safe_axioms_decls em ac rest
  end.

Definition safe_axioms (Σ : global_env) : Prop := safe_axioms_decls false false Σ.(declarations).

(** With excluded middle. *)
Definition classical_safe_axioms (Σ : global_env) : Prop := safe_axioms_decls true false Σ.(declarations).

(** With excluded middle and choice. *)
Definition choice_safe_axioms (Σ : global_env) : Prop := safe_axioms_decls true true Σ.(declarations).

(** In every model of [IZFU] ([ConsistencyAxioms]). *)
Module Type ConsistencyAxiomsSig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
    @typing sprop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
    @typing prop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.

End ConsistencyAxiomsSig.

(** In every model of [IZFU_EM], with excluded middle ([ConsistencyEM]). *)
Module Type ConsistencyEMSig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
    @typing sprop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
    @typing prop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.

End ConsistencyEMSig.

(** In every model of [IZFU_AC], with excluded middle and choice ([ConsistencyAC]). *)
Module Type ConsistencyACSig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker) sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
    @typing sprop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker) prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
    @typing prop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.

End ConsistencyACSig.
