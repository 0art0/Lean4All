(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICFixObligation.
From MetaRocq.PCUIC Require PCUICCumulativitySpec.

(** * Renaming global inductives

    A renaming [f : kername -> kername] of global inductives acts on terms by
    [nested_map_names f]: it renames the inductive of [tInd], [tConstruct],
    [tCase], [tProj] and [tNat], and leaves block indices, constants, universes and
    variables alone.  [rename_agree f Σ Σ'] says that [Σ'] declares at [f kn]
    the renaming of every block [Σ] declares at [kn], possibly followed by
    more bodies, every constant of [Σ] renamed, and at least the universes
    and retroknowledge of [Σ].

    The uniform parameters of a block ([uniform_prefix]) are the longest
    prefix of its parameters at which its recursive arguments are.
    [rename_inductives_agree f Σ Σ'] adds to [rename_agree] that [f] is
    injective and that the bodies [Σ'] appends to a renamed block keep its
    uniform parameters.  It is the relation of the guard laws on renaming
    global inductives ([PCUICGuardSpecification], [PCUICGuardObligations]). *)

Definition nested_map_inductive (f : kername -> kername) ind := mkInd (f ind.(inductive_mind)) ind.(inductive_ind).
(** The blocks a string literal names are renamed; its constants are not,
    as at [tConst]. *)
Definition nested_map_string_names (f : kername -> kername) (n : string_names) :=
 {| sn_string := nested_map_inductive f n.(sn_string);
    sn_char := nested_map_inductive f n.(sn_char);
    sn_list := nested_map_inductive f n.(sn_list);
    sn_list_univ := n.(sn_list_univ); sn_nat := f n.(sn_nat);
    sn_of_list := n.(sn_of_list); sn_of_nat := n.(sn_of_nat) |}.

Fixpoint nested_map_names (f : kername -> kername) (t : term) : term :=
 match t with
 | tRel n => tRel n | tVar n => tVar n
 | tEvar n args => tEvar n (map (nested_map_names f) args)
 | tNat ind value => tNat (nested_map_inductive f ind) value
 | tStr n p e => tStr (nested_map_string_names f n) p (nested_map_names f e)
 | tSort s => tSort s
 | tProd na sa sb A B => tProd na sa sb (nested_map_names f A) (nested_map_names f B)
 | tLambda na sa sb A B t => tLambda na sa sb (nested_map_names f A) (nested_map_names f B) (nested_map_names f t)
 | tLetIn na s v A t B => tLetIn na s (nested_map_names f v) (nested_map_names f A) (nested_map_names f t) (nested_map_names f B)
 | tApp na sa sb A B t a => tApp na sa sb (nested_map_names f A) (nested_map_names f B) (nested_map_names f t) (nested_map_names f a)
 | tConst name u => tConst name u
 | tInd ind u args => tInd (nested_map_inductive f ind) u (map (nested_map_names f) args)
 | tConstruct ind k u args => tConstruct (nested_map_inductive f ind) k u (map (nested_map_names f) args)
 | tCase ci p t branches => tCase (mk_case_info (nested_map_inductive f ci.(ci_ind)) ci.(ci_npar) ci.(ci_relevance))
    {| puinst:=p.(puinst); psort:=p.(psort); pparams:=map (nested_map_names f) p.(pparams);
       pindices:=map (nested_map_names f) p.(pindices);
       pcontext:=map (map_decl (nested_map_names f)) p.(pcontext); preturn:=nested_map_names f p.(preturn) |}
    (nested_map_names f t)
    (map (fun b => {| bcontext:=map (map_decl (nested_map_names f)) b.(bcontext); bbody:=nested_map_names f b.(bbody) |}) branches)
 | tProj p u args s t => tProj (mkProjection (nested_map_inductive f p.(proj_ind)) p.(proj_npars) p.(proj_arg))
     u (map (nested_map_names f) args) s (nested_map_names f t)
 | tFix ds i => tFix (map (map_def (nested_map_names f) (nested_map_names f)) ds) i
 | tCoFix ds i => tCoFix (map (map_def (nested_map_names f) (nested_map_names f)) ds) i
 | tPrim p => tPrim (map_prim (nested_map_names f) p)
 | tUp s s' A => tUp s s' (nested_map_names f A)
 | tUpA T s' g => tUpA (nested_map_names f T) s' (nested_map_names f g)
 end.

Definition nested_map_def f (d : BasicAst.def Sort.t term) := map_def (nested_map_names f) (nested_map_names f) d.

Definition nested_map_context f (Γ : context) : context := map_context (nested_map_names f) Γ.

Section Rename.
Context (f : kername -> kername).
Local Abbreviation rn := (nested_map_names f).
Local Abbreviation rnc := (nested_map_context f).

Definition rename_cstr (c : constructor_body) : constructor_body :=
  {| cstr_name := c.(cstr_name); cstr_args := rnc c.(cstr_args);
     cstr_indices := map rn c.(cstr_indices); cstr_type := rn c.(cstr_type);
     cstr_arity := c.(cstr_arity) |}.
Definition rename_proj (p : projection_body) : projection_body :=
  {| proj_name := p.(proj_name); proj_relevance := p.(proj_relevance);
     proj_type := rn p.(proj_type); proj_sort := p.(proj_sort) |}.
Definition rename_oib (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := rnc b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := rn b.(ind_type); ind_type_sort := b.(ind_type_sort);
     ind_kelim := b.(ind_kelim); ind_ctors := map rename_cstr b.(ind_ctors);
     ind_projs := map rename_proj b.(ind_projs); ind_relevance := b.(ind_relevance) |}.
Definition rename_cst (d : constant_body) : constant_body := map_constant_body rn d.

(** [m'] is the renaming of [m], up to extra trailing (or replaced unused)
    bodies: only the bodies of [m] are constrained. *)
Record rename_mib_agree (m m' : mutual_inductive_body) : Prop := {
  rma_finite : m'.(ind_finite) = m.(ind_finite);
  rma_npars : m'.(ind_npars) = m.(ind_npars);
  rma_npars_rec : m'.(ind_npars_rec) = m.(ind_npars_rec);
  rma_params : m'.(ind_params) = rnc m.(ind_params);
  rma_universes : m'.(ind_universes) = m.(ind_universes);
  rma_variance : m'.(ind_variance) = m.(ind_variance);
  rma_bodies : forall i b, nth_error m.(ind_bodies) i = Some b ->
    nth_error m'.(ind_bodies) i = Some (rename_oib b) }.

Record rename_agree (Σ Σ' : global_env) : Prop := {
  ra_universes : Σ.(universes) ⊂_cs Σ'.(universes);
  ra_retro : Retroknowledge.extends Σ.(retroknowledge) Σ'.(retroknowledge);
  ra_constant : forall c d, In (c, ConstantDecl d) Σ.(declarations) ->
    In (c, ConstantDecl (rename_cst d)) Σ'.(declarations);
  ra_lookup_constant : forall c d, lookup_env Σ c = Some (ConstantDecl d) ->
    lookup_env Σ' c = Some (ConstantDecl (rename_cst d));
  ra_inductive : forall kn m, In (kn, InductiveDecl m) Σ.(declarations) ->
    exists m', In (f kn, InductiveDecl m') Σ'.(declarations) /\ rename_mib_agree m m';
  ra_lookup_inductive : forall kn m, lookup_env Σ kn = Some (InductiveDecl m) ->
    exists m', lookup_env Σ' (f kn) = Some (InductiveDecl m') /\ rename_mib_agree m m' }.

(** The renaming of an obligation of a recursive block. *)
Definition rename_ob (ob : fix_obligation) : fix_obligation :=
  {| ob_ctx := rnc ob.(ob_ctx); ob_term := rn ob.(ob_term);
     ob_type := rn ob.(ob_type); ob_sort := ob.(ob_sort) |}.

End Rename.

(** ** Uniform parameters *)

(** All the products of a type, innermost first, with the remaining type and
    the sort of the innermost codomain ([s] if there is no product). *)
Fixpoint decompose_prods (t : term) (s : sort) : context * term * sort :=
  match t with
  | tProd na sA sB A B =>
    let '(Δ, T, s') := decompose_prods B sB in (Δ ++ [vass na sA A], T, s')
  | tUp s0 _ A => decompose_prods A s0
  (* An arity lift is read through too, as the annotation skeleton erases
     it (TO_REVIEW note 92); a typed type is never an arity lift. *)
  | tUpA _ _ f => decompose_prods f s
  | _ => ([], t, s)
  end.

(** The lifts at the head of a term, type lifts and arity lifts alike.
    The guard compares uniform parameters and indices with variables up to
    this strip, since the erasure of a lifted variable is the variable
    (TO_REVIEW note 92).  It is local to the guard: [strip_up], which the
    typing rules use, removes type lifts only. *)
Fixpoint strip_lifts (t : term) : term :=
  match t with
  | tUp _ _ A => strip_lifts A
  | tUpA _ _ f => strip_lifts f
  | _ => t
  end.

Lemma strip_lifts_idem t : strip_lifts (strip_lifts t) = strip_lifts t.
Proof. induction t; cbn; auto. Qed.

Lemma strip_lifts_strip_up t :
  strip_lifts (PCUICCumulativitySpec.strip_up t) = strip_lifts t.
Proof. induction t; cbn; auto. Qed.

(** The recursive arguments of the constructors of the inductive block
    [kn] are at the [P] outermost parameters of the block: an induction
    hypothesis is taken at the parameters of the match. *)
Definition recarg_prefix_ok (P : nat) (kn : kername) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (q : nat) : bool :=
  match nth_error cdecl.(cstr_args) q with
  | Some dd =>
    match dd.(decl_body), decompose_prods dd.(decl_type) sProp with
    | None, (Δd, tInd ind' _ args', _) =>
      if kn == ind'.(inductive_mind) then
        map strip_lifts (firstn P args') ==
          firstn P (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q)))
      else true
    | _, _ => true
    end
  | None => true
  end.

Definition recargs_prefix_ok (P : nat) (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (fun cdecl =>
    forallb (recarg_prefix_ok P kn mdecl cdecl) (seq 0 #|cdecl.(cstr_args)|)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Fixpoint uniform_prefix_from (P : nat) (kn : kername) (mdecl : mutual_inductive_body) : nat :=
  match P with
  | 0 => 0
  | S P' => if recargs_prefix_ok (S P') kn mdecl then S P' else uniform_prefix_from P' kn mdecl
  end.

(** The number of uniform parameters of the block [kn]: the longest prefix
    of its parameters at which its recursive arguments are.  The others are
    non-uniform: a definition on the block takes them as it takes the
    indices. *)
Definition uniform_prefix (kn : kername) (mdecl : mutual_inductive_body) : nat :=
  uniform_prefix_from mdecl.(ind_npars) kn mdecl.

Lemma uniform_prefix_from_le P kn mdecl : uniform_prefix_from P kn mdecl <= P.
Proof.
  induction P as [|P IH]; cbn; [constructor|].
  destruct (recargs_prefix_ok (S P) kn mdecl); [constructor|]. now apply le_S.
Qed.

Lemma uniform_prefix_le kn mdecl : uniform_prefix kn mdecl <= mdecl.(ind_npars).
Proof. apply uniform_prefix_from_le. Qed.

Lemma recargs_prefix_ok_0 kn mdecl : recargs_prefix_ok 0 kn mdecl.
Proof.
  unfold recargs_prefix_ok. apply forallb_forall; intros idecl _. apply forallb_forall; intros cdecl _.
  apply forallb_forall; intros q _. unfold recarg_prefix_ok.
  destruct nth_error as [dd|]; [|reflexivity].
  destruct decl_body; [reflexivity|]. destruct decompose_prods as [[Δd []] s]; try reflexivity.
  destruct (kn == _); [|reflexivity]. cbn. apply eqb_refl.
Qed.

Lemma uniform_prefix_from_ok P kn mdecl : recargs_prefix_ok (uniform_prefix_from P kn mdecl) kn mdecl.
Proof.
  induction P as [|P IH]; cbn; [apply recargs_prefix_ok_0|].
  destruct (recargs_prefix_ok (S P) kn mdecl) eqn:e; [exact e|exact IH].
Qed.

Lemma uniform_prefix_ok kn mdecl : recargs_prefix_ok (uniform_prefix kn mdecl) kn mdecl.
Proof. apply uniform_prefix_from_ok. Qed.

(** ** The relation of the guard laws *)

(** [f] is injective, [Σ'] declares at [f kn] the renaming of each block [Σ]
    declares at [kn] ([rename_agree]), and the bodies appended to a renamed
    block keep its uniform parameters. *)
Record rename_inductives_agree (f : kername -> kername) (Σ Σ' : global_env) : Prop := {
  ria_injective : forall kn kn', f kn = f kn' -> kn = kn';
  ria_agree : rename_agree f Σ Σ';
  ria_uniform_prefix : forall kn m m', lookup_env Σ kn = Some (InductiveDecl m) ->
    lookup_env Σ' (f kn) = Some (InductiveDecl m') ->
    uniform_prefix (f kn) m' = uniform_prefix kn m }.
