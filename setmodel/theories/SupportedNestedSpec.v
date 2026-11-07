(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Export SupportedSpec.

(** * The supported nested inductive types (first version)

    REVIEW SURFACE, used by [NestedConsistency.v].  [only_supported_nested Σ]
    extends [only_supported Σ]: an inductive block is either supported as
    in [SupportedSpec.v], or [nested_supported] in the declarations before
    it.  A [nested_supported] block is a block in [Type] whose constructor
    arguments are as in [rel_block] and [plain_tel], except that an
    argument may also be a nested occurrence [tInd container u args] of an
    earlier inductive [container] such that

    - all the parameters of [container] are uniform and given:
      [ind_npars = ind_npars_rec = #|args|], and they are assumptions;
    - [container] has no indices, its types are in [Type], and the
      arguments of its constructors are assumptions none of which mentions
      an earlier argument of the same constructor (non-dependent fields);
    - each argument in [args] is either a direct occurrence
      [tInd (kn, _) _ pars] of the block with block-free [pars], or a closed
      block-free term (a closed capture).

    Positivity is not re-checked here: it is a premise of well-formedness.
    Indexed containers, abstract non-uniform container parameters,
    dependent container fields, captures mentioning variables and blocks in
    [Prop]/[SProp] are left for later versions. *)

(** The arguments [T] of a constructor, outermost first, after [n] others:
    assumptions not mentioning the earlier ones. *)
Fixpoint nondep_fields (n : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match d.(decl_body) with
    | None => noccur_between 0 n d.(decl_type) && nondep_fields (S n) T
    | Some _ => false
    end
  end.

Definition is_assumption (d : context_decl) : bool :=
  match d.(decl_body) with None => true | Some _ => false end.

Definition is_nil {A} (l : list A) : bool := match l with [] => true | _ => false end.

(** A container at [nargs] arguments. *)
Definition nested_container (cdecl : mutual_inductive_body) (nargs : nat) : bool :=
  (cdecl.(ind_npars) =? nargs) && (cdecl.(ind_npars_rec) =? nargs) &&
  (#|cdecl.(ind_params)| =? nargs) && forallb is_assumption cdecl.(ind_params) &&
  forallb (fun idecl =>
    is_nil idecl.(ind_indices) && negb (Sort.is_propositional idecl.(ind_sort)) &&
    forallb (fun c => is_nil c.(cstr_indices) && nondep_fields 0 (List.rev c.(cstr_args)))
      idecl.(ind_ctors))
    cdecl.(ind_bodies).

(** A direct occurrence of the block at block-free arguments. *)
Definition direct_occ (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ pars => (ind.(inductive_mind) == kn) && forallb (no_ind_occ kn) pars
  | _ => false
  end.

(** An argument of a nested occurrence. *)
Definition nested_arg (kn : kername) (a : term) : bool :=
  direct_occ kn a || (no_ind_occ kn a && closedn 0 a).

(** A nested occurrence of the block [kn], the container being declared in
    [Σ] (the declarations before the block). *)
Definition nested_occ (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some _ => nested_container cdecl #|args| && forallb (nested_arg kn) args
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

(** As [plain_tel], with nested occurrences among the assumptions. *)
Definition nested_tel (Σ : global_declarations) (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true /\
    (d.(decl_body) = None ->
     is_true (no_ind_occ kn d.(decl_type) || prod_ind_shape kn d.(decl_type) ||
              nested_occ Σ kn d.(decl_type)))) Δ.

(** ** Faithful annotations (restriction R2)

    [faithful_syntax k t]: every annotation of [t] (the caches of an
    application or an abstraction) reads only locals bound inside [t], or
    the subterm is closed at depth [k]; no other annotated former occurs
    outside closed subterms.  It implies R2 of the capture certificates
    ([NestedFaithfulAnnotations.capture_annotations_faithful_of_syntax]):
    the junk-cache counterexample of [NestedCaptureCertificatesTests.v] is
    excluded.  This is an explicit restriction of the supported fragment,
    see [NESTED_MODEL_HANDOFF.md]. *)
Fixpoint faithful_syntax (k : nat) (t : term) : bool :=
  closedn k t ||
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => true
  | tProd _ _ _ A B => faithful_syntax k A && faithful_syntax (S k) B
  | tLambda _ _ _ A C b => faithful_syntax k A && (closedn (S k) C && faithful_syntax (S k) b)
  | tApp _ _ _ A B f a => closedn k A && (closedn (S k) B && (faithful_syntax k f && faithful_syntax k a))
  | tInd _ _ args | tConstruct _ _ _ args => forallb (faithful_syntax k) args
  | _ => false
  end.

(** Parameters and constructor arguments carry faithful annotations. *)
Definition nested_annotations_faithful (mdecl : mutual_inductive_body) : bool :=
  forallb (fun d => faithful_syntax 0 d.(decl_type)) mdecl.(ind_params) &&
  forallb (fun idecl => forallb (fun cdecl =>
    forallb (fun d => faithful_syntax 0 d.(decl_type)) cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** As [rel_block /\ plain_positivity], with nested occurrences.  Every
    plain block in [Type] is [nested_supported]. *)
Definition nested_supported (Σ : global_declarations) (kn : kername)
    (mdecl : mutual_inductive_body) : Prop :=
  rel_block kn mdecl /\
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params) /\
  Forall (fun idecl => Forall (fun cdecl => nested_tel Σ kn cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies) /\
  nested_annotations_faithful mdecl.

Definition supported_nested_decl (Σ : global_declarations) (kn : kername)
    (mdecl : mutual_inductive_body) : Prop :=
  (supported_decl kn mdecl /\ plain_decl kn mdecl) \/ nested_supported Σ kn mdecl.

(** Each inductive is supported in the declarations before it. *)
Fixpoint only_supported_nested_decls (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | d :: rest =>
    match d.2 with
    | InductiveDecl mdecl => supported_nested_decl rest d.1 mdecl
    | ConstantDecl _ => True
    end /\ only_supported_nested_decls rest
  end.

Definition only_supported_nested (Σ : global_env) : Prop :=
  only_supported_nested_decls Σ.(declarations).

Lemma only_supported_nested_of_supported Σ : only_supported Σ -> only_supported_nested Σ.
Proof.
  unfold only_supported, only_supported_nested.
  induction 1 as [|[kn [cb|mdecl]] rest hd _ IH]; cbn; [exact I| |].
  - split; [exact I|exact IH].
  - split; [left; exact hd|exact IH].
Qed.
