(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.

(** * The supported inductive types

    REVIEW SURFACE, used by [ConsistencySpec.v].  [only_supported Σ]: every
    inductive block of [Σ] is a variant, a block of propositions or a block
    in [Type] with functional recursive arguments, and avoids the two kernel
    features of [plain_decl]. *)

(** No constructor argument or index mentions the block. *)
Definition variant_ctor (kn : kername) (cdecl : constructor_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) /\
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition variant_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => Forall (variant_ctor kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

(** All types propositions, possibly recursive; no [let] of a constructor
    mentions the block. *)
Definition prop_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** Constructor arguments [T], outermost first, [recs] the de Bruijn indices
    of the earlier recursive ones: an argument mentioning the block is
    recursive, and no argument mentions an earlier recursive one.  With
    positivity and [plain_decl], a recursive argument is
    [forall Δ, I pars idx] with block-free, possibly non-uniform [pars]. *)
Fixpoint rec_args_ok (kn : kername) (recs : list nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_between i 1 d.(decl_type) &&
                      option_default (noccur_between i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    rec_args_ok kn (if isrec then 0 :: map S recs else map S recs) T
  end.

(** All types in [Type], in any universes; recursive arguments as in
    [rec_args_ok]; no [let] of a constructor mentions the block. *)
Definition rel_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition supported_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  variant_decl kn mdecl \/ prop_block kn mdecl \/ rel_block kn mdecl.

(** Products and harmless lets ending in a type of the block.
    Let values and declared types must be block-free; no reduction is used. *)
Fixpoint prod_ind_shape (kn : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => prod_ind_shape kn B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && prod_ind_shape kn B
  | tInd ind _ _ => ind.(inductive_mind) == kn
  | _ => false
  end.

(** Telescope let values are block-free. Assumptions are block-free or
    products and harmless lets ending in a type of the block. *)
Definition plain_tel (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true /\
    (d.(decl_body) = None -> is_true (no_ind_occ kn d.(decl_type) || prod_ind_shape kn d.(decl_type)))) Δ.

(** Syntactic field shapes supporting structural semantic positivity. *)
Definition plain_positivity (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params) /\
  Forall (fun idecl => Forall (fun cdecl => plain_tel kn cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** A strict proposition with a non-propositional elimination has only
    proofs as fields. *)
Definition sprop_elim_proofs (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => idecl.(ind_sort) = sSProp ->
      forall s, Sort.is_propositional s = false -> is_allowed_ind_elimination idecl.(ind_kelim) s ->
      Forall (fun cdecl => constructor_fields_are_proofs cdecl) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition plain_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  plain_positivity kn mdecl /\ sprop_elim_proofs mdecl.

Definition only_supported (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with
                   | InductiveDecl mdecl => supported_decl d.1 mdecl /\ plain_decl d.1 mdecl
                   | ConstantDecl _ => True end)
    Σ.(declarations).
