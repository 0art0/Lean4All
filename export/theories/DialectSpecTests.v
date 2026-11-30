(* Distributed under the terms of the MIT license. *)
(** * Dialect specifications: tests

    [back_agrees_d rocq_spec] accepts an environment against itself (quoted
    environments with a primitive record, a cast and a match with
    [pinvert]), against its eta-expanded, cast or [pinvert]-annotated
    variants, and refuses a renamed constant, a dropped declaration and a
    changed body; [first_mismatch_rocq] names the declaration.
    [back_agrees_d lean_spec] accepts small checked Lean exports against
    their exports ([LeanBackFixtures]) and refuses hand-made mismatches:
    another body, a missing declaration, another export, the type at a
    sort mask that a specialisation of the mask-0 normal form would give,
    another universe name or no constraint at a mask, an added
    declaration, a recursor rule with another binder name;
    [first_mismatch_lean] names the declaration or the reason.  At the
    unit level, [same_rec_at] and [same_at] compare a recursor and a
    quotient primitive at a mask with the input's. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonEnv TemplateContract LeanAst LeanFormat LeanQuotient LeanTranslate
  LeanBack DialectSpec ExportTests ImportUnified.
From MetaRocq.Export Require LeanBackFixtures.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Example agrees_point : back_agrees_d rocq_spec (fst quoted_point) (fst quoted_point) = true.
Proof. vm_compute. reflexivity. Qed.

Example agrees_cofix : back_agrees_d rocq_spec (fst quoted_cofix) (fst quoted_cofix) = true.
Proof. vm_compute. reflexivity. Qed.

Example agrees_inverted : back_agrees_d rocq_spec (fst quoted_inverted) (fst quoted_inverted) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Mutations of [Nat.add] *)

Definition add_env : global_env := fst quoted_add.

Definition map_first (g : kername * global_decl -> kername * global_decl) (Σ : global_env) : global_env :=
  {| universes := Σ.(universes);
     declarations := match Σ.(declarations) with [] => [] | kd :: ds => g kd :: ds end;
     retroknowledge := Σ.(retroknowledge) |}.

Definition renamed : global_env := map_first (fun kd => ((fst (fst kd), "add'"), snd kd)) add_env.

Definition dropped : global_env :=
  {| universes := add_env.(universes); declarations := List.tl add_env.(declarations);
     retroknowledge := add_env.(retroknowledge) |}.

Definition set_body (b : term) (kd : kername * global_decl) : kername * global_decl :=
  match snd kd with
  | ConstantDecl c =>
    (fst kd, ConstantDecl {| cst_type := c.(cst_type); cst_body := Some b;
                              cst_universes := c.(cst_universes); cst_relevance := c.(cst_relevance);
                              cst_quot := c.(cst_quot) ; cst_height := c.(cst_height); cst_abbrev := c.(cst_abbrev); cst_opaque := c.(cst_opaque)  |})
  | InductiveDecl _ => kd
  end.

Definition changed : global_env :=
  map_first (set_body (tLambda (na "n") tnat (tLambda (na "m") tnat (tRel 0)))) add_env.

Example add_agrees : back_agrees_d rocq_spec add_env add_env = true.
Proof. vm_compute. reflexivity. Qed.

Example renamed_refused : back_agrees_d rocq_spec add_env renamed = false.
Proof. vm_compute. reflexivity. Qed.

Example dropped_refused : back_agrees_d rocq_spec add_env dropped = false.
Proof. vm_compute. reflexivity. Qed.

Example changed_refused : back_agrees_d rocq_spec add_env changed = false.
Proof. vm_compute. reflexivity. Qed.

Example changed_explained :
  match first_mismatch_rocq add_env changed with
  | Some (n, _, _) => String.eqb n "Corelib.Init.Nat.add"
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example dropped_explained :
  match first_mismatch_rocq add_env dropped with
  | Some (_, _, l) => String.eqb l "<missing>"
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example add_explained : first_mismatch_rocq add_env add_env = None.
Proof. vm_compute. reflexivity. Qed.

(** ** What the normal form identifies

    A constant [c : nat -> nat] whose body is the successor, bare, written
    eta-expanded, under a cast, and inside a [match] with or without
    [pinvert]. *)

Definition succ_env (b : term) : global_env :=
  let ds := (fst quoted_nat).(declarations) in
  {| universes := (fst quoted_nat).(universes);
     declarations :=
       ((MPfile ["T"], "c"),
        ConstantDecl {| cst_type := tProd (na "n") tnat tnat; cst_body := Some b;
                        cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}) :: ds;
     retroknowledge := (fst quoted_nat).(retroknowledge) |}.

Definition succ := tConstruct ind_nat 1 [].
Definition succ_eta := tLambda (na "n") tnat (tApp succ [tRel 0]).
Definition succ_cast := tCast succ Cast (tProd (na "n") tnat tnat).
Definition succ_case (inv : option (list term)) :=
  tLambda (na "n") tnat
    (tCase {| ci_ind := ind_nat; ci_npar := 0; ci_relevance := Relevant |}
       {| puinst := []; pparams := []; pcontext := [na "m"]; preturn := tnat; pinvert := inv |}
       (tRel 0)
       [{| bcontext := []; bbody := tApp succ [tRel 0] |};
        {| bcontext := [na "k"]; bbody := tApp succ_eta [tRel 1] |}]).

Example eta_agrees : back_agrees_d rocq_spec (succ_env succ) (succ_env succ_eta) = true.
Proof. vm_compute. reflexivity. Qed.

Example eta_agrees_sym : back_agrees_d rocq_spec (succ_env succ_eta) (succ_env succ) = true.
Proof. vm_compute. reflexivity. Qed.

Example cast_agrees : back_agrees_d rocq_spec (succ_env succ_cast) (succ_env succ) = true.
Proof. vm_compute. reflexivity. Qed.

Example pinvert_agrees :
  back_agrees_d rocq_spec (succ_env (succ_case None)) (succ_env (succ_case (Some []))) = true.
Proof. vm_compute. reflexivity. Qed.

(** A different constructor is not identified. *)
Example zero_refused : back_agrees_d rocq_spec (succ_env succ) (succ_env (tConstruct ind_nat 0 [])) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Lean exports *)

Module LF := LeanBackFixtures.

Definition lean_of (ls : list string) : lfile :=
  match parse_lean (LF.unlines ls) with Some f => f | None => {| lf_meta := []; lf_lines := [] |} end.

Definition env_of (ls : list string) : global_env :=
  match parse_env (LF.unlines ls) with Some Σ => Σ | None => empty_global_env end.

Example lean_agrees :
  map (fun '(o, l) => back_agrees_d lean_spec (lean_of l) (env_of o))
    [(LF.natVal_5_out, LF.natVal_5_lean); (LF.imax_mask_out, LF.imax_mask_lean);
     (LF.ctor_param_conv_out, LF.ctor_param_conv_lean)] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.

Example spec_of_lean : back_agrees_d (spec_of DLean) (lean_of LF.axiom_lean) (env_of LF.axiom_out) = true.
Proof. vm_compute. reflexivity. Qed.

Definition five_body (t : term) : global_env := LF.update LF.five (LF.map_const (LF.with_body (fun _ => t)))
  (env_of LF.natVal_5_out).

Example lean_other_body : back_agrees_d lean_spec (lean_of LF.natVal_5_lean) (five_body (tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Definition line (t : string) : string := t ^ String.String "010"%byte String.EmptyString.

Example lean_other_body_explain :
  first_mismatch_lean (lean_of LF.natVal_5_lean) (five_body (tConstruct (ind (kn [NStr "Nat"] 0)) 0 [])) =
  Some ("[""five""]",
        line "def five.{} : Nat.{} := 5",
        line "def five.{} : Nat.{} := Nat.zero.{}").
Proof. vm_compute. reflexivity. Qed.

Example lean_mask_explain :
  first_mismatch_lean (lean_of LF.imax_mask_lean)
    (match LF.imax_specialised with Some Σ => Σ | None => empty_global_env end) =
  Some ("back-translation", line "(not compared)", line "LeanDirect.[""c""]@2: not the input's declaration at its mask").
Proof. vm_compute. reflexivity. Qed.

Example lean_missing :
  back_agrees_d lean_spec (lean_of LF.natVal_5_lean) (LF.without LF.five (env_of LF.natVal_5_out)) = false.
Proof. vm_compute. reflexivity. Qed.

Example lean_other_export : back_agrees_d lean_spec (lean_of LF.axiom_lean) (env_of LF.natVal_5_out) = false.
Proof. vm_compute. reflexivity. Qed.

Example lean_mask_specialised :
  back_agrees_d lean_spec (lean_of LF.imax_mask_lean)
    (match LF.imax_specialised with Some Σ => Σ | None => empty_global_env end) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Lean exports: mutations at a mask, added declarations, recursors *)

(** The universe context of [c] at mask 2 ([c.{u}], constraint
    [1 <= u]): another name, or no constraint. *)
Definition with_univs (us : universes_decl) (c : constant_body) : constant_body :=
  {| cst_type := cst_type c; cst_body := cst_body c; cst_universes := us; cst_relevance := cst_relevance c;
     cst_quot := cst_quot c ; cst_height := cst_height c; cst_abbrev := cst_abbrev c; cst_opaque := cst_opaque c  |}.

Definition c_at_2_univs (us : universes_decl) : global_env :=
  LF.update LF.c_at_2 (LF.map_const (with_univs us)) (env_of LF.imax_mask_out).

Example lean_mask_univs_same :
  back_agrees_d lean_spec (lean_of LF.imax_mask_lean) (c_at_2_univs (Polymorphic_ctx ([nNamed "u"], expected_constraints 1)))
  = true.
Proof. vm_compute. reflexivity. Qed.

Example lean_mask_univs_name :
  back_agrees_d lean_spec (lean_of LF.imax_mask_lean) (c_at_2_univs (Polymorphic_ctx ([nNamed "w"], expected_constraints 1)))
  = false.
Proof. vm_compute. reflexivity. Qed.

Example lean_mask_univs_cstrs :
  back_agrees_d lean_spec (lean_of LF.imax_mask_lean) (c_at_2_univs (Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.empty)))
  = false.
Proof. vm_compute. reflexivity. Qed.

Example lean_mask_univs_explain :
  first_mismatch_lean (lean_of LF.imax_mask_lean) (c_at_2_univs (Polymorphic_ctx ([nNamed "w"], expected_constraints 1))) =
  Some ("back-translation", line "(not compared)", line (string_of_kername LF.c_at_2 ^ ": does not read back")).
Proof. vm_compute. reflexivity. Qed.

(** An axiom [extra : Nat] at mask 0 that the input does not declare. *)
Definition with_extra (Σ : global_env) : global_env :=
  {| universes := universes Σ;
     declarations := (kn [NStr "extra"] 0,
       ConstantDecl {| cst_type := tInd (ind (kn [NStr "Nat"] 0)) []; cst_body := None;
                       cst_universes := Polymorphic_ctx ([], UnivConstraintSet.empty);
                       cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}) :: declarations Σ;
     retroknowledge := retroknowledge Σ |}.

Example lean_extra_decl : back_agrees_d lean_spec (lean_of LF.natVal_5_lean) (with_extra (env_of LF.natVal_5_out)) = false.
Proof. vm_compute. reflexivity. Qed.

Example lean_extra_decl_explain :
  first_mismatch_lean (lean_of LF.natVal_5_lean) (with_extra (env_of LF.natVal_5_out)) =
  Some ("[""extra""]", line "<missing>", line "axiom extra.{} : Nat.{}").
Proof. vm_compute. reflexivity. Qed.

(** [Box.rec] (an eta record) whose rule reads back with another binder
    name: the read-back succeeds, the recursor attached to [Box] differs. *)
Definition renamed_head (t : term) : term :=
  match t with
  | tApp (tLambda na a b) args =>
    tApp (tLambda {| binder_name := nNamed "zz"; binder_relevance := binder_relevance na |} a b) args
  | t => t
  end.

Definition box_rec_renamed : global_env :=
  LF.update (kn_rec LF.Box_rec 0) (LF.map_const (LF.with_body (LF.inside renamed_head))) (env_of LF.ctor_param_conv_out).

Example lean_box_rec : back_agrees_d lean_spec (lean_of LF.ctor_param_conv_lean) (env_of LF.ctor_param_conv_out) = true.
Proof. vm_compute. reflexivity. Qed.

Example lean_box_rec_renamed : back_agrees_d lean_spec (lean_of LF.ctor_param_conv_lean) box_rec_renamed = false.
Proof. vm_compute. reflexivity. Qed.

Example lean_box_rec_renamed_explain :
  option_map (fun '(k, _, _) => k) (first_mismatch_lean (lean_of LF.ctor_param_conv_lean) box_rec_renamed) =
  Some "[""Box""]".
Proof. vm_compute. reflexivity. Qed.

(** ** Declarations at a mask, by structure ([same_at], [same_rec_at])

    A recursor [r.{u,v} : Sort (imax u v)] and a quotient primitive of
    the same type, read at mask 2 ([v := SProp], so [r.{u} : Sort 0]). *)
Definition u' : lean_name := [NStr "u"].
Definition v' : lean_name := [NStr "v"].
Definition imax_uv : xexpr := XSort (LvIMax (LvParam u') (LvParam v')).

Definition rec_of (us : list lean_name) (ty : xexpr) : xrec :=
  {| xrec_name := [NStr "r"]; xrec_univs := us; xrec_type := ty; xrec_rules := []; xrec_nparams := 0;
     xrec_nindices := 0; xrec_nmotives := 1; xrec_nminors := 0 |}.

Definition quot_of (us : list lean_name) (ty : xexpr) : xdecl :=
  XDQuot {| xq_kind := QType; xq_name := [NStr "Quot"]; xq_univs := us; xq_type := ty |}.

Example rec_at_mask :
  map (fun ty => same_rec_at KernameSet.empty [] 2 (rec_of [u'] ty) (rec_of [u'; v'] imax_uv))
    [XSort LvZero; XSort (LvParam u'); imax_uv] = [true; false; false].
Proof. vm_compute. reflexivity. Qed.

Example quot_at_mask :
  map (fun ty => same_at KernameSet.empty 2 (quot_of [u'] ty) (quot_of [u'; v'] imax_uv))
    [XSort LvZero; XSort (LvParam u'); imax_uv] = [true; false; false].
Proof. vm_compute. reflexivity. Qed.

(** The universe parameter names count: [w] for [u]. *)
Example rec_at_mask_names : same_rec_at KernameSet.empty [] 2 (rec_of [[NStr "w"]] (XSort LvZero)) (rec_of [u'; v'] imax_uv) = false.
Proof. vm_compute. reflexivity. Qed.
