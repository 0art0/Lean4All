(* Distributed under the terms of the MIT license. *)
(** Erase the typing annotations of fully annotated PCUIC terms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require PCUICEraseAnnotations.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Stdlib Require Import ssreflect ssrbool.

Module P := PCUICAst.
Module PE := PCUICAst.PCUICEnvironment.
Module T := Ast.
Module TE := Ast.Env.
Module TB := TemplateBasicAst.

Definition trans_prim (f : P.term -> T.term) (p : P.prim_val) : T.term :=
  match p.π2 with
  | primIntModel i => T.tInt i
  | primFloatModel x => T.tFloat x
  | primStringModel s => T.tString s
  | primArrayModel a =>
    T.tArray a.(array_universe) (List.map f a.(array_value))
      (f a.(array_default)) (f a.(array_type))
  end.

(** The retained binder types, bodies, sort nodes, relevance and universe data
    are translated recursively. Only the additional typing data is dropped. *)
Fixpoint trans (t : P.term) : T.term :=
  match t with
  | P.tRel n => T.tRel n
  | P.tVar i => T.tVar i
  | P.tEvar n args => T.tEvar n (List.map trans args)
  | P.tSort s => T.tSort s
  | P.tProd na _ _ A B => T.tProd na (trans A) (trans B)
  (* Explicit universe lifts are erased: Template has no lift node. *)
  | P.tUp _ _ A => trans A
  | P.tUpA _ _ f => trans f
  | P.tLambda na _ _ A _ b => T.tLambda na (trans A) (trans b)
  | P.tLetIn na _ b A t _ => T.tLetIn na (trans b) (trans A) (trans t)
  | P.tApp _ _ _ _ _ f a => T.mkApps (trans f) [trans a]
  | P.tConst kn u => T.tConst kn u
  | P.tInd ind u args => T.mkApps (T.tInd ind u) (List.map trans args)
  | P.tConstruct ind i u args =>
    T.mkApps (T.tConstruct ind i u) (List.map trans args)
  | P.tCase ci p c brs =>
    T.tCase ci
      {| T.puinst := p.(P.puinst);
         T.pparams := List.map trans p.(P.pparams);
         T.pcontext := List.map BasicAst.decl_name p.(P.pcontext);
         T.preturn := trans p.(P.preturn);
         T.pinvert := Some (List.map trans p.(P.pindices)) |}
      (trans c)
      (List.map (fun b =>
        {| T.bcontext := List.map BasicAst.decl_name b.(P.bcontext);
           T.bbody := trans b.(P.bbody) |}) brs)
  | P.tProj pr _ _ _ c => T.tProj pr (trans c)
  | P.tFix defs i =>
    T.tFix (List.map (fun d =>
      {| TB.dname := d.(BasicAst.dname); TB.dtype := trans d.(BasicAst.dtype);
         TB.dbody := trans d.(BasicAst.dbody); TB.rarg := d.(BasicAst.rarg) |}) defs) i
  | P.tCoFix defs i =>
    T.tCoFix (List.map (fun d =>
      {| TB.dname := d.(BasicAst.dname); TB.dtype := trans d.(BasicAst.dtype);
         TB.dbody := trans d.(BasicAst.dbody); TB.rarg := d.(BasicAst.rarg) |}) defs) i
  | P.tPrim p => trans_prim trans p
  | P.tNat ind value => T.tNat ind value
  | P.tStr n p e => T.tStr n p (trans e)
  end.

Definition trans_decl (d : PE.context_decl) : TE.context_decl :=
  {| TB.decl_name := d.(BasicAst.decl_name);
     TB.decl_body := option_map trans d.(BasicAst.decl_body);
     TB.decl_type := trans d.(BasicAst.decl_type) |}.

Definition trans_local (Γ : PE.context) : TE.context := List.map trans_decl Γ.

(** Constructor declarations in Template are open over the mutual block's
    arities. Bind occurrences at the block's declaration instance while
    inserting the arities below the existing local binders. Occurrences at
    other universe instances retain their explicit names and instances. *)
Fixpoint abstract_inductive_block (kn : kername) (ninds k : nat) (u : Instance.t) (t : T.term) : T.term :=
  match t with
  | T.tRel i => T.tRel (if Nat.leb k i then ninds + i else i)
  | T.tVar i => T.tVar i
  | T.tEvar n args => T.tEvar n (List.map (abstract_inductive_block kn ninds k u) args)
  | T.tSort s => T.tSort s
  | T.tCast t ck A => T.tCast (abstract_inductive_block kn ninds k u t) ck
      (abstract_inductive_block kn ninds k u A)
  | T.tProd na A B => T.tProd na (abstract_inductive_block kn ninds k u A)
      (abstract_inductive_block kn ninds (S k) u B)
  | T.tLambda na A b => T.tLambda na (abstract_inductive_block kn ninds k u A)
      (abstract_inductive_block kn ninds (S k) u b)
  | T.tLetIn na b A t => T.tLetIn na (abstract_inductive_block kn ninds k u b)
      (abstract_inductive_block kn ninds k u A) (abstract_inductive_block kn ninds (S k) u t)
  | T.tApp f args => T.mkApps (abstract_inductive_block kn ninds k u f)
      (List.map (abstract_inductive_block kn ninds k u) args)
  | T.tConst c ui => T.tConst c ui
  | T.tInd ind ui =>
    if eqb ind.(inductive_mind) kn && Nat.ltb ind.(inductive_ind) ninds && eqb ui u
    then T.tRel (k + (ninds - S ind.(inductive_ind)))
    else T.tInd ind ui
  | T.tConstruct ind i ui => T.tConstruct ind i ui
  | T.tCase ci p c brs =>
    T.tCase ci
      {| T.puinst := p.(T.puinst);
         T.pparams := List.map (abstract_inductive_block kn ninds k u) p.(T.pparams);
         T.pcontext := p.(T.pcontext);
         T.preturn := abstract_inductive_block kn ninds (List.length p.(T.pcontext) + k) u p.(T.preturn);
         T.pinvert := option_map (List.map (abstract_inductive_block kn ninds k u)) p.(T.pinvert) |}
      (abstract_inductive_block kn ninds k u c)
      (List.map (fun b =>
        {| T.bcontext := b.(T.bcontext);
           T.bbody := abstract_inductive_block kn ninds (List.length b.(T.bcontext) + k) u b.(T.bbody) |}) brs)
  | T.tProj pr c => T.tProj pr (abstract_inductive_block kn ninds k u c)
  | T.tFix defs i => T.tFix
      (List.map (TB.map_def (abstract_inductive_block kn ninds k u)
        (abstract_inductive_block kn ninds (List.length defs + k) u)) defs) i
  | T.tCoFix defs i => T.tCoFix
      (List.map (TB.map_def (abstract_inductive_block kn ninds k u)
        (abstract_inductive_block kn ninds (List.length defs + k) u)) defs) i
  | T.tNat ind value => T.tNat ind value
  | T.tStr n p x => T.tStr n p (abstract_inductive_block kn ninds k u x)
  | T.tInt i => T.tInt i
  | T.tFloat f => T.tFloat f
  | T.tString s => T.tString s
  | T.tArray ui elems d A => T.tArray ui
      (List.map (abstract_inductive_block kn ninds k u) elems)
      (abstract_inductive_block kn ninds k u d) (abstract_inductive_block kn ninds k u A)
  end.

Definition abstract_block_context kn ninds base u (Γ : TE.context) : TE.context :=
  mapi (fun i d => TB.map_decl
    (abstract_inductive_block kn ninds (base + (Nat.pred (List.length Γ) - i)) u) d) Γ.

Definition trans_constructor_body kn ninds npars u (d : PE.constructor_body) : TE.constructor_body :=
  {| TE.cstr_name := d.(PE.cstr_name);
     TE.cstr_args := abstract_block_context kn ninds npars u (trans_local d.(PE.cstr_args));
     TE.cstr_indices := List.map (fun t =>
       abstract_inductive_block kn ninds (npars + List.length d.(PE.cstr_args)) u (trans t)) d.(PE.cstr_indices);
     TE.cstr_type := abstract_inductive_block kn ninds 0 u (trans d.(PE.cstr_type));
     TE.cstr_arity := d.(PE.cstr_arity) |}.

Definition trans_projection_body (d : PE.projection_body) : TE.projection_body :=
  {| TE.proj_name := d.(PE.proj_name);
     TE.proj_relevance := d.(PE.proj_relevance);
     TE.proj_type := trans d.(PE.proj_type) |}.

(** Template declarations have completed permissions. Temporary PCUIC
    arities therefore cannot be exported as Template declarations. *)
Definition trans_one_ind_body kn ninds npars u (d : PE.one_inductive_body) :
    option TE.one_inductive_body :=
  option_map (fun kelim =>
    {| TE.ind_name := d.(PE.ind_name);
       TE.ind_indices := trans_local d.(PE.ind_indices);
       TE.ind_sort := d.(PE.ind_sort);
       TE.ind_type := trans d.(PE.ind_type);
       TE.ind_kelim := kelim;
       TE.ind_ctors := List.map (trans_constructor_body kn ninds npars u) d.(PE.ind_ctors);
       TE.ind_projs := List.map trans_projection_body d.(PE.ind_projs);
       TE.ind_relevance := d.(PE.ind_relevance) |}) d.(PE.ind_kelim).

Definition trans_constant_body (d : PE.constant_body) : TE.constant_body :=
  {| TE.cst_type := trans d.(PE.cst_type);
     TE.cst_body := option_map trans d.(PE.cst_body);
     TE.cst_universes := d.(PE.cst_universes);
     TE.cst_relevance := d.(PE.cst_relevance);
     TE.cst_quot := d.(PE.cst_quot) ; TE.cst_height := d.(PE.cst_height); TE.cst_abbrev := d.(PE.cst_abbrev); TE.cst_opaque := d.(PE.cst_opaque)  |}.

Definition trans_minductive_body kn (d : PE.mutual_inductive_body) :
    option TE.mutual_inductive_body :=
  option_map (fun bodies =>
    {| TE.ind_finite := d.(PE.ind_finite);
       TE.ind_npars := d.(PE.ind_npars); TE.ind_npars_rec := d.(PE.ind_npars_rec);
       TE.ind_params := trans_local d.(PE.ind_params);
       TE.ind_bodies := bodies;
       TE.ind_universes := d.(PE.ind_universes);
       TE.ind_variance := d.(PE.ind_variance) |})
    (map_option_out (List.map (trans_one_ind_body kn (List.length d.(PE.ind_bodies))
       (List.length d.(PE.ind_params))
       (Instance.of_level_instance (abstract_instance d.(PE.ind_universes)))) d.(PE.ind_bodies))).

Definition trans_global_decl kn (d : PE.global_decl) : option TE.global_decl :=
  match d with
  | PE.ConstantDecl d => Some (TE.ConstantDecl (trans_constant_body d))
  | PE.InductiveDecl d => option_map TE.InductiveDecl (trans_minductive_body kn d)
  end.

Definition trans_global_decls (ds : PE.global_declarations) :
    option TE.global_declarations :=
  map_option_out (List.map (fun kd =>
    option_map (fun d => (fst kd, d)) (trans_global_decl (fst kd) (snd kd))) ds).

Definition trans_global_env (Σ : PE.global_env) : option TE.global_env :=
  option_map (fun declarations =>
    {| TE.universes := Σ.(PE.universes);
       TE.declarations := declarations;
       TE.retroknowledge := Σ.(PE.retroknowledge) |})
    (trans_global_decls Σ.(PE.declarations)).

Definition trans_global (Σ : PE.global_env_ext) : option TE.global_env_ext :=
  option_map (fun env => (env, snd Σ)) (trans_global_env (fst Σ)).

Definition trans_program (p : PE.program) : option TE.program :=
  option_map (fun env => (env, trans (snd p))) (trans_global_env (fst p)).

(** Every annotated PCUIC application spine becomes one Template application
    spine, including when its head is an applied inductive or constructor. *)
Lemma trans_mkApps f args :
  trans (P.mkApps f args) =
  T.mkApps (trans f) (List.map (fun a => trans a.(P.aa_arg)) args).
Proof.
  induction args in f |- *; cbn; [reflexivity|].
  rw IHargs. apply AstUtils.mkApps_mkApp.
Qed.

(** An application spine read up to lifts and annotations translates to the
    Template spine. *)
Lemma trans_spine_of t h args : PCUICEraseAnnotations.spine_of t h args ->
  trans t = T.mkApps (trans h) (List.map trans args).
Proof.
  induction 1; cbn [trans]; try reflexivity.
  - assumption.
  - assumption.
  - rw IHX AstUtils.mkApps_app List.map_app. reflexivity.
Qed.

Lemma trans_string_list_shape n p l : PCUICEraseAnnotations.string_list_shape n p l ->
  trans l = T.string_list n p.
Proof.
  induction p as [|c p IH] in l |- *; cbn [PCUICEraseAnnotations.string_list_shape].
  - intros [ch [hl hch]]. rw (trans_spine_of _ _ _ hl). cbn.
    rw (trans_spine_of _ _ _ hch). reflexivity.
  - intros [ch [x [v [rest [hl [hch [hx [hv hr]]]]]]]].
    rw (trans_spine_of _ _ _ hl). cbn [List.map].
    rw (trans_spine_of _ _ _ hch) (trans_spine_of _ _ _ hx) (IH _ hr). cbn [List.map].
    rw (trans_spine_of _ _ _ hv). reflexivity.
Qed.

(** The expansion a string literal carries translates to the Template
    expansion, whatever its lifts and application annotations. *)
Lemma trans_string_shape n p e : PCUICEraseAnnotations.string_shape n p e ->
  trans e = T.string_expansion n p.
Proof.
  intros [l [hl hs]]. rw (trans_spine_of _ _ _ hl). cbn [List.map].
  rw (trans_string_list_shape _ _ _ hs). reflexivity.
Qed.

(** Conversely, the Template syntax of a term determines its spine: [trans]
    only erases lifts and flattens applications, so a term whose translation
    is a spine head applied to arguments is that head applied, through lifts
    and binary applications, to terms translating to those arguments. *)
Inductive spine_head : P.term -> Type :=
| sh_const c u : spine_head (P.tConst c u)
| sh_ind i u : spine_head (P.tInd i u [])
| sh_construct i k u : spine_head (P.tConstruct i k u [])
| sh_nat i v : spine_head (P.tNat i v).

Definition template_flat (x : T.term) : Prop :=
  match x with
  | T.tApp f l => T.isApp f = false /\ l <> []
  | _ => True
  end.

Lemma template_mkApps_nonapp f l :
  T.isApp f = false -> l <> [] -> T.mkApps f l = T.tApp f l.
Proof. destruct l; [congruence|]. destruct f; cbn; congruence. Qed.

Lemma template_flat_mkApps f l : T.isApp f = false -> template_flat (T.mkApps f l).
Proof.
  intros hf. destruct l as [|a l]; [destruct f; cbn in *; auto; discriminate|].
  rw (template_mkApps_nonapp f (a :: l) hf ltac:(discriminate)). cbn. split; [exact hf|discriminate].
Qed.

Lemma trans_template_flat t : template_flat (trans t).
Proof.
  induction t; cbn [trans]; try exact I; try assumption.
  all: try (apply template_flat_mkApps; reflexivity).
  all: try (destruct prim as [? []]; exact I).

  all: match goal with ih : template_flat (trans ?f) |- template_flat (T.mkApps (trans ?f) _) =>
    destruct (trans f) eqn:E; cbn in *; try (split; [reflexivity|discriminate]);
    destruct ih as [hf _]; split; [exact hf|]; intros h; destruct args; discriminate end.
Qed.

Lemma trans_spine_head_nonapp h : spine_head h -> T.isApp (trans h) = false.
Proof. destruct 1; reflexivity. Qed.

Lemma template_mkApps_snoc_inv x y H targs :
  template_flat x -> T.isApp H = false -> T.mkApps x [y] = T.mkApps H targs ->
  { l : list T.term & ((x = T.mkApps H l) * (targs = l ++ [y]))%type }.
Proof.
  intros flat hH e.
  destruct targs as [|t0 targs].
  { exfalso. cbn in e. subst H. destruct x; discriminate. }
  rw (template_mkApps_nonapp H (t0 :: targs) hH ltac:(discriminate)) in e.
  destruct (T.isApp x) eqn:ax.
  - destruct x; try discriminate ax. cbn in flat, e. destruct flat as [hf hl].
    injection e as -> hargs. exists args. split; [|exact (eq_sym hargs)].
    exact (eq_sym (template_mkApps_nonapp _ _ hf hl)).
  - rw (template_mkApps_nonapp x [y] ax ltac:(discriminate)) in e.
    injection e as -> h1 h2. subst. exists []. split; reflexivity.
Qed.

Lemma template_mkApps_head_inj f l g l' :
  T.isApp f = false -> T.isApp g = false -> T.mkApps f l = T.mkApps g l' -> f = g /\ l = l'.
Proof.
  intros hf hg e.
  destruct l as [|a l], l' as [|b l'].
  - split; [exact e|reflexivity].
  - rw (template_mkApps_nonapp g (b :: l') hg ltac:(discriminate)) in e. cbn in e. subst f. discriminate.
  - rw (template_mkApps_nonapp f (a :: l) hf ltac:(discriminate)) in e. cbn in e. subst g. discriminate.
  - rw (template_mkApps_nonapp f (a :: l) hf ltac:(discriminate))
       (template_mkApps_nonapp g (b :: l') hg ltac:(discriminate)) in e.
    injection e as -> h1 h2. subst. split; reflexivity.
Qed.

Lemma trans_spine_inv h (hh : spine_head h) t targs :
  trans t = T.mkApps (trans h) targs ->
  { args : list P.term & (PCUICEraseAnnotations.spine_of t h args * (List.map trans args = targs))%type }.
Proof.
  have hH := trans_spine_head_nonapp h hh.
  induction t in targs |- *; cbn [trans]; intros e.
  (* A lift is erased. *)
  all: try solve [destruct (IHt _ e) as [args [sp ea]]; exists args; split;
    [now constructor|exact ea]].
  all: try solve [destruct (IHt2 _ e) as [args [sp ea]]; exists args; split;
    [now constructor|exact ea]].
  (* A node that is not an application or a spine head. *)
  all: try solve [exfalso; destruct targs as [|a targs];
    [cbn in e; destruct hh; cbn in e; discriminate
    |rw (template_mkApps_nonapp _ (a :: targs) hH ltac:(discriminate)) in e; discriminate]].
  - (* tApp *)
    destruct (template_mkApps_snoc_inv _ _ _ _ (trans_template_flat t3) hH e) as [l [ef ->]].
    destruct (IHt3 _ ef) as [args [sp ea]].
    exists (args ++ [t4]). split; [now constructor|].
    rw List.map_app ea. reflexivity.
  - (* tConst *)
    destruct targs as [|a targs];
      [|rw (template_mkApps_nonapp _ (a :: targs) hH ltac:(discriminate)) in e; discriminate].
    destruct hh; cbn in e; try discriminate. injection e as -> ->.
    exists []. split; [constructor|reflexivity].
  - (* tInd *)
    destruct (template_mkApps_head_inj _ _ _ _ (eq_refl : T.isApp (T.tInd _ _) = false) hH e) as [eh eargs]. subst targs.
    destruct hh; cbn in eh; try discriminate. injection eh as -> ->.
    exists args. split; [constructor|reflexivity].
  - (* tConstruct *)
    destruct (template_mkApps_head_inj _ _ _ _ (eq_refl : T.isApp (T.tConstruct _ _ _) = false) hH e) as [eh eargs]. subst targs.
    destruct hh; cbn in eh; try discriminate. injection eh as -> -> ->.
    exists args. split; [constructor|reflexivity].
  - (* tPrim *)
    exfalso. destruct prim as [? []]; destruct targs as [|a0 targs];
      try (cbn in e; destruct hh; cbn in e; discriminate);
      rw (template_mkApps_nonapp _ (a0 :: targs) hH ltac:(discriminate)) in e; discriminate.
  - (* tNat *)
    destruct targs as [|a targs];
      [|rw (template_mkApps_nonapp _ (a :: targs) hH ltac:(discriminate)) in e; discriminate].
    destruct hh; cbn in e; try discriminate. injection e as -> ->.
    exists []. split; [constructor|reflexivity].
Qed.

Lemma trans_spine_inv_nil h (hh : spine_head h) t :
  trans t = trans h -> PCUICEraseAnnotations.spine_of t h [].
Proof.
  intros e. destruct (trans_spine_inv h hh t [] e) as [args [sp ea]].
  destruct args; [exact sp|discriminate].
Qed.

Lemma trans_spine_inv_one h (hh : spine_head h) t a :
  trans t = T.mkApps (trans h) [a] ->
  { x : P.term & (PCUICEraseAnnotations.spine_of t h [x] * (trans x = a))%type }.
Proof.
  intros e. destruct (trans_spine_inv h hh t [a] e) as [args [sp ea]].
  destruct args as [|x [|]]; try discriminate. injection ea as <-.
  exists x. split; [exact sp|reflexivity].
Qed.

Lemma trans_string_list_shape_inv n p l : trans l = T.string_list n p ->
  PCUICEraseAnnotations.string_list_shape n p l.
Proof.
  induction p as [|c p IH] in l |- *; cbn [T.string_list PCUICEraseAnnotations.string_list_shape fold_right].
  - intros e. change (T.mkApps (T.tConstruct n.(sn_list) 0 n.(sn_list_univ)) [T.string_char n])
      with (T.mkApps (trans (P.tConstruct n.(sn_list) 0 n.(sn_list_univ) [])) [T.string_char n]) in e.
    destruct (trans_spine_inv_one _ (sh_construct _ _ _) l _ e) as [ch [sp ech]].
    exists ch. split; [exact sp|].
    apply (trans_spine_inv_nil _ (sh_ind _ _)). exact ech.
  - intros e.
    change (T.mkApps (T.tConstruct n.(sn_list) 1 n.(sn_list_univ)))
      with (T.mkApps (trans (P.tConstruct n.(sn_list) 1 n.(sn_list_univ) []))) in e.
    destruct (trans_spine_inv _ (sh_construct _ _ _) l _ e) as [args [sp ea]].
    destruct args as [|ch [|x [|rest [|]]]]; try discriminate.
    cbn in ea. injection ea as ech ex erest.
    unfold T.string_character in ex.
    change (T.tConst n.(sn_of_nat) []) with (trans (P.tConst n.(sn_of_nat) [])) in ex.
    destruct (trans_spine_inv_one _ (sh_const _ _) x _ ex) as [v [spx ev]].
    exists ch, x, v, rest. split; [exact sp|]. split.
    { apply (trans_spine_inv_nil _ (sh_ind _ _)). exact ech. }
    split; [exact spx|]. split.
    { apply (trans_spine_inv_nil _ (sh_nat _ _)). exact ev. }
    apply IH. exact erest.
Qed.

(** A Template expansion determines the shape of any PCUIC term translating
    to it: the checker reads [string_shape] off the syntax it is given. *)
Lemma trans_string_shape_inv n p e : trans e = T.string_expansion n p ->
  PCUICEraseAnnotations.string_shape n p e.
Proof.
  unfold T.string_expansion. intros h.
  change (T.tConst n.(sn_of_list) []) with (trans (P.tConst n.(sn_of_list) [])) in h.
  destruct (trans_spine_inv_one _ (sh_const _ _) e _ h) as [l [sp el]].
  exists l. split; [exact sp|]. now apply trans_string_list_shape_inv.
Qed.

Lemma trans_local_length Γ : List.length (trans_local Γ) = List.length Γ.
Proof. apply List.length_map. Qed.

Lemma trans_global_decls_length Σ Σ' :
  trans_global_decls Σ = Some Σ' -> List.length Σ' = List.length Σ.
Proof.
  intro translated. unfold trans_global_decls in translated.
  pose proof (map_option_out_length _ _ translated) as lengths.
  rw List.length_map in lengths. symmetry. exact lengths.
Qed.
