(* Distributed under the terms of the MIT license. *)
(** * Direct checking of declaration types, contexts, and constants

    Runtime values contain Template syntax and inferred sorts only. Annotated
    declarations are existential witnesses inside the correctness proofs. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary
  PCUICWfUniverses PCUICQuotSchemaTyping PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC.Conversion Require PCUICRaiseJoin.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From MetaRocq.PCUIC.Conversion Require Import PCUICFixArgumentRelevance.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations.
From Partial Require Import Util Partial.
From MetaRocq.PCUIC Require PCUICGlobalEnv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_context_view declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance (raw : Ast.Env.context) :=
  map (TemplateBasicAst.map_decl (direct_cast_view declarations valid_instance)) raw.

Definition direct_constant_view declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance (raw : Ast.Env.constant_body) : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := direct_cast_view declarations valid_instance raw.(Ast.Env.cst_type);
     Ast.Env.cst_body := option_map (direct_cast_view declarations valid_instance) raw.(Ast.Env.cst_body);
     Ast.Env.cst_universes := raw.(Ast.Env.cst_universes);
     Ast.Env.cst_relevance := raw.(Ast.Env.cst_relevance);
     Ast.Env.cst_quot := raw.(Ast.Env.cst_quot) ; Ast.Env.cst_height := raw.(Ast.Env.cst_height); Ast.Env.cst_abbrev := raw.(Ast.Env.cst_abbrev); Ast.Env.cst_opaque := raw.(Ast.Env.cst_opaque)  |}.
(** ** Sharing the stored view with the raw declaration

    [direct_cast_view] rebuilds every node it passes, although on Lean
    exports (no casts) it changes only unsaturated inductive and constructor
    heads.  [direct_cast_view_delta] computes the same view but answers
    [None] when the view is the input itself, so [direct_cast_view_shared]
    returns the input term (physically, once extracted) for every unchanged
    subterm.  [direct_cast_view_shared_eq] proves it equal to
    [direct_cast_view]; the stored checked declaration uses it. *)
Section CastViewShared.
Context declarations `{signature_backend : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).

Definition view_pick {A} (x : A) (o : option A) : A :=
  match o with None => x | Some y => y end.

Definition view_list_delta (delta : Ast.term -> option Ast.term) :=
  fix go (l : list Ast.term) : option (list Ast.term) :=
  match l with
  | [] => None
  | x :: xs =>
      match delta x, go xs with
      | None, None => None
      | dx, dxs => Some (view_pick x dx :: view_pick xs dxs)
      end
  end.

Definition view_branches_delta (delta : Ast.term -> option Ast.term) :=
  fix go (l : list (Ast.branch Ast.term)) : option (list (Ast.branch Ast.term)) :=
  match l with
  | [] => None
  | b :: bs =>
      match delta b.(Ast.bbody), go bs with
      | None, None => None
      | db, dbs => Some ({| Ast.bcontext := b.(Ast.bcontext); Ast.bbody := view_pick b.(Ast.bbody) db |}
                         :: view_pick bs dbs)
      end
  end.

Definition view_defs_delta (delta : Ast.term -> option Ast.term) :=
  fix go (l : list (TemplateBasicAst.def Ast.term)) : option (list (TemplateBasicAst.def Ast.term)) :=
  match l with
  | [] => None
  | d :: rest =>
      match delta d.(TemplateBasicAst.dtype), delta d.(TemplateBasicAst.dbody), go rest with
      | None, None, None => None
      | dty, dbo, drest => Some ({| TemplateBasicAst.dname := d.(TemplateBasicAst.dname); TemplateBasicAst.dtype := view_pick d.(TemplateBasicAst.dtype) dty;
                                    TemplateBasicAst.dbody := view_pick d.(TemplateBasicAst.dbody) dbo; TemplateBasicAst.rarg := d.(TemplateBasicAst.rarg) |}
                                 :: view_pick rest drest)
      end
  end.

Fixpoint direct_cast_view_delta (raw : Ast.term) : option Ast.term :=
  match raw with
  | Ast.tCast t _ _ => Some (view_pick t (direct_cast_view_delta t))
  | Ast.tProd na A B =>
      match direct_cast_view_delta A, direct_cast_view_delta B with
      | None, None => None
      | dA, dB => Some (Ast.tProd na (view_pick A dA) (view_pick B dB))
      end
  | Ast.tLambda na A b =>
      match direct_cast_view_delta A, direct_cast_view_delta b with
      | None, None => None
      | dA, db => Some (Ast.tLambda na (view_pick A dA) (view_pick b db))
      end
  | Ast.tLetIn na b A t =>
      match direct_cast_view_delta b, direct_cast_view_delta A, direct_cast_view_delta t with
      | None, None, None => None
      | db, dA, dt => Some (Ast.tLetIn na (view_pick b db) (view_pick A dA) (view_pick t dt))
      end
  | Ast.tApp f args =>
      if Ast.isApp f then None else
      match args with
      | [] => None
      | _ :: _ =>
          let df := if TemplateDirectCheckApplication.direct_saturated declarations f #|args| then None else direct_cast_view_delta f in
          match df, view_list_delta direct_cast_view_delta args with
          | None, None => None
          | df, dargs => Some (Ast.mkApps (view_pick f df) (view_pick args dargs))
          end
      end
  | Ast.tCase ci p c brs =>
      let dparams := view_list_delta direct_cast_view_delta p.(Ast.pparams) in
      let dret := direct_cast_view_delta p.(Ast.preturn) in
      let dinv := match p.(Ast.pinvert) with
                  | None => None
                  | Some l => option_map Some (view_list_delta direct_cast_view_delta l)
                  end in
      let dc := direct_cast_view_delta c in
      let dbrs := view_branches_delta direct_cast_view_delta brs in
      match dparams, dret, dinv, dc, dbrs with
      | None, None, None, None, None => None
      | _, _, _, _, _ => Some (Ast.tCase ci
          {| Ast.puinst := p.(Ast.puinst); Ast.pparams := view_pick p.(Ast.pparams) dparams;
             Ast.pcontext := p.(Ast.pcontext); Ast.preturn := view_pick p.(Ast.preturn) dret;
             Ast.pinvert := view_pick p.(Ast.pinvert) dinv |}
          (view_pick c dc) (view_pick brs dbrs))
      end
  | Ast.tFix ds n => option_map (fun ds => Ast.tFix ds n) (view_defs_delta direct_cast_view_delta ds)
  | Ast.tCoFix ds n => option_map (fun ds => Ast.tCoFix ds n) (view_defs_delta direct_cast_view_delta ds)
  | Ast.tProj p c => option_map (Ast.tProj p) (direct_cast_view_delta c)
  | Ast.tArray u xs d A =>
      match view_list_delta direct_cast_view_delta xs, direct_cast_view_delta d, direct_cast_view_delta A with
      | None, None, None => None
      | dxs, dd, dA => Some (Ast.tArray u (view_pick xs dxs) (view_pick d dd) (view_pick A dA))
      end
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ =>
      if TemplateDirectCheckApplication.direct_saturated declarations raw 0 then None
      else Some (direct_global_view declarations valid_instance raw)
  | _ => None
  end.

Definition direct_cast_view_shared (raw : Ast.term) : Ast.term :=
  view_pick raw (direct_cast_view_delta raw).

Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation shares := (fun t : Ast.term => direct_cast_view_shared t = view t).

Lemma view_list_delta_spec (l : list Ast.term) :
  All shares l -> view_pick l (view_list_delta direct_cast_view_delta l) = map view l.
Proof.
  induction 1 as [|x xs hx hxs ih]; [reflexivity|]. cbn. unfold direct_cast_view_shared in hx.
  destruct (direct_cast_view_delta x) as [y|], (view_list_delta direct_cast_view_delta xs) as [ys|];
    cbn in *; congruence.
Qed.

Lemma view_branches_delta_spec (l : list (Ast.branch Ast.term)) :
  All (fun b => shares b.(Ast.bbody)) l ->
  view_pick l (view_branches_delta direct_cast_view_delta l) = map (Ast.map_branch view) l.
Proof.
  induction 1 as [|[ctx b] xs hx hxs ih]; [reflexivity|]. cbn in *. unfold direct_cast_view_shared in hx.
  unfold Ast.map_branch in *; cbn.
  destruct (direct_cast_view_delta b) as [y|], (view_branches_delta direct_cast_view_delta xs) as [ys|];
    cbn in *; congruence.
Qed.

Lemma view_defs_delta_spec (l : list (TemplateBasicAst.def Ast.term)) :
  All (fun d => shares d.(TemplateBasicAst.dtype) * shares d.(TemplateBasicAst.dbody)) l ->
  view_pick l (view_defs_delta direct_cast_view_delta l) = map (fun d => TemplateBasicAst.map_def view view d) l.
Proof.
  induction 1 as [|[na ty bo k] xs [hty hbo] hxs ih]; [reflexivity|]. cbn in *.
  unfold direct_cast_view_shared in hty, hbo. unfold TemplateBasicAst.map_def in *; cbn.
  destruct (direct_cast_view_delta ty) as [y|], (direct_cast_view_delta bo) as [z|],
    (view_defs_delta direct_cast_view_delta xs) as [ys|]; cbn in *; congruence.
Qed.

Lemma view_pick_option_map {A} (x : A) (f : A -> A) (o : option A) :
  view_pick (f x) (option_map f o) = f (view_pick x o).
Proof. now destruct o. Qed.

Fixpoint direct_cast_view_shared_eq (raw : Ast.term) {struct raw} :
  direct_cast_view_shared raw = view raw.
Proof.
  unfold direct_cast_view_shared.
  destruct raw as [| | | |t k v|na A B|na A b|na b A t|f args| | | |ci p c brs|pr c|ds n|ds n| | | |u xs d A| |];
    cbn [direct_cast_view_delta direct_cast_view]; try reflexivity.
  all: try (unfold TemplateDirectCheckApplication.direct_global_checked_view; now destruct TemplateDirectCheckApplication.direct_saturated).
  - exact (direct_cast_view_shared_eq t).
  - pose proof (direct_cast_view_shared_eq A) as hA. pose proof (direct_cast_view_shared_eq B) as hB.
    unfold direct_cast_view_shared in hA, hB.
    destruct (direct_cast_view_delta A), (direct_cast_view_delta B); cbn in *; congruence.
  - pose proof (direct_cast_view_shared_eq A) as hA. pose proof (direct_cast_view_shared_eq b) as hb.
    unfold direct_cast_view_shared in hA, hb.
    destruct (direct_cast_view_delta A), (direct_cast_view_delta b); cbn in *; congruence.
  - pose proof (direct_cast_view_shared_eq b) as hb. pose proof (direct_cast_view_shared_eq A) as hA.
    pose proof (direct_cast_view_shared_eq t) as ht. unfold direct_cast_view_shared in hb, hA, ht.
    destruct (direct_cast_view_delta b), (direct_cast_view_delta A), (direct_cast_view_delta t); cbn in *; congruence.
  - destruct (Ast.isApp f) eqn:app; [reflexivity|].
    destruct args as [|a rest]; [reflexivity|].
    pose proof (view_list_delta_spec (a :: rest)
      (All_cons (direct_cast_view_shared_eq a)
        ((fix go (l : list Ast.term) : All shares l :=
            match l with [] => All_nil | x :: xs => All_cons (direct_cast_view_shared_eq x) (go xs) end) rest)))
      as hargs.
    assert (pick : forall df dargs,
      view_pick (Ast.tApp f (a :: rest)) (match df with
        | Some _ => Some (Ast.mkApps (view_pick f df) (view_pick (a :: rest) dargs))
        | None => match dargs with
                  | Some l => Some (Ast.mkApps (view_pick f df) (view_pick (a :: rest) (Some l)))
                  | None => None end end) =
      Ast.mkApps (view_pick f df) (view_pick (a :: rest) dargs)).
    { intros [] []; cbn; try reflexivity. destruct f; try discriminate; reflexivity. }
    refine (eq_trans (pick _ _) _). rewrite hargs. f_equal.
    destruct (TemplateDirectCheckApplication.direct_saturated declarations f #|a :: rest|); [reflexivity|].
    exact (direct_cast_view_shared_eq f).
  - destruct p as [pu pars pctx pret pinv]; cbn.
    pose proof (view_list_delta_spec pars
      ((fix go (l : list Ast.term) : All shares l :=
          match l with [] => All_nil | x :: xs => All_cons (direct_cast_view_shared_eq x) (go xs) end) pars))
      as hpars.
    assert (hinv : view_pick pinv (match pinv with
                  | None => None
                  | Some l => option_map Some (view_list_delta direct_cast_view_delta l)
                  end) = option_map (map view) pinv).
    { destruct pinv as [l|]; [|reflexivity].
      pose proof (view_list_delta_spec l
        ((fix go (l : list Ast.term) : All shares l :=
            match l with [] => All_nil | x :: xs => All_cons (direct_cast_view_shared_eq x) (go xs) end) l))
        as hl.
      cbn. destruct (view_list_delta direct_cast_view_delta l); cbn in *; congruence. }
    pose proof (view_branches_delta_spec brs
      ((fix go (l : list (Ast.branch Ast.term)) : All (fun b => shares b.(Ast.bbody)) l :=
          match l with [] => All_nil | x :: xs => All_cons (direct_cast_view_shared_eq x.(Ast.bbody)) (go xs) end) brs))
      as hbrs.
    pose proof (direct_cast_view_shared_eq pret) as hret. pose proof (direct_cast_view_shared_eq c) as hc.
    unfold direct_cast_view_shared in hret, hc.
    unfold Ast.map_predicate; cbn.
    destruct (view_list_delta direct_cast_view_delta pars), (direct_cast_view_delta pret),
      (match pinv with
       | None => None
       | Some l => option_map Some (view_list_delta direct_cast_view_delta l)
       end), (direct_cast_view_delta c), (view_branches_delta direct_cast_view_delta brs);
      cbn in *; congruence.
  - pose proof (direct_cast_view_shared_eq c) as h. unfold direct_cast_view_shared in h.
    destruct (direct_cast_view_delta c); cbn in *; congruence.
  - pose proof (view_defs_delta_spec ds
      ((fix go (l : list (TemplateBasicAst.def Ast.term)) : All (fun d => shares d.(TemplateBasicAst.dtype) * shares d.(TemplateBasicAst.dbody)) l :=
          match l with [] => All_nil
          | x :: xs => All_cons (direct_cast_view_shared_eq x.(TemplateBasicAst.dtype), direct_cast_view_shared_eq x.(TemplateBasicAst.dbody)) (go xs) end) ds))
      as hds.
    destruct (view_defs_delta direct_cast_view_delta ds); cbn in *; congruence.
  - pose proof (view_defs_delta_spec ds
      ((fix go (l : list (TemplateBasicAst.def Ast.term)) : All (fun d => shares d.(TemplateBasicAst.dtype) * shares d.(TemplateBasicAst.dbody)) l :=
          match l with [] => All_nil
          | x :: xs => All_cons (direct_cast_view_shared_eq x.(TemplateBasicAst.dtype), direct_cast_view_shared_eq x.(TemplateBasicAst.dbody)) (go xs) end) ds))
      as hds.
    destruct (view_defs_delta direct_cast_view_delta ds); cbn in *; congruence.
  - pose proof (view_list_delta_spec xs
      ((fix go (l : list Ast.term) : All shares l :=
          match l with [] => All_nil | x :: xs => All_cons (direct_cast_view_shared_eq x) (go xs) end) xs))
      as hxs. pose proof (direct_cast_view_shared_eq d) as hd.
    pose proof (direct_cast_view_shared_eq A) as hA. unfold direct_cast_view_shared in hd, hA.
    destruct (view_list_delta direct_cast_view_delta xs), (direct_cast_view_delta d), (direct_cast_view_delta A);
      cbn in *; congruence.
Qed.

Definition direct_constant_view_shared (raw : Ast.Env.constant_body) : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := direct_cast_view_shared raw.(Ast.Env.cst_type);
     Ast.Env.cst_body := option_map direct_cast_view_shared raw.(Ast.Env.cst_body);
     Ast.Env.cst_universes := raw.(Ast.Env.cst_universes);
     Ast.Env.cst_relevance := raw.(Ast.Env.cst_relevance);
     Ast.Env.cst_quot := raw.(Ast.Env.cst_quot) ; Ast.Env.cst_height := raw.(Ast.Env.cst_height); Ast.Env.cst_abbrev := raw.(Ast.Env.cst_abbrev); Ast.Env.cst_opaque := raw.(Ast.Env.cst_opaque)  |}.

Lemma direct_constant_view_shared_eq raw :
  direct_constant_view_shared raw = direct_constant_view declarations valid_instance raw.
Proof.
  unfold direct_constant_view_shared, direct_constant_view.
  rewrite direct_cast_view_shared_eq. destruct (Ast.Env.cst_body raw) as [b|]; cbn; [|reflexivity].
  now rewrite direct_cast_view_shared_eq.
Qed.
End CastViewShared.


Local Abbreviation lu := (Universe.make (LevelExpr.make (Level.lvar 0))).
Local Abbreviation lv := (Universe.make (LevelExpr.make (Level.lvar 1))).

(** [quot_name_kind] on Template declarations: the name is a declared constant
    of the given quotient kind. *)
Definition direct_quot_name (declarations : Ast.Env.global_declarations) (name : option kername) (k : quot_kind) : bool :=
  match name with
  | Some c =>
    match template_lookup declarations c with
    | Some (Ast.Env.ConstantDecl d) => eqb d.(Ast.Env.cst_quot) (Some k)
    | _ => false
    end
  | None => false
  end.

Definition direct_no_body (b : option Ast.term) : bool :=
  match b with None => true | Some _ => false end.

(** [quot_eq_shape] on Template declarations: the equality type is a
    one-level, constraint-free inductive with one body in SProp, one
    constructor with no field and the index [tRel 0], and the telescope of
    a type and two of its terms.  The Template constructor fields are open
    over the block's arity, inserted below the parameters: with two
    parameters the index [tRel 0] of the PCUIC declaration reads [tRel 0]
    here as well ([direct_eq_shape_sound] uses the well-formedness of the
    environment for the parameter count). *)
Definition direct_eq_shape (declarations : Ast.Env.global_declarations) (name : option kername) : bool :=
  match name with
  | Some e =>
    match template_lookup declarations e with
    | Some (Ast.Env.InductiveDecl m) =>
      PCUICEnvironment.quot_universesb QuotType m.(Ast.Env.ind_universes) &&
      Nat.eqb m.(Ast.Env.ind_npars) 2 &&
      match m.(Ast.Env.ind_bodies) with
      | [b] =>
        eqb b.(Ast.Env.ind_sort) sSProp &&
        match b.(Ast.Env.ind_ctors) with
        | [c] =>
          match c.(Ast.Env.cstr_args), c.(Ast.Env.cstr_indices) with
          | [], [i] => eqb i (Ast.tRel 0)
          | _, _ => false
          end
        | _ => false
        end &&
        match b.(Ast.Env.ind_indices) ++ m.(Ast.Env.ind_params) with
        | [d0; d1; d2] =>
          [&& direct_no_body d0.(TemplateBasicAst.decl_body),
              direct_no_body d1.(TemplateBasicAst.decl_body),
              direct_no_body d2.(TemplateBasicAst.decl_body),
              eqb d0.(TemplateBasicAst.decl_type) (Ast.tRel 1),
              eqb d1.(TemplateBasicAst.decl_type) (Ast.tRel 0) &
              eqb d2.(TemplateBasicAst.decl_type) (Ast.tSort (sType lu))]
        | _ => false
        end
      | _ => false
      end
    | _ => false
    end
  | None => false
  end.

(** [quot_names_kinds]: the declaration is the retroknowledge constant of its
    kind, and the constants its schema mentions are declared with theirs. *)
Definition direct_quot_names (declarations : Ast.Env.global_declarations) (retro : Retroknowledge.t) (kn : kername) (k : quot_kind) : bool :=
  match k with
  | QuotType => eqb retro.(Retroknowledge.retro_quot) (Some kn)
  | QuotMk => eqb retro.(Retroknowledge.retro_quot_mk) (Some kn) &&
      direct_quot_name declarations retro.(Retroknowledge.retro_quot) QuotType
  | QuotLift => direct_quot_name declarations retro.(Retroknowledge.retro_quot) QuotType &&
      direct_quot_name declarations retro.(Retroknowledge.retro_quot_mk) QuotMk &&
      direct_eq_shape declarations retro.(Retroknowledge.retro_eq)
  | QuotInd => direct_quot_name declarations retro.(Retroknowledge.retro_quot) QuotType &&
      direct_quot_name declarations retro.(Retroknowledge.retro_quot_mk) QuotMk
  end.

(** The sorts the schema mentions: SProp and the declaration's own levels. *)
Definition direct_quot_sorts (valid_sort : sort -> bool) (k : quot_kind) : bool :=
  valid_sort sSProp && valid_sort (sType lu) &&
  match k with QuotLift => valid_sort (sType lv) | _ => true end.

(** A quotient constant (TO_REVIEW.md, 1.10): no body, the universes of its
    kind, the relevance of its schema's sort, the schema's sorts in scope, the
    name ties, and the declared type equal to the schema of its kind. The sort
    returned is the schema's, so the type is not inferred again. *)
Definition direct_quot_checks (declarations : Ast.Env.global_declarations)
    `{signature_backend : direct_signature_backend declarations}
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (retro : Retroknowledge.t) (kn : kername) (k : quot_kind) q m e
    (raw : Ast.Env.constant_body) : bool :=
  [&& direct_no_body raw.(Ast.Env.cst_body),
      PCUICEnvironment.quot_universesb k raw.(Ast.Env.cst_universes),
      eqb (relevance_of_sort (quot_sort q m e k)) raw.(Ast.Env.cst_relevance),
      direct_quot_sorts valid_sort k,
      direct_quot_names declarations retro kn k &
      eqb (direct_cast_view declarations valid_instance raw.(Ast.Env.cst_type)) (trans (quot_type q m e k))].

Definition direct_quot_declaration (declarations : Ast.Env.global_declarations)
    `{signature_backend : direct_signature_backend declarations}
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (retro : Retroknowledge.t) (kn : kername) (k : quot_kind)
    (raw : Ast.Env.constant_body) : option sort :=
  match retro.(Retroknowledge.retro_quot), retro.(Retroknowledge.retro_quot_mk),
        retro.(Retroknowledge.retro_eq) with
  | Some q, Some m, Some e =>
    if direct_quot_checks declarations valid_sort valid_instance retro kn k q m e raw
    then Some (quot_sort q m e k) else None
  | _, _, _ => None
  end.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_driver declarations universes}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

(** The declared type is sorted before the optional value is compared. *)
Definition direct_declaration Γ relevance rawA rawb : partial (option sort) :=
  direct_bind (direct_sort declarations universes Γ (infer rawA Γ)) (fun s =>
    if eqb (relevance_of_sort s) relevance then
      match rawb with
      | None => p_ret (Some s)
      | Some b => direct_bind (direct_check_with declarations universes valid_instance infer b Γ (view rawA))
          (fun _ => p_ret (Some s))
      end
    else p_ret None).

Fixpoint direct_context Γ (raw : Ast.Env.context) : partial (option (list sort)) :=
  match raw with
  | [] => p_ret (Some [])
  | d :: rest => direct_bind (direct_context Γ rest) (fun sorts =>
      direct_bind (direct_declaration (direct_context_view declarations valid_instance rest ++ Γ)
        d.(TemplateBasicAst.decl_name).(binder_relevance) d.(TemplateBasicAst.decl_type)
        d.(TemplateBasicAst.decl_body)) (fun s => p_ret (Some (s :: sorts))))
  end.

Definition direct_constant_declaration (retro : Retroknowledge.t) (kn : kername)
    (raw : Ast.Env.constant_body) : partial (option sort) :=
  match raw.(Ast.Env.cst_quot) with
  | Some k => p_ret (direct_quot_declaration declarations valid_sort valid_instance retro kn k raw)
  | None => direct_declaration [] raw.(Ast.Env.cst_relevance) raw.(Ast.Env.cst_type) raw.(Ast.Env.cst_body)
  end.
End Algorithm.

(** Translation is injective at variables and sorts: an application node
    translates to a Template application. *)
Ltac trans_head_inv :=
  lazymatch goal with
  | |- match trans ?f with _ => _ end = _ -> _ => destruct (trans f); cbn; discriminate
  | |- Ast.mkApps _ (map trans ?args) = _ -> _ => destruct (map trans args); cbn; discriminate
  | |- trans_prim _ ?p = _ -> _ => destruct p as [? []]; cbn; discriminate
  end.

Lemma trans_rel_inv t n : not_up t -> trans t = Ast.tRel n -> t = tRel n.
Proof.
  intros nu; destruct t; cbn in nu |- *; try contradiction; try discriminate; try congruence.
  all: trans_head_inv.
Qed.

Lemma trans_sort_inv t s : not_up t -> trans t = Ast.tSort s -> t = tSort s.
Proof.
  intros nu; destruct t; cbn in nu |- *; try contradiction; try discriminate; try congruence.
  all: trans_head_inv.
Qed.

Lemma mkApps_rel_inv t l n : Ast.mkApps t l = Ast.tRel n -> l = [] /\ t = Ast.tRel n.
Proof. destruct l; cbn; [now intros ->|]. destruct t; discriminate. Qed.

(** A constructor index below at least one parameter or field that reads
    [tRel 0] once open over the block's arity is the variable [tRel 0]: the
    arity is inserted below the parameters, and an occurrence of the block
    itself would read a variable at the parameters' depth. *)
Lemma abstract_trans_rel0_inv kn ninds k u t :
  0 < k -> not_up t -> abstract_inductive_block kn ninds k u (trans t) = Ast.tRel 0 -> t = tRel 0.
Proof.
  intros hk nu. destruct t; cbn in nu |- *; try discriminate; try contradiction.
  - destruct (Nat.leb k n) eqn:hle; intros [= h]; [|now subst].
    apply Nat.leb_le in hle. lia.
  - have app : forall x y : Ast.term, exists g l,
      match x with T.tApp f args => T.tApp f (args ++ [y]) | _ => T.tApp x [y] end = T.tApp g l /\ l <> [].
    { intros x y. destruct x; eexists _, _; split; try reflexivity; try discriminate.
      now destruct args. }
    destruct (app (trans t3) (trans t4)) as [g [l [-> hl]]].
    cbn [abstract_inductive_block]. intros h.
    apply mkApps_rel_inv in h as [h _]. apply map_eq_nil in h. contradiction.
  - destruct args as [|a args]; cbn;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      cbn; try discriminate; intros [= h]; lia.
  - destruct args as [|a args]; cbn;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      cbn; try discriminate; intros [= h]; lia.
  - destruct prim as [? []]; cbn; discriminate.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Definition direct_declaration_spec Γ relevance rawA rawb result : Prop :=
  match result with
  | None => True
  | Some s => ∥ ∑ A b,
      lift_typing typing Σ Γ (Judge b A (Some s) (Some relevance)) *
      (trans A = view rawA) * (option_map trans b = option_map view rawb) ∥
  end.

Lemma direct_declaration_correct Γ (wfΓ : wf_local Σ Γ) relevance rawA rawb :
  exists result, direct_declaration declarations universes valid_sort valid_instance guard
    (trans_local Γ) relevance rawA rawb ↦ result /\ direct_declaration_spec Γ relevance rawA rawb result.
Proof.
  pose proof (correct := template_direct_infer_terms_view_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance sorts instances guard guard_sound).
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ (correct rawA Γ wfΓ))
    as [[s|] [sorted soundA]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  unfold direct_declaration.
  destruct (eqb (relevance_of_sort s) relevance) eqn:rel.
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact sorted|]. rw rel. apply hasdef_ret. }
  destruct soundA as [[A [typedA erasedA]]].
  destruct rawb as [rawb|].
  - destruct (template_direct_check_terms_view_correct wfΣ hInj hNorm hComparison translated conversion
      valid_sort valid_instance sorts instances guard guard_sound rawb Γ wfΓ _ _ typedA)
      as [[[]|] [checked soundb]].
    + exists (Some s). split.
      * eapply direct_bind_some; [exact sorted|]. rw rel -erasedA.
        eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct soundb as [[b [typedb erasedb]]]. apply sq. exists A, (Some b).
        split; [split|]; [|exact erasedA|now cbn; rw erasedb].
        split; [exact typedb|]. exists s. split; [exact typedA|].
        constructor; split; [reflexivity|]. now apply eqb_eq in rel.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact sorted|]. rw rel -erasedA.
      now apply direct_bind_none.
  - exists (Some s). split.
    + eapply direct_bind_some; [exact sorted|]. rw rel. apply hasdef_ret.
    + apply sq. exists A, None. split; [split|]; [|exact erasedA|reflexivity].
      split; [exact tt|]. exists s. split; [exact typedA|]. constructor; split; [reflexivity|]. now apply eqb_eq in rel.
Qed.

Lemma direct_context_correct Γ (wfΓ : wf_local Σ Γ) raw :
  exists result, direct_context declarations universes valid_sort valid_instance guard (trans_local Γ) raw ↦ result /\
    match result with
    | None => True
    | Some ss => ∥ ∑ Δ, wf_local Σ (Γ ,,, Δ) *
        (trans_local Δ = direct_context_view declarations valid_instance raw) * (map decl_sort Δ = ss) ∥
    end.
Proof.
  induction raw as [|[na rawb rawA] raw ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists []. repeat split; try reflexivity; exact wfΓ.
  - destruct ih as [[ss|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[Δ [[wfΔ erasedΔ] sortedΔ]]].
    destruct (direct_declaration_correct (Γ ,,, Δ) wfΔ na.(binder_relevance) rawA rawb)
      as [[s|] [checked typed]].
    + exists (Some (s :: ss)). split.
      * cbn [direct_context]. eapply direct_bind_some; [exact computed|].
        rw -erasedΔ -map_app. eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct typed as [[A [b [[typed erasedA] erasedb]]]]. apply sq.
        exists ({| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |} :: Δ).
        split; [split|].
        -- apply All_local_env_snoc; assumption.
        -- cbn [trans_local direct_context_view map trans_decl TemplateBasicAst.map_decl].
           fold (trans_local Δ). fold (direct_context_view declarations valid_instance raw).
           rw erasedΔ. unfold TemplateBasicAst.map_decl, trans_decl. cbn. now rw erasedA erasedb.
        -- cbn [map decl_sort]. now rw sortedΔ.
    + exists None. split; [|exact I]. cbn [direct_context].
      eapply direct_bind_some; [exact computed|]. rw -erasedΔ -map_app. now apply direct_bind_none.
Qed.

(** Surface elaborations of a telescope (TO_REVIEW.md 54). A declaration's
    type may be elaborated with root lifts, by a cast; the lifts below a sort
    leave the type's elements alone, so the type read below them is an
    elaboration at a sort of the same relevance. The parameter and index
    telescopes of an inductive are elaborated this way, which is what
    [surface_inductives] records. Their sorts are not the inferred ones, and
    nothing reads them. *)
Lemma surface_sorted {Γ A s} : Σ ⨾ Γ ⊢ A : tSort s ->
  ∑ s0, (Σ ⨾ Γ ⊢ source_surface_core A : tSort s0) * (relevance_of_sort s0 = relevance_of_sort s).
Proof.
  revert s. induction A; intros s0 h; try (exists s0; split; [exact h|reflexivity]).
  2: { exfalso. exact (arity_lift_not_sorted wfΣ hInj hNorm h). }
  cbn [source_surface_core]. destruct (inversion_tUp h) as [inner [w l]].
  destruct (IHA _ inner) as [s1 [h1 r1]]. exists s1. split; [exact h1|].
  rw r1 (leq_relevance_eq l).
  exact (sort_relevance_unique wfΣ hInj hNorm (type_Up _ _ _ _ _ inner w l) h).
Qed.

Lemma surface_declaration {Γ b A s r} :
  lift_typing typing Σ Γ (Judge b A (Some s) (Some r)) ->
  ∑ s0, lift_typing typing Σ Γ (Judge b (source_surface_core A) (Some s0) (Some r)).
Proof.
  intros [value [r0 [typeA [[equal rel]]]]]. cbn in equal, rel, value, typeA. subst r0.
  destruct (surface_sorted typeA) as [s0 [typed0 rel0]].
  exists s0. split.
  - destruct b as [b|]; cbn in value |- *; [|exact tt].
    exact (typing_source_surface_core wfΣ hInj hNorm value typeA).
  - exists s0. split; [exact typed0|]. constructor; split; [reflexivity|].
    cbn in rel |- *. now rw rel0.
Qed.

Lemma direct_surface_context_correct Γ (wfΓ : wf_local Σ Γ) raw :
  exists result, direct_context declarations universes valid_sort valid_instance guard (trans_local Γ) raw ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ Δ, wf_local Σ (Γ ,,, Δ) *
        (trans_local Δ = direct_context_view declarations valid_instance raw) *
        Forall (fun d => not_up d.(decl_type)) Δ ∥
    end.
Proof.
  induction raw as [|[na rawb rawA] raw ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists []. repeat split; try reflexivity; try exact wfΓ; constructor.
  - destruct ih as [[ss|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[Δ [[wfΔ erasedΔ] surfaceΔ]]].
    destruct (direct_declaration_correct (Γ ,,, Δ) wfΔ na.(binder_relevance) rawA rawb)
      as [[s|] [checked typed]].
    + exists (Some (s :: ss)). split.
      * cbn [direct_context]. eapply direct_bind_some; [exact computed|].
        rw -erasedΔ -map_app. eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct typed as [[A [b [[typed erasedA] erasedb]]]].
        destruct (surface_declaration typed) as [s0 typed0]. apply sq.
        exists ({| decl_name := na; decl_body := b; decl_type := source_surface_core A; decl_sort := s0 |} :: Δ).
        split; [split|].
        -- apply All_local_env_snoc; assumption.
        -- cbn [trans_local direct_context_view map trans_decl TemplateBasicAst.map_decl].
           fold (trans_local Δ). fold (direct_context_view declarations valid_instance raw).
           rw erasedΔ. unfold TemplateBasicAst.map_decl, trans_decl. cbn.
           now rw template_trans_source_surface_core erasedA erasedb.
        -- constructor; [exact (source_surface_core_not_lift A)|exact surfaceΔ].
    + exists None. split; [|exact I]. cbn [direct_context].
      eapply direct_bind_some; [exact computed|]. rw -erasedΔ -map_app. now apply direct_bind_none.
Qed.

(** The quotient checks are sound: each boolean reflects its clause of
    [on_quot_decl] through the translation of the environment. *)
Lemma direct_quot_name_sound name k :
  direct_quot_name declarations name k = true -> quot_name_kind Σ.1 name k.
Proof.
  unfold direct_quot_name, quot_name_kind. destruct name as [c|]; [|discriminate].
  destruct (template_lookup declarations c) as [[rd|rm]|] eqn:look; try discriminate.
  intros h. apply eqb_eq in h.
  destruct (translated.(direct_completed_reflection) _ _ look) as [d [found erased]].
  unfold lookup_env. rw found.
  destruct d as [cd|md]; cbn in erased; [|destruct (trans_minductive_body _ _); discriminate].
  injection erased as <-. exact h.
Qed.

Lemma direct_no_body_trans d :
  direct_no_body (trans_decl d).(TemplateBasicAst.decl_body) = true -> d.(decl_body) = None.
Proof. unfold trans_decl; cbn. destruct d.(decl_body); cbn; [discriminate|reflexivity]. Qed.

Lemma trans_decl_rel d n : not_up d.(decl_type) ->
  eqb (trans_decl d).(TemplateBasicAst.decl_type) (Ast.tRel n) = true -> d.(decl_type) = tRel n.
Proof. unfold trans_decl; cbn. intros nu h. apply eqb_eq in h. now apply trans_rel_inv. Qed.

Lemma trans_decl_sort d s : not_up d.(decl_type) ->
  eqb (trans_decl d).(TemplateBasicAst.decl_type) (Ast.tSort s) = true -> d.(decl_type) = tSort s.
Proof. unfold trans_decl; cbn. intros nu h. apply eqb_eq in h. now apply trans_sort_inv. Qed.

(** An inductive's telescope carries no root lift (TO_REVIEW.md, 54).  The
    checker reads the shape on the erased declaration, where
    [tUp s s' (tRel 0)] and [tRel 0] look alike, so the shape it checks is the
    PCUIC one only for a declaration whose types have no root lift; an
    elaborated environment has none there, since a context type is elaborated
    by inference alone and never coerced.  A constructor index may be
    coerced, but not one whose type is a parameter assumption: [tUp] has a
    sort for type, and a variable without a body is not convertible to one.
    The clause states that fact for the one shape the quotient schema reads,
    a single index of type [tRel 1] over two parameters. *)
Definition inductive_surface (m : mutual_inductive_body) : Prop :=
  forall b, List.In b m.(ind_bodies) ->
    Logic.and (Forall (fun d => not_up d.(decl_type)) (m.(ind_params) ,,, b.(ind_indices)))
      (forall c i d, List.In c b.(ind_ctors) -> c.(cstr_args) = [] -> c.(cstr_indices) = [i] ->
        b.(ind_indices) = [d] -> d.(decl_type) = tRel 1 ->
        option_map decl_body (nth_error m.(ind_params) 1) = Some None -> not_up i).

Definition surface_inductives (Σ : PCUICEnvironment.global_env) : Prop :=
  forall kn m, PCUICEnvironment.lookup_env Σ kn = Some (InductiveDecl m) -> inductive_surface m.

Definition quot_eq_surface (Σ : PCUICEnvironment.global_env) (name : option kername) : Prop :=
  match name with
  | Some e =>
    match PCUICEnvironment.lookup_env Σ e with
    | Some (InductiveDecl m) => inductive_surface m
    | _ => True
    end
  | None => True
  end.

Lemma surface_inductives_quot_eq Σ0 name : surface_inductives Σ0 -> quot_eq_surface Σ0 name.
Proof.
  intros h. destruct name as [e|]; cbn; [|exact I].
  destruct (PCUICEnvironment.lookup_env Σ0 e) as [[|m]|] eqn:found; try exact I.
  exact (h _ _ found).
Qed.

(** A declared inductive block with two parameters has a parameter: the
    environment is well formed, so the declared count is the number of
    parameter assumptions. *)
Lemma quot_eq_params_nonempty kn md :
  lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some (InductiveDecl md) ->
  md.(ind_npars) = 2 -> 0 < #|md.(ind_params)|.
Proof.
  intros found hn.
  have hdecl : declared_minductive Σ.1 kn md by apply declared_minductive_from_gen.
  have h := PCUICGlobalEnv.declared_minductive_ind_npars (wfΣ := wfΣ) hdecl.
  rw hn in h. move: h. destruct md.(ind_params) => /= h; lia.
Qed.

Lemma direct_eq_shape_sound name : quot_eq_surface Σ.1 name ->
  direct_eq_shape declarations name = true -> quot_eq_shape Σ.1 name.
Proof.
  unfold direct_eq_shape, quot_eq_shape, quot_eq_surface, inductive_surface. destruct name as [e|]; [|intros _; discriminate].
  intros surface.
  destruct (template_lookup declarations e) as [[rd|rm]|] eqn:look; try discriminate.
  intros h.
  destruct (translated.(direct_completed_reflection) _ _ look) as [d [found erased]].
  unfold lookup_env in surface |- *. rw found. rw found in surface.
  destruct d as [cd|md]; cbn in erased; [discriminate|].
  unfold trans_minductive_body, trans_one_ind_body in erased.
  destruct md.(ind_bodies) as [|pb [|pb' rest]] eqn:hbodies; cbn in erased.
  { injection erased as <-. cbn [Ast.Env.ind_bodies] in h.
    move: h => /andP [_ h]. by [] . }
  2:{ destruct pb.(ind_kelim) as [k1|]; cbn in erased; [|discriminate].
      destruct pb'.(ind_kelim) as [k2|]; cbn in erased; [|discriminate].
      destruct (map_option_out _) as [tl|]; cbn in erased; [|discriminate].
      injection erased as <-. cbn [Ast.Env.ind_bodies] in h.
      move: h => /andP [_ h]. by [] . }
  destruct (surface pb) as [sctx sctor]; [try rw hbodies; now left|].
  destruct pb.(ind_kelim) as [kelim|]; cbn in erased; [|discriminate].
  injection erased as <-.
  cbn [Ast.Env.ind_universes Ast.Env.ind_npars Ast.Env.ind_bodies Ast.Env.ind_sort
    Ast.Env.ind_ctors Ast.Env.ind_indices Ast.Env.ind_params] in h.
  move: h => /andP [/andP [huniv hnpars] /andP [/andP [hsort hctor] h]].
  apply Nat.eqb_eq in hnpars.
  have hpars : 0 < #|md.(ind_params)| := quot_eq_params_nonempty _ _ found hnpars.
  split; [now apply PCUICEnvironment.quot_universesb_spec|].
  split; [exact hnpars|].
  split; [now apply eqb_eq|].
  have decls : Logic.and (map decl_body (md.(ind_params) ,,, pb.(ind_indices)) = [None; None; None])
    (map decl_type (md.(ind_params) ,,, pb.(ind_indices)) =
      [tRel 1; tRel 0; tSort (sType (Universe.make (LevelExpr.make (Level.lvar 0))))]).
  { clear hctor. unfold trans_local in h. rw -map_app in h. unfold app_context in sctx |- *.
    destruct (pb.(ind_indices) ++ md.(ind_params)) as [|p0 [|p1 [|p2 [|p3 rest]]]];
      cbn [map] in h; try discriminate.
    move: sctx => /Forall_cons_iff [n0 /Forall_cons_iff [n1 /Forall_cons_iff [n2 _]]].
    move: h => /andP [h0 /andP [h1 /andP [h2 /andP [h3 /andP [h4 h5]]]]].
    cbn [map]. rw (direct_no_body_trans _ h0) (direct_no_body_trans _ h1) (direct_no_body_trans _ h2).
    now rw (trans_decl_rel _ _ n0 h3) (trans_decl_rel _ _ n1 h4) (trans_decl_sort _ _ n2 h5). }
  split; [|exact decls].
  move: hctor. destruct pb.(ind_ctors) as [|c [|c' cs]] eqn:hcs => //=.
  destruct c.(cstr_args) as [|a args] eqn:hargs => //=.
  destruct c.(cstr_indices) as [|i [|i' idx]] eqn:hi0 => //=.
  intros hi; apply eqb_eq in hi. split; [reflexivity|].
  have nc : not_up i.
  { have hdc : declared_constructor Σ.1 (mkInd e 0, 0) md pb c.
    { split; [split; [now apply declared_minductive_from_gen|now rw hbodies]|now rw hcs]. }
    destruct (on_declared_constructor hdc) as [[_ _] [cs0 [_ onc]]].
    pose proof (size := ctx_inst_length onc.(on_cindices)).
    rw context_assumptions_rev context_assumptions_lift_context hi0 in size. cbn in size.
    destruct decls as [hb ht]. unfold app_context in hb, ht.
    destruct pb.(ind_indices) as [|d [|d' r]] eqn:hind; cbn in size; [lia| |].
    2:{ cbn in hb. injection hb as hd hd' _. destruct d as [? [?|] ? ?], d' as [? [?|] ? ?];
        cbn in hd, hd', size; try discriminate; lia. }
    destruct md.(ind_params) as [|q1 [|q2 [|q3 qs]]] eqn:hps; cbn in hb, ht; try discriminate.
    injection hb as _ _ hq2. injection ht as hd _ _.
    eapply (sctor c i d).
    + try rw hcs; now left.
    + exact hargs.
    + exact hi0.
    + first [exact hind|reflexivity].
    + exact hd.
    + cbn. now rw hq2. }
  apply abstract_trans_rel0_inv in hi; [now rw hi|lia|exact nc].
Qed.

Lemma direct_quot_names_sound (eq_surface : quot_eq_surface Σ.1 Σ.1.(retroknowledge).(Retroknowledge.retro_eq)) kn k :
  direct_quot_names declarations Σ.1.(retroknowledge) kn k = true -> quot_names_kinds Σ.1 kn k.
Proof.
  unfold direct_quot_names, quot_names_kinds. destruct k.
  - intros h. now apply eqb_eq in h.
  - move=> /andP [h1 h2]. apply eqb_eq in h1. split; [exact h1|now apply direct_quot_name_sound].
  - move=> /andP [/andP [h1 h2] h3]. split; [now apply direct_quot_name_sound|].
    split; [now apply direct_quot_name_sound|exact (direct_eq_shape_sound _ eq_surface h3)].
  - move=> /andP [h1 h2]. split; now apply direct_quot_name_sound.
Qed.

Lemma direct_quot_sorts_sound k :
  direct_quot_sorts valid_sort k = true ->
  wf_sort Σ sSProp /\ wf_sort Σ (sType lu) /\ (k = QuotLift -> wf_sort Σ (sType lv)).
Proof.
  unfold direct_quot_sorts. move=> /andP [/andP [h1 h2] h3].
  split; [now apply sorts|]. split; [now apply sorts|].
  intros ->. now apply sorts.
Qed.

Lemma direct_quot_declaration_correct (eq_surface : quot_eq_surface Σ.1 Σ.1.(retroknowledge).(Retroknowledge.retro_eq)) kn k raw s :
  direct_quot_declaration declarations valid_sort valid_instance Σ.1.(retroknowledge) kn k raw = Some s ->
  raw.(Ast.Env.cst_quot) = Some k ->
  ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d *
      (trans_constant_body d = direct_constant_view declarations valid_instance raw) ∥.
Proof.
  have names0 := direct_quot_names_sound eq_surface. clear eq_surface.
  unfold direct_quot_declaration.
  destruct (Retroknowledge.retro_quot _) as [q|] eqn:hrq; [|discriminate].
  destruct (Retroknowledge.retro_quot_mk _) as [m|] eqn:hrm; [|discriminate].
  destruct (Retroknowledge.retro_eq _) as [e|] eqn:hre; [|discriminate].
  destruct (direct_quot_checks _ _ _ _ _ _ _ _ _ _) eqn:checks; [|discriminate].
  intros [= <-] plain.
  move: checks => /andP [hbody /andP [huniv /andP [hrel /andP [hsorts /andP [hnames hty]]]]].
  destruct raw as [ty body univs rel quot height abbrev opaque]; cbn in *. subst quot.
  destruct body as [b|]; [discriminate|].
  apply sq.
  try (revert computed; rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated); intro computed).
  destruct (direct_quot_sorts_sound _ hsorts) as [hsP [hsu hsv]].
  have names := names0 _ _ hnames.
  have typed := quot_schema_typed wfΣ q m e hrq hrm hre k kn hsP hsu hsv names.
  apply eqb_eq in hrel. apply eqb_eq in hty.
  exists {| cst_type := quot_type q m e k; cst_body := None; cst_universes := univs;
            cst_relevance := rel; cst_quot := Some k ; cst_height := height; cst_abbrev := abbrev; cst_opaque := opaque  |}.
  split.
  - split.
    + split; [exact tt|]. exists (quot_sort q m e k). split; [exact typed|]. constructor; split; [exact I|exact hrel].
    + constructor. cbn. split; [reflexivity|]. split; [now apply PCUICEnvironment.quot_universesb_spec|].
      split; [|exact names]. unfold quot_schema. now rw hrq hrm hre.
  - unfold trans_constant_body, direct_constant_view. cbn. now rw hty.
Qed.

Lemma direct_constant_declaration_correct (eq_surface : quot_eq_surface Σ.1 Σ.1.(retroknowledge).(Retroknowledge.retro_eq)) kn raw :
  exists result, direct_constant_declaration declarations universes valid_sort valid_instance guard
      Σ.1.(retroknowledge) kn raw ↦ result /\
    match result with
    | None => True
    | Some s => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d *
        (trans_constant_body d = direct_constant_view declarations valid_instance raw) ∥
    end.
Proof.
  unfold direct_constant_declaration.
  destruct raw.(Ast.Env.cst_quot) as [k|] eqn:plain.
  { eexists. split; [apply hasdef_ret|].
    destruct (direct_quot_declaration _ _ _ _ _ _ _) as [s|] eqn:checked; [|exact I].
    exact (direct_quot_declaration_correct eq_surface kn k raw s checked plain). }
  destruct (direct_declaration_correct [] localenv_nil raw.(Ast.Env.cst_relevance)
    raw.(Ast.Env.cst_type) raw.(Ast.Env.cst_body)) as [result [computed sound]].
  exists result. split; [exact computed|]. destruct result as [s|]; [|exact I].
  destruct sound as [[A [b [[typed erasedA] erasedb]]]]. apply sq.
  exists {| cst_type := A; cst_body := b; cst_universes := raw.(Ast.Env.cst_universes);
    cst_relevance := raw.(Ast.Env.cst_relevance); cst_quot := None ; cst_height := raw.(Ast.Env.cst_height); cst_abbrev := raw.(Ast.Env.cst_abbrev); cst_opaque := raw.(Ast.Env.cst_opaque)  |}. split.
  - split; [|exact (box I)].
    destruct typed as [value [r [typeA [[equal rel]]]]]. cbn in equal, rel. subst r.
    split; [exact value|]. exists s. split; [exact typeA|]. constructor; split; [exact I|exact rel].
  - unfold trans_constant_body, direct_constant_view. rw erasedA erasedb. cbn. now rw plain.
Qed.
End Correctness.

(** A term typed at a parameter assumption has no root lift (TO_REVIEW.md,
    54): a lift has a sort for type, and the variable, a weak head normal
    form without a lift, is not chained to a sort. *)
Lemma surface_parameter_index {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) Γ t :
  option_map decl_body (nth_error Γ 1) = Some None -> Σ ⨾ Γ ⊢ t : tRel 1 -> not_up t.
Proof.
  intros assumption typed. destruct t; cbn; try exact I.
  2: { pose proof (whnfRel := TypingCertificates.dn_whnf_ne Σ Γ (tRel 1) (TypingCertificates.dn_whne_rel Σ Γ 1 assumption)).
       destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
         as (na & sA & sB & A & B & s1 & sT & sU & -> & hf & hT & hc & hws & hle & hU).
       pose proof (principal := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf hT hc (PCUICTyping.typing_tUpA_relevant typed) hws hle hU).
       pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ principal typed).
       match type of principal with typing _ _ _ ?X => assert (cls : type_class X = type_class (tRel 1)) end.
       { eapply chain_type_class; try eassumption. cbn [arity_up]. apply TypingCertificates.dn_whnf_prod. }
       discriminate cls. }
  pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed (up_typing_sort (Σ := Σ) typed)).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) typed) as [sT sorted].
  pose proof (whnfRel := TypingCertificates.dn_whnf_ne Σ Γ (tRel 1) (TypingCertificates.dn_whne_rel Σ Γ 1 assumption)).
  pose proof (PCUICRaiseJoin.chain_to_sort_head wfΣ hNorm hInj sorted whnfRel I ch) as cls.
  discriminate cls.
Qed.

(** The constructor clause of [inductive_surface] holds of a typed body. *)
Lemma on_ind_body_constructor_surface {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) kn m (wfAr : wf (arities_env Σ kn m))
    (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn m)) (hInj : DeepTypeCtorInjStatement (arities_env Σ kn m)) i b
    (typed : on_ind_body (lift_typing typing) Σ kn m i b) :
  forall c x d, List.In c b.(ind_ctors) -> c.(cstr_args) = [] -> c.(cstr_indices) = [x] ->
    b.(ind_indices) = [d] -> d.(decl_type) = tRel 1 ->
    option_map decl_body (nth_error m.(ind_params) 1) = Some None -> not_up x.
Proof.
  intros c x d hin args indices bindices dtype assumption.
  pose proof (ctors := typed.(onConstructors)). revert hin ctors. generalize (ind_cunivs typed) as us. generalize (ind_ctors b) as cs. intros cs us hin ctors.
  induction ctors as [|c' us cs us' oc ctors ih]; [destruct hin|].
  destruct hin as [<-|hin]; [|exact (ih hin)].
  pose proof (inst := oc.(on_cindices)). rw args indices bindices in inst.
  destruct d as [na body ty]. cbn in dtype. subst ty. cbn in inst.
  inversion inst as [|? ? ? ? ? ? typedx|? ? ? ? ? ? rest]; subst.
  - exact (surface_parameter_index _ wfAr hNorm hInj _ _ assumption (unlift_TermTyp typedx)).
  - cbn in rest. inversion rest.
Qed.

(** Total entry points erase their certificates, including the annotated
    context and environment witnesses. *)
Definition direct_declaration_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ relevance rawA rawb
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) :
    defined (direct_declaration declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) guard Γ relevance rawA rawb).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [[Δ [wfΔ erased]]]].
  subst Γ levels constraints retro.
  destruct (direct_declaration_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded Δ wfΔ relevance rawA rawb) as [result [[domain computed] sound]].
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  exact domain.
Qed.

Definition check_template_direct_declaration {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ relevance rawA rawb
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) : option sort :=
  value (direct_declaration declarations (template_environment_universes constraints retro (template_summary_of declarations))
    valid_sort (direct_instanceb levels constraints) guard Γ relevance rawA rawb)
    (direct_declaration_domain declarations levels constraints retro valid_sort guard Γ relevance rawA rawb certificate).

Definition direct_context_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ raw
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) :
    defined (direct_context declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) guard Γ raw).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [[Δ [wfΔ erased]]]].
  subst Γ levels constraints retro.
  destruct (direct_context_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded Δ wfΔ raw) as [result [[domain computed] sound]].
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  exact domain.
Qed.

Definition check_template_direct_context {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ raw
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) : option (list sort) :=
  value (direct_context declarations (template_environment_universes constraints retro (template_summary_of declarations))
    valid_sort (direct_instanceb levels constraints) guard Γ raw)
    (direct_context_domain declarations levels constraints retro valid_sort guard Γ raw certificate).
