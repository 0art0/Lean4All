(* Distributed under the terms of the MIT license. *)
(** * Direct checking of declaration types, contexts, and constants

    Runtime values contain Template syntax and inferred sorts only. Annotated
    declarations are existential witnesses inside the correctness proofs. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary
  PCUICWfUniverses PCUICQuotSchemaTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateSyntaxEquality TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckRecursive
  TemplateDirectCheckAcceptance TemplateDirectCheckCompleteness TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From MetaRocq.PCUIC.Conversion Require Import PCUICFixArgumentRelevance.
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
     Ast.Env.cst_quot := raw.(Ast.Env.cst_quot) |}.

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
  `{backend : template_split_backend declarations universes}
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
      | Some b => direct_bind (direct_check declarations universes Γ (infer b Γ) (view rawA))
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

Lemma trans_rel_inv t n : trans t = Ast.tRel n -> t = tRel n.
Proof.
  destruct t; cbn; try discriminate; try congruence.
  all: trans_head_inv.
Qed.

Lemma trans_sort_inv t s : trans t = Ast.tSort s -> t = tSort s.
Proof.
  destruct t; cbn; try discriminate; try congruence.
  all: trans_head_inv.
Qed.

Lemma mkApps_rel_inv t l n : Ast.mkApps t l = Ast.tRel n -> l = [] /\ t = Ast.tRel n.
Proof. destruct l; cbn; [now intros ->|]. destruct t; discriminate. Qed.

(** A constructor index below at least one parameter or field that reads
    [tRel 0] once open over the block's arity is the variable [tRel 0]: the
    arity is inserted below the parameters, and an occurrence of the block
    itself would read a variable at the parameters' depth. *)
Lemma abstract_trans_rel0_inv kn ninds k u t :
  0 < k -> abstract_inductive_block kn ninds k u (trans t) = Ast.tRel 0 -> t = tRel 0.
Proof.
  intros hk. destruct t; cbn; try discriminate.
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
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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
  - destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ _ _ typedA (correct rawb Γ wfΓ))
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

Lemma trans_decl_rel d n :
  eqb (trans_decl d).(TemplateBasicAst.decl_type) (Ast.tRel n) = true -> d.(decl_type) = tRel n.
Proof. unfold trans_decl; cbn. intros h. apply eqb_eq in h. now apply trans_rel_inv. Qed.

Lemma trans_decl_sort d s :
  eqb (trans_decl d).(TemplateBasicAst.decl_type) (Ast.tSort s) = true -> d.(decl_type) = tSort s.
Proof. unfold trans_decl; cbn. intros h. apply eqb_eq in h. now apply trans_sort_inv. Qed.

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

Lemma direct_eq_shape_sound name :
  direct_eq_shape declarations name = true -> quot_eq_shape Σ.1 name.
Proof.
  unfold direct_eq_shape, quot_eq_shape. destruct name as [e|]; [|discriminate].
  destruct (template_lookup declarations e) as [[rd|rm]|] eqn:look; try discriminate.
  intros h.
  destruct (translated.(direct_completed_reflection) _ _ look) as [d [found erased]].
  unfold lookup_env. rw found.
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
  split.
  { move: hctor. destruct pb.(ind_ctors) as [|c [|c' cs]] => //=.
    destruct c.(cstr_args) as [|a args] => //=.
    destruct c.(cstr_indices) as [|i [|i' idx]] => //=.
    intros hi; apply eqb_eq in hi. split; [reflexivity|].
    apply abstract_trans_rel0_inv in hi; [now rw hi|lia]. }
  unfold trans_local in h. rw -map_app in h. unfold app_context.
  destruct (pb.(ind_indices) ++ md.(ind_params)) as [|p0 [|p1 [|p2 [|p3 rest]]]];
    cbn [map] in h; try discriminate.
  move: h => /andP [h0 /andP [h1 /andP [h2 /andP [h3 /andP [h4 h5]]]]].
  cbn [map]. rw (direct_no_body_trans _ h0) (direct_no_body_trans _ h1) (direct_no_body_trans _ h2).
  now rw (trans_decl_rel _ _ h3) (trans_decl_rel _ _ h4) (trans_decl_sort _ _ h5).
Qed.

Lemma direct_quot_names_sound kn k :
  direct_quot_names declarations Σ.1.(retroknowledge) kn k = true -> quot_names_kinds Σ.1 kn k.
Proof.
  unfold direct_quot_names, quot_names_kinds. destruct k.
  - intros h. now apply eqb_eq in h.
  - move=> /andP [h1 h2]. apply eqb_eq in h1. split; [exact h1|now apply direct_quot_name_sound].
  - move=> /andP [/andP [h1 h2] h3]. split; [now apply direct_quot_name_sound|].
    split; [now apply direct_quot_name_sound|now apply direct_eq_shape_sound].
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

Lemma direct_quot_declaration_correct kn k raw s :
  direct_quot_declaration declarations valid_sort valid_instance Σ.1.(retroknowledge) kn k raw = Some s ->
  raw.(Ast.Env.cst_quot) = Some k ->
  ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d *
      (trans_constant_body d = direct_constant_view declarations valid_instance raw) ∥.
Proof.
  unfold direct_quot_declaration.
  destruct (Retroknowledge.retro_quot _) as [q|] eqn:hrq; [|discriminate].
  destruct (Retroknowledge.retro_quot_mk _) as [m|] eqn:hrm; [|discriminate].
  destruct (Retroknowledge.retro_eq _) as [e|] eqn:hre; [|discriminate].
  destruct (direct_quot_checks _ _ _ _ _ _ _ _ _ _) eqn:checks; [|discriminate].
  intros [= <-] plain.
  move: checks => /andP [hbody /andP [huniv /andP [hrel /andP [hsorts /andP [hnames hty]]]]].
  destruct raw as [ty body univs rel quot]; cbn in *. subst quot.
  destruct body as [b|]; [discriminate|].
  apply sq.
  try (revert computed; rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); intro computed).
  destruct (direct_quot_sorts_sound _ hsorts) as [hsP [hsu hsv]].
  have names := direct_quot_names_sound _ _ hnames.
  have typed := quot_schema_typed wfΣ q m e hrq hrm hre k kn hsP hsu hsv names.
  apply eqb_eq in hrel. apply eqb_eq in hty.
  exists {| cst_type := quot_type q m e k; cst_body := None; cst_universes := univs;
            cst_relevance := rel; cst_quot := Some k |}.
  split.
  - split.
    + split; [exact tt|]. exists (quot_sort q m e k). split; [exact typed|]. constructor; split; [exact I|exact hrel].
    + constructor. cbn. split; [reflexivity|]. split; [now apply PCUICEnvironment.quot_universesb_spec|].
      split; [|exact names]. unfold quot_schema. now rw hrq hrm hre.
  - unfold trans_constant_body, direct_constant_view. cbn. now rw hty.
Qed.

Lemma direct_constant_declaration_correct kn raw :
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
    exact (direct_quot_declaration_correct kn k raw s checked plain). }
  destruct (direct_declaration_correct [] localenv_nil raw.(Ast.Env.cst_relevance)
    raw.(Ast.Env.cst_type) raw.(Ast.Env.cst_body)) as [result [computed sound]].
  exists result. split; [exact computed|]. destruct result as [s|]; [|exact I].
  destruct sound as [[A [b [[typed erasedA] erasedb]]]]. apply sq.
  exists {| cst_type := A; cst_body := b; cst_universes := raw.(Ast.Env.cst_universes);
    cst_relevance := raw.(Ast.Env.cst_relevance); cst_quot := None |}. split.
  - split; [|exact (box I)].
    destruct typed as [value [r [typeA [[equal rel]]]]]. cbn in equal, rel. subst r.
    split; [exact value|]. exists s. split; [exact typeA|]. constructor; split; [exact I|exact rel].
  - unfold trans_constant_body, direct_constant_view. rw erasedA erasedb. cbn. now rw plain.
Qed.
End Correctness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance declaration_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
Local Instance declaration_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).

Lemma direct_declaration_complete Γ relevance A b s
    (typed : lift_typing typing Σ Γ (Judge b A (Some s) (Some relevance))) :
  exists r, direct_declaration declarations universes valid_sort valid_instance guard
    (trans_local Γ) relevance (trans A) (option_map trans b) ↦ Some r /\ compare_sort Σ Conv s r.
Proof.
  destruct typed as [typedb [sa [typedA [[equal rel]]]]]. cbn in equal, rel. subst sa.
  pose proof (readyA := template_direct_infer_terms_complete settings typedA).
  destruct (direct_sort_accepts settings.(direct_complete_environment) settings.(direct_complete_injectivity) (direct_complete_heads settings)
    settings.(direct_complete_normalization) settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ typedA readyA.2) as [r [sorted [typeAr same]]].
  exists r. split; [|exact same]. unfold direct_declaration.
  eapply direct_bind_some; [exact sorted|].
  rw -(PCUICConversionBoundary.compare_sort_relevance same) rel eqb_refl.
  destruct b as [b|]; [|apply hasdef_ret]. cbn [option_map]. rw readyA.1.
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_check_accepts settings.(direct_complete_environment) settings.(direct_complete_injectivity) (direct_complete_heads settings)
    settings.(direct_complete_normalization) settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ _ typedb typedA (template_direct_infer_terms_complete settings typedb).2).
Qed.

Lemma direct_context_complete Γ Δ (typed : wf_local Σ (Γ ,,, Δ)) :
  direct_context_view declarations valid_instance (trans_local Δ) = trans_local Δ /\
  exists ss, direct_context declarations universes valid_sort valid_instance guard
    (trans_local Γ) (trans_local Δ) ↦ Some ss.
Proof.
  induction Δ as [|[na b A s] Δ ih].
  - split; [reflexivity|exists []; apply hasdef_ret].
  - destruct (All_local_env_tip typed) as [tail decl].
    destruct (ih tail) as [erased [ss computed]].
    destruct (direct_declaration_complete _ _ _ _ _ decl) as [r [checked same]].
    pose proof decl as decl0. destruct decl0 as [typedb [sa [typedA [[equal rel]]]]].
    cbn in equal, rel. subst sa.
    pose proof (viewA := direct_cast_view_typed_erasure settings typedA).
    assert (viewb : option_map (direct_cast_view declarations valid_instance) (option_map trans b) = option_map trans b).
    { destruct b as [b|]; [|reflexivity]. cbn [option_map].
      now rw (direct_cast_view_typed_erasure settings typedb). }
    split.
    + change (TemplateBasicAst.map_decl (direct_cast_view declarations valid_instance)
        (trans_decl {| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |}) ::
        direct_context_view declarations valid_instance (trans_local Δ) =
        trans_decl {| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |} :: trans_local Δ).
      rw erased. unfold TemplateBasicAst.map_decl, trans_decl. cbn. now rw viewA viewb.
    + exists (r :: ss). cbn [trans_local map direct_context].
      eapply direct_bind_some; [exact computed|]. rw erased -map_app.
      eapply direct_bind_some; [exact checked|apply hasdef_ret].
Qed.

(** Completeness of the quotient checks: each clause of [on_quot_decl] makes
    its boolean true, the Template declarations being the translation of the
    PCUIC ones ([forward]). *)
Definition direct_forward_translation :=
  forall kn d, lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d ->
    exists raw, trans_global_decl kn d = Some raw /\ template_lookup declarations kn = Some raw.

Lemma direct_quot_name_complete (forward : direct_forward_translation) name k :
  quot_name_kind Σ.1 name k -> direct_quot_name declarations name k = true.
Proof.
  unfold quot_name_kind, direct_quot_name. destruct name as [c|]; [|intros []].
  destruct (lookup_env Σ.1 c) as [[cd|md]|] eqn:look; [|intros []|intros []].
  intros h. destruct (forward _ _ look) as [raw [erased found]].
  cbn in erased. injection erased as <-. rw found. cbn [Ast.Env.cst_quot trans_constant_body].
  rw h. apply eqb_refl.
Qed.

Lemma direct_eq_shape_complete (forward : direct_forward_translation) name :
  quot_eq_shape Σ.1 name -> direct_eq_shape declarations name = true.
Proof.
  unfold quot_eq_shape, direct_eq_shape. destruct name as [e|]; [|intros []].
  destruct (lookup_env Σ.1 e) as [[cd|md]|] eqn:look; [intros []| |intros []].
  intros [huniv [hnpars h]]. destruct (forward _ _ look) as [raw [erased found]].
  cbn in erased. unfold trans_minductive_body, trans_one_ind_body in erased.
  destruct md.(ind_bodies) as [|pb [|pb' rest]] eqn:hbodies; try (exact (False_ind _ h)).
  destruct h as [hsort [hctors [hdecls htypes]]].
  cbn in erased. destruct pb.(ind_kelim) as [kelim|]; cbn in erased; [|discriminate].
  injection erased as <-. rw found.
  cbn [Ast.Env.ind_universes Ast.Env.ind_npars Ast.Env.ind_bodies Ast.Env.ind_sort
    Ast.Env.ind_ctors Ast.Env.ind_indices Ast.Env.ind_params].
  have hpars : 0 < #|md.(ind_params)| := quot_eq_params_nonempty settings.(direct_complete_environment) e md look hnpars.
  rw (proj2 (PCUICEnvironment.quot_universesb_spec _ _) huniv) hnpars hsort eqb_refl.
  have hc : forall u, match map (trans_constructor_body e 1 #|md.(ind_params)| u) pb.(ind_ctors) with
    | [c] =>
      match c.(Ast.Env.cstr_args), c.(Ast.Env.cstr_indices) with
      | [], [i] => eqb i (Ast.tRel 0)
      | _, _ => false
      end
    | _ => false
    end = true.
  { intros u. move: hctors. destruct pb.(ind_ctors) as [|c [|c' cs]] => //.
    intros [hargs hidx]. cbn. rw hargs hidx. cbn.
    move: hpars. case: #|md.(ind_params)| => [|n] hp; [lia|cbn; apply eqb_refl]. }
  rw hc.
  unfold app_context in hdecls, htypes. unfold trans_local. rw -map_app.
  destruct (pb.(ind_indices) ++ md.(ind_params)) as [|p0 [|p1 [|p2 [|p3 rest]]]];
    cbn [map] in hdecls, htypes |- *; try discriminate.
  injection hdecls as hb0 hb1 hb2. injection htypes as ht0 ht1 ht2.
  cbn [TemplateBasicAst.decl_body TemplateBasicAst.decl_type trans_decl].
  rw hb0 hb1 hb2 ht0 ht1 ht2. cbn [option_map direct_no_body trans]. now rw !eqb_refl.
Qed.

Lemma direct_quot_names_complete (forward : direct_forward_translation) kn k :
  quot_names_kinds Σ.1 kn k -> direct_quot_names declarations Σ.1.(retroknowledge) kn k = true.
Proof.
  unfold quot_names_kinds, direct_quot_names. destruct k.
  - intros h. rw h. apply eqb_refl.
  - intros [h1 h2]. rw h1 (direct_quot_name_complete forward _ _ h2). now rw eqb_refl.
  - intros [h1 [h2 h3]].
    now rw (direct_quot_name_complete forward _ _ h1) (direct_quot_name_complete forward _ _ h2)
      (direct_eq_shape_complete forward _ h3).
  - intros [h1 h2].
    now rw (direct_quot_name_complete forward _ _ h1) (direct_quot_name_complete forward _ _ h2).
Qed.

Lemma direct_quot_sorts_complete k :
  wf_sort Σ sSProp -> wf_sort Σ (sType lu) -> (k = QuotLift -> wf_sort Σ (sType lv)) ->
  direct_quot_sorts valid_sort k = true.
Proof.
  intros h1 h2 h3. unfold direct_quot_sorts.
  rw (proj2 (settings.(direct_complete_sorts) _) h1) (proj2 (settings.(direct_complete_sorts) _) h2).
  destruct k; try reflexivity. now rw (proj2 (settings.(direct_complete_sorts) _) (h3 eq_refl)).
Qed.

Lemma direct_constant_declaration_complete (forward : direct_forward_translation) kn d
    (typed : on_constant_decl (lift_typing typing) Σ kn d) :
  direct_constant_view declarations valid_instance (trans_constant_body d) = trans_constant_body d /\
  exists s, direct_constant_declaration declarations universes valid_sort valid_instance guard
    Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some s.
Proof.
  destruct typed as [[body [s [sorted [[unused rel]]]]] [quot]].
  destruct d as [ty bd univs rl qt]. cbn in body, sorted, rel, quot.
  unfold direct_constant_declaration. cbn [Ast.Env.cst_quot trans_constant_body].
  split.
  { unfold direct_constant_view, trans_constant_body. cbn.
    rw (direct_cast_view_typed_erasure settings sorted).
    destruct bd as [b|]; [|reflexivity]. cbn [option_map].
    now rw (direct_cast_view_typed_erasure settings body). }
  destruct qt as [k|]; cbn [cst_quot].
  - destruct quot as [hbody [huniv [hschema hnames]]]. cbn in hbody. subst bd.
    unfold quot_schema in hschema.
    destruct (Retroknowledge.retro_quot _) as [q|] eqn:hrq; [|discriminate].
    destruct (Retroknowledge.retro_quot_mk _) as [m|] eqn:hrm; [|discriminate].
    destruct (Retroknowledge.retro_eq _) as [e|] eqn:hre; [|discriminate].
    injection hschema as hschema. subst ty.
    exists (quot_sort q m e k). unfold direct_quot_declaration. rw hrq hrm hre.
    have checks : direct_quot_checks declarations valid_sort valid_instance Σ.1.(retroknowledge) kn k q m e
      (trans_constant_body {| cst_type := quot_type q m e k; cst_body := None; cst_universes := univs;
        cst_relevance := rl; cst_quot := Some k |}) = true.
    { unfold direct_quot_checks, trans_constant_body.
      cbn [Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_universes Ast.Env.cst_relevance option_map direct_no_body].
      have wfΣ := settings.(direct_complete_environment).
      destruct (proj1 (andb_true_iff _ _) (typing_wf_universes wfΣ sorted)) as [wfu _].
      destruct (quot_schema_wf_sorts _ _ _ _ wfu) as [hsP [hsu hsv]].
      have typedQ := quot_schema_typed wfΣ q m e hrq hrm hre k kn hsP hsu hsv hnames.
      have hrel := sort_relevance_unique wfΣ settings.(direct_complete_injectivity) settings.(direct_complete_normalization) sorted typedQ.
      rw (proj2 (PCUICEnvironment.quot_universesb_spec _ _) huniv).
      rw -hrel rel eqb_refl.
      rw (direct_quot_sorts_complete _ hsP hsu hsv) (direct_quot_names_complete forward _ _ hnames).
      now rw (direct_cast_view_typed_erasure settings sorted) eqb_refl. }
    lazymatch goal with
    | |- context [direct_quot_checks ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j] =>
      have -> : direct_quot_checks a b c d e f g h i j = true by exact checks
    end.
    apply hasdef_ret.
  - destruct (direct_declaration_complete [] rl ty bd s (body, (s; (sorted, (box (conj eq_refl rel))))))
      as [r [checked same]].
    exists r. exact checked.
Qed.
End Completeness.

(** Total entry points erase their certificates, including the annotated
    context and environment witnesses. *)
Definition direct_declaration_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ relevance rawA rawb
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) :
    defined (direct_declaration declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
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
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
  exact domain.
Qed.

Definition check_template_direct_declaration {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ relevance rawA rawb
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) : option sort :=
  value (direct_declaration declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
    valid_sort (direct_instanceb levels constraints) guard Γ relevance rawA rawb)
    (direct_declaration_domain declarations levels constraints retro valid_sort guard Γ relevance rawA rawb certificate).

Definition direct_context_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ raw
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) :
    defined (direct_context declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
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
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
  exact domain.
Qed.

Definition check_template_direct_context {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard Γ raw
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) : option (list sort) :=
  value (direct_context declarations (template_environment_universes constraints retro (template_quot_names_of declarations))
    valid_sort (direct_instanceb levels constraints) guard Γ raw)
    (direct_context_domain declarations levels constraints retro valid_sort guard Γ raw certificate).
