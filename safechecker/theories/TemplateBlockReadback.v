(* Distributed under the terms of the MIT license. *)
(** Naming the recursive references introduced by declaration erasure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateBidirectional
  TemplateEnvWalk TemplateConstructorReadback PCUICConstructorType.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma name_inductive_block_mkApps kn ninds k u f args :
  name_inductive_block kn ninds k u (Ast.mkApps f args) =
  Ast.mkApps (name_inductive_block kn ninds k u f)
    (map (name_inductive_block kn ninds k u) args).
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn; try reflexivity.
  rw map_app -AstUtils.mkApps_app. reflexivity.
Qed.

Lemma name_abstract_rel kn ninds k u i :
  name_inductive_block kn ninds k u
    (abstract_inductive_block kn ninds k u (Ast.tRel i)) = Ast.tRel i.
Proof.
  cbn. destruct (Nat.leb k i) eqn:bound.
  - apply Nat.leb_le in bound.
    rw (proj2 (Nat.ltb_ge (ninds + i) k) ltac:(lia)).
    rw (proj2 (Nat.ltb_ge (ninds + i) (k + ninds)) ltac:(lia)). f_equal. lia.
  - apply Nat.leb_gt in bound.
    rw (proj2 (Nat.ltb_lt i k) bound). reflexivity.
Qed.

Lemma name_abstract_ind kn ninds k u ind ui :
  name_inductive_block kn ninds k u
    (abstract_inductive_block kn ninds k u (Ast.tInd ind ui)) = Ast.tInd ind ui.
Proof.
  cbn. destruct (eqb (inductive_mind ind) kn && Nat.ltb (inductive_ind ind) ninds && eqb ui u)
    eqn:abstracted; [|reflexivity].
  apply andb_true_iff in abstracted as [matched instance].
  apply andb_true_iff in matched as [name index].
  apply ReflectEq.eqb_eq in name. apply Nat.ltb_lt in index.
  apply ReflectEq.eqb_eq in instance.
  subst ui. destruct ind as [mind i]. cbn in *. subst mind.
  rw (proj2 (Nat.ltb_ge (k + (ninds - S i)) k) ltac:(lia)).
  rw (proj2 (Nat.ltb_lt (k + (ninds - S i)) (k + ninds)) ltac:(lia)). cbn.
  f_equal. f_equal. lia.
Qed.

Definition block_term_readback kn ninds u (t : P.term) : Prop :=
  forall k, name_inductive_block kn ninds k u
    (abstract_inductive_block kn ninds k u (trans t)) = trans t.

Lemma block_terms_readback kn ninds u args
    (children : All (block_term_readback kn ninds u) args) k :
  map (name_inductive_block kn ninds k u)
    (map (abstract_inductive_block kn ninds k u) (map trans args)) = map trans args.
Proof.
  rw !map_map. apply All_map_eq. eapply All_impl; [exact children|].
  intros t ht. exact (ht k).
Qed.

Lemma abstract_inductive_block_mkApps kn ninds k u f args :
  abstract_inductive_block kn ninds k u (Ast.mkApps f args) =
  Ast.mkApps (abstract_inductive_block kn ninds k u f)
    (map (abstract_inductive_block kn ninds k u) args).
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn; try reflexivity.
  rw map_app -AstUtils.mkApps_app. reflexivity.
Qed.

Theorem name_abstract_trans kn ninds u t : block_term_readback kn ninds u t.
Proof.
  revert t. apply PCUICInduction.term_forall_list_ind.
  - intros i k. apply name_abstract_rel.
  - intros i k. reflexivity.
  - intros n args children k. cbn.
    f_equal. exact (block_terms_readback kn ninds u args children k).
  - intros s k. reflexivity.
  - intros na sA sB A hA B hB k. cbn. rw hA hB. reflexivity.
  - intros na sA sB A hA B hB b hb k. cbn. rw hA hb. reflexivity.
  - intros na sd b hb A hA t ht T hT k. cbn. rw hb hA ht. reflexivity.
  - intros na sA sB A hA B hB f a hf ha k.
    cbn -[Ast.mkApps]. rw abstract_inductive_block_mkApps name_inductive_block_mkApps.
    cbn. rw hf ha. reflexivity.
  - intros c ui k. reflexivity.
  - intros ind ui args children k.
    cbn -[Ast.mkApps]. rw abstract_inductive_block_mkApps name_inductive_block_mkApps.
    rw name_abstract_ind (block_terms_readback kn ninds u args children k). reflexivity.
  - intros ind i ui args children k.
    cbn -[Ast.mkApps]. rw abstract_inductive_block_mkApps name_inductive_block_mkApps.
    rw (block_terms_readback kn ninds u args children k). reflexivity.
  - intros ci p hp c hc branches hbranches k.
    destruct hp as [params [indices [context ret]]].
    cbn -[Ast.mkApps]. rw !length_map hc ret.
    rw (block_terms_readback kn ninds u _ params k).
    rw (block_terms_readback kn ninds u _ indices k).
    f_equal. rw !map_map. apply All_map_eq.
    eapply All_impl; [exact hbranches|].
    intros b [_ body]. cbn. rw !length_map body. reflexivity.
  - intros pr ui pars sp c children hc k. cbn. rw hc. reflexivity.
  - intros defs i children k. cbn -[Ast.mkApps]. rw !length_map.
    f_equal. rw !map_map. apply All_map_eq.
    eapply All_impl; [exact children|].
    intros d [ty body]. destruct d as [na T b r sd]. unfold TemplateBasicAst.map_def. cbn in ty, body |- *. rw ty body. reflexivity.
  - intros defs i children k. cbn -[Ast.mkApps]. rw !length_map.
    f_equal. rw !map_map. apply All_map_eq.
    eapply All_impl; [exact children|].
    intros d [ty body]. destruct d as [na T b r sd]. unfold TemplateBasicAst.map_def. cbn in ty, body |- *. rw ty body. reflexivity.
  - intros [tag value] children k. destruct value; cbn in children |- *; try reflexivity.
    destruct a as [ui ty default elems]. cbn in children |- *.
    destruct children as [ht [hd he]]. rw hd ht.
    f_equal. exact (block_terms_readback kn ninds u elems he k).
Qed.

Lemma name_abstract_trans_decl kn ninds k u d :
  TemplateBasicAst.map_decl (name_inductive_block kn ninds k u)
    (TemplateBasicAst.map_decl (abstract_inductive_block kn ninds k u) (trans_decl d)) =
  trans_decl d.
Proof.
  destruct d as [na [b|] T sd]; unfold TemplateBasicAst.map_decl, trans_decl; cbn;
    rw (name_abstract_trans kn ninds u T k);
    try rw (name_abstract_trans kn ninds u b k); reflexivity.
Qed.

Theorem name_abstract_trans_context kn ninds base u Γ :
  name_block_context kn ninds base u
    (abstract_block_context kn ninds base u (trans_local Γ)) = trans_local Γ.
Proof.
  unfold name_block_context, abstract_block_context.
  rw mapi_length mapi_mapi. unfold trans_local. rw mapi_map.
  transitivity (mapi (fun _ d => trans_decl d) Γ).
  - apply mapi_ext. intros i d. apply name_abstract_trans_decl.
  - apply mapi_cst_map.
Qed.

(** These are the three named inputs used by constructor recovery. *)
Theorem translated_constructor_naming kn ninds npars u cd :
  name_block_context kn ninds npars u
    (trans_constructor_body kn ninds npars u cd).(Ast.Env.cstr_args) = trans_local cd.(PE.cstr_args) /\
  map (name_inductive_block kn ninds
    (npars + #|(trans_constructor_body kn ninds npars u cd).(Ast.Env.cstr_args)|) u)
    (trans_constructor_body kn ninds npars u cd).(Ast.Env.cstr_indices) = map trans cd.(PE.cstr_indices) /\
  name_inductive_block kn ninds 0 u
    (trans_constructor_body kn ninds npars u cd).(Ast.Env.cstr_type) = trans cd.(PE.cstr_type).
Proof.
  split; [apply name_abstract_trans_context|]. split.
  - unfold trans_constructor_body. cbn. unfold abstract_block_context.
    rw mapi_length trans_local_length map_map. apply All_map_eq.
    induction cd.(PE.cstr_indices) as [|t args ih]; [constructor|].
    constructor; [exact (name_abstract_trans kn ninds u t _)|exact ih].
  - apply name_abstract_trans.
Qed.

Lemma template_env_context_adaptation_refl Γ :
  context_adaptation template_adaptation Γ Γ.
Proof.
  induction Γ as [|[na [b|] T] Γ ih]; [constructor| |].
  all: constructor; [|exact ih].
  all: unfold decl_adaptation, option_adaptation; cbn;
    repeat split; try reflexivity; apply adapt_refl.
Qed.

Corollary translated_constructor_readback kn ninds params u cd :
  constructor_readback kn ninds params u
    (trans_constructor_body kn ninds #|params| u cd) cd.
Proof.
  destruct (translated_constructor_naming kn ninds #|params| u cd)
    as [arguments [indices ty]].
  unfold constructor_readback. rw arguments indices ty.
  split; [reflexivity|]. split; [reflexivity|].
  split; [apply template_env_context_adaptation_refl|].
  split; [|apply adapt_refl].
  clear arguments indices ty.
  induction cd.(PE.cstr_indices) as [|t args ih]; [constructor|].
  constructor; [apply adapt_refl|exact ih].
Qed.

Corollary translated_constructor_type_shape kn ninds i params u cd s
    (canonical : cd.(PE.cstr_type) = cstr_canonical u kn i params
      cd.(PE.cstr_args) cd.(PE.cstr_indices) s) :
  let raw := trans_constructor_body kn ninds #|params| u cd in
  name_inductive_block kn ninds 0 u raw.(Ast.Env.cstr_type) =
  template_constructor_type kn i u (trans_local params)
    (name_block_context kn ninds #|params| u raw.(Ast.Env.cstr_args))
    (map (name_inductive_block kn ninds (#|params| + #|raw.(Ast.Env.cstr_args)|) u)
      raw.(Ast.Env.cstr_indices)).
Proof.
  intro raw.
  destruct (translated_constructor_naming kn ninds #|params| u cd)
    as [arguments [indices ty]].
  rw arguments indices ty canonical.
  symmetry. exact (template_constructor_type_trans kn i u _ _ _ s).
Qed.
