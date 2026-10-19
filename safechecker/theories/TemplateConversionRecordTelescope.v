(* Distributed under the terms of the MIT license. *)
(** Record eta as a walk of the constructor's telescope: the Template walk
    over the parameters and the two sides' projections decides the
    conversion of the two record values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary
  PCUICCtxInst PCUICGlobalEnv PCUICAnnotatedProjection.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionEnvironment TemplateConversionProjection
  TemplateConversionBlock TemplateConversionCase TemplateConversionCaseTelescope
  PCUICConversionCongruence.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_translated_npars kn md raw
 (translated : trans_minductive_body kn md = Some raw) : raw.(Ast.Env.ind_npars) = md.(ind_npars).
Proof.
 unfold trans_minductive_body in translated. destruct (map_option_out _) as [bodies|]; [|discriminate].
 injection translated as <-. reflexivity.
Qed.

Lemma template_assumptions_map_terms (f : nat -> Ast.term -> Ast.term) ctx start :
 template_assumptions (mapi_rec (fun k d => TemplateBasicAst.map_decl (f k) d) ctx start) =
 template_assumptions ctx.
Proof.
 induction ctx as [|[na [b|] A] ctx ih] in start |- *;
   cbn [mapi_rec TemplateBasicAst.map_decl template_assumptions]; now rw ?ih.
Qed.

Lemma template_translated_eta_record kn ninds npars inst id rawid
 (translated : trans_one_ind_body kn ninds npars inst id = Some rawid) :
 template_eta_record rawid = eta_record id.
Proof.
 unfold trans_one_ind_body in translated.
 destruct id.(ind_kelim); [|discriminate]. injection translated as <-.
 unfold template_eta_record, eta_record.
 cbn. destruct id.(ind_ctors) as [|cd [|cd' ctors]]; try reflexivity.
 destruct id.(ind_indices) as [|d indices]; [|reflexivity].
 change (Nat.eqb #|map trans_projection_body id.(ind_projs)|
   (template_assumptions (abstract_block_context kn ninds npars inst (trans_local cd.(cstr_args)))) =
   Nat.eqb #|id.(ind_projs)| (context_assumptions cd.(cstr_args))).
 rw length_map.
 unfold abstract_block_context, mapi.
 rw template_assumptions_map_terms trans_context_assumptions. reflexivity.
Qed.

Lemma template_constructor_telescope_trans {cf : checker_flags} {Σ : global_env_ext} ind md cd rawmd inst
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
 template_constructor_telescope ind inst rawmd
   (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
 trans_local (List.rev (cstr_telescope ind md cd inst)).
Proof.
 unfold template_constructor_telescope.
 pose proof (parameters := template_translated_parameters _ _ _ block).
 assert (count : List.length rawmd.(Ast.Env.ind_params) = #|md.(ind_params)|).
 { now rw parameters trans_local_length. }
 rw count (template_constructor_fields_restored ind inst md rawmd cd block consistent).
 rw parameters -trans_local_subst_instance.
 unfold cstr_telescope, app_context, trans_local. now rw map_rev map_app.
Qed.

Lemma template_record_projections_trans ind md id rawmd rawid inst args x kn count npars instance
 (block : trans_minductive_body kn md = Some rawmd)
 (body : trans_one_ind_body kn count npars instance id = Some rawid) :
 map trans (PCUICCumulativitySpec.record_projections ind md id inst args x) =
 template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) (trans x).
Proof.
 unfold record_projections, template_record_projections.
 rw (template_translated_npars _ _ _ block) (template_translated_projections _ _ _ _ _ _ body).
 rw map_mapi mapi_map. apply mapi_ext. reflexivity.
Qed.

Section RecordWalk.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Context {Γ ind md id cd inst args t u rawmd rawid}
 (declared : declared_constructor Σ (ind, 0) md id cd) (record : eta_record id = true)
 (left : typing Σ Γ t (tInd ind inst args)) (right : typing Σ Γ u (tInd ind inst args))
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid).

Local Abbreviation walk x y :=
 (template_compare_telescope (compare (trans_local Γ)) []
   (template_constructor_telescope ind inst rawmd
     (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd))
   (map trans args ++ template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) x)
   (map trans args ++ template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) y)).

Lemma template_record_walk_trans :
 walk (trans t) (trans u) =
 template_compare_telescope (compare (trans_local Γ)) [] (trans_local (List.rev (cstr_telescope ind md cd inst)))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)).
Proof.
 rw (template_constructor_telescope_trans (Σ := Σ) ind md cd rawmd inst block
   (annotated_scrutinee_instance (proj1 declared) left)).
 rw !map_app !(template_record_projections_trans ind md id rawmd rawid inst args _ _ _ _ _ block body).
 reflexivity.
Qed.

Theorem template_record_walk_sound
 (terms : forall Γ A s r t u,
   typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
   compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥)
 (computed : walk (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args) ∥.
Proof.
 rw template_record_walk_trans in computed.
 apply (record_eta_conversion_walk (sq wfΣ) declared record (sq left) (sq right)).
 exact (template_compare_telescope_sound wfΣ compare terms Γ _ _ _
   (record_eta_telescope_wf (sq wfΣ) declared (sq left))
   (record_eta_walk (sq wfΣ) declared record (sq left))
   (record_eta_walk (sq wfΣ) declared record (sq right)) computed).
Qed.

Theorem template_record_walk_complete answer
 (complete : forall Γ A s r t u answer,
   typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true)
 (converted : cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args))
 (computed : walk (trans t) (trans u) = Some answer) : answer = true.
Proof.
 rw template_record_walk_trans in computed.
 destruct (record_eta_conversion_walk_inverse (sq wfΣ) declared record (sq left) (sq right) (sq converted))
   as [related].
 exact (template_compare_telescope_complete wfΣ compare complete Γ _ _ _ answer
   (record_eta_telescope_wf (sq wfΣ) declared (sq left))
   (cumul_ctx_inst_impl related (fun _ _ _ d => d.1)) computed).
Qed.
End RecordWalk.
