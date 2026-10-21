(* Distributed under the terms of the MIT license. *)
(** * Template case metadata checks *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCases PCUICInstDef.
From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma direct_relevance_eqb (a b : aname) :
  eqb a.(binder_relevance) b.(binder_relevance) = eqb_binder_annot a b.
Proof. destruct a as [a [|]], b as [b [|]]; reflexivity. Qed.

Definition direct_case_names (names : list aname) (Γ : Ast.Env.context) :=
  forallb2 (fun na d => eqb na.(binder_relevance) d.(TemplateBasicAst.decl_name).(binder_relevance)) names Γ.

Lemma direct_case_names_certificate names Γ :
  direct_case_names names (trans_local Γ) = true ->
  eq_context_upto_names (map2 set_binder_name names Γ) Γ *
  (forget_types (map2 set_binder_name names Γ) = names).
Proof.
  induction Γ as [|[na body A s] Γ ih] in names |- *; destruct names as [|name names];
    cbn [direct_case_names trans_local map trans_decl map2 forallb2]; try discriminate.
  - intros _. split; reflexivity.
  - intro checked.
    pose proof (one := andb_prop _ _ checked).
    pose proof (relevance := (proj1 one)). apply eqb_eq in relevance.
    destruct (ih names (proj2 one)) as [cache erased]. split.
    + constructor; [destruct body; constructor; exact relevance|exact cache].
    + change (name :: forget_types (map2 set_binder_name names Γ) = name :: names).
      now rw erased.
Qed.

Definition direct_case_shape ci (md : Ast.Env.mutual_inductive_body)
    (id : Ast.Env.one_inductive_body) (p : Ast.predicate Ast.term) s : bool :=
  (md.(Ast.Env.ind_npars) =? ci.(ci_npar)) &&
  (List.length p.(Ast.pparams) =? md.(Ast.Env.ind_npars)) &&
  direct_case_names p.(Ast.pcontext)
    (Ast.Env.vass (mkBindAnn nAnon id.(Ast.Env.ind_relevance)) (Ast.tSort s) :: id.(Ast.Env.ind_indices)) &&
  is_allowed_elimination id.(Ast.Env.ind_kelim) s &&
  eqb (relevance_of_sort s) ci.(ci_relevance) &&
  (match md.(Ast.Env.ind_finite) with CoFinite => false | _ => true end) &&
  negb (template_eta_record id).

Lemma direct_case_names_trans names Γ :
  direct_case_names names (trans_local Γ) =
    forallb2 eqb_binder_annot names (forget_types Γ).
Proof.
  induction Γ as [|[na body A s] Γ ih] in names |- *;
    destruct names; cbn [direct_case_names trans_local map forget_types forallb2]; auto.
  cbn [trans_decl TemplateBasicAst.decl_name decl_name eqb_binder_annot].
  unfold direct_case_names, trans_local, forget_types in ih. rw ih direct_relevance_eqb. reflexivity.
Qed.

Lemma direct_predicate_names_certificate ind md id raw names s kn n npars inst
    (translated : trans_one_ind_body kn n npars inst id = Some raw)
    (checked : direct_case_names names
      (Ast.Env.vass (mkBindAnn nAnon raw.(Ast.Env.ind_relevance)) (Ast.tSort s) :: raw.(Ast.Env.ind_indices)) = true) :
  eq_context_upto_names (map2 set_binder_name names (ind_predicate_context ind md id))
    (ind_predicate_context ind md id) *
  (forget_types (map2 set_binder_name names (ind_predicate_context ind md id)) = names).
Proof.
  apply direct_case_names_certificate. rw direct_case_names_trans.
  rw /ind_predicate_context /forget_types /=.
  change (forallb2 eqb_binder_annot names
    (mkBindAnn (nNamed id.(ind_name)) id.(ind_relevance) ::
      forget_types (expand_lets_ctx md.(ind_params) id.(ind_indices))) = true).
  rw observer_expand_lets_context_names.
  rw (template_translated_indices _ _ _ _ _ _ translated)
    (template_translated_relevance _ _ _ _ _ _ translated) in checked.
  destruct names as [|na names]; [discriminate|].
  cbn [direct_case_names forallb2 Ast.Env.vass TemplateBasicAst.decl_name] in checked.
  change ((binder_relevance na == id.(ind_relevance)) &&
    direct_case_names names (trans_local id.(ind_indices)) = true) in checked.
  rw direct_case_names_trans in checked.
  cbn [forallb2]. rw -direct_relevance_eqb. exact checked.
Qed.

Lemma direct_case_names_relation names Γ :
  direct_case_names names (trans_local Γ) = true ->
  Forall2 (fun na d => eq_binder_annot na d.(decl_name)) names Γ.
Proof.
  induction Γ as [|[na body A s] Γ ih] in names |- *; destruct names;
    cbn [direct_case_names trans_local map forallb2]; try discriminate.
  - constructor.
  - intro checked. pose proof (both := andb_prop _ _ checked).
    constructor; [apply eqb_eq; exact (proj1 both)|exact (ih _ (proj2 both))].
Qed.

Lemma direct_translated_finite kn md raw :
  trans_minductive_body kn md = Some raw -> raw.(Ast.Env.ind_finite) = md.(ind_finite).
Proof.
  unfold trans_minductive_body. destruct (map_option_out _); [|discriminate].
  intro translated. inversion translated. reflexivity.
Qed.

From MetaRocq.SafeChecker Require Import TemplateBidirectional.

Lemma direct_case_shape_sound {cf : checker_flags} {Σ : global_env_ext}
    ci md id rawmd rawid p
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) :
  direct_case_shape ci rawmd rawid (template_erased_predicate p) p.(psort) = true ->
  case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices).
Proof.
  unfold direct_case_shape. move/andP=> [remaining eta].
  move/andP: remaining=> [remaining finite].
  move/andP: remaining=> [remaining relevance].
  move/andP: remaining=> [remaining elimination].
  move/andP: remaining=> [remaining names].
  move/andP: remaining=> [npars count].
  rw (template_translated_npars _ _ _ block) in npars, count.
  apply Nat.eqb_eq in npars, count.
  cbn [template_erased_predicate Ast.pparams] in count. rw length_map in count.
  rw (template_translated_indices _ _ _ _ _ _ body)
    (template_translated_relevance _ _ _ _ _ _ body) in names.
  cbn [template_erased_predicate Ast.pcontext] in names.
  assert (predicate_shape : wf_predicate md id p).
  { split; [exact count|].
    change (direct_case_names (forget_types p.(pcontext))
      (trans_local (vass (mkBindAnn nAnon id.(ind_relevance)) p.(psort) (tSort p.(psort)) :: id.(ind_indices))) = true) in names.
    apply direct_case_names_relation in names.
    inversion names; subst. constructor; assumption. }
  rw (direct_translated_finite _ _ _ block) in finite.
  assert (finite' : isCoFinite md.(ind_finite) = false).
  { destruct md.(ind_finite); cbn in *; congruence. }
  rw (template_translated_eta_record _ _ _ _ _ _ body) in eta.
  apply negb_true_iff in eta. apply eqb_eq in relevance.
  constructor; try assumption; try reflexivity.
  unfold is_allowed_ind_elimination.
  now rw (template_translated_elimination _ _ _ _ _ _ body).
Qed.

Lemma direct_case_names_map_terms names f ctx start :
  direct_case_names names (mapi_rec (fun k d => TemplateBasicAst.map_decl (f k) d) ctx start) =
  direct_case_names names ctx.
Proof.
  induction ctx as [|[na body A] ctx ih] in names, start |- *; destruct names;
    cbn [mapi_rec direct_case_names forallb2 TemplateBasicAst.map_decl TemplateBasicAst.decl_name]; auto.
  unfold direct_case_names in ih. now rw ih.
Qed.

Lemma direct_branch_names_certificate ind md cd names
    (checked : direct_case_names names
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args) = true) :
  (eq_context_upto_names (map2 set_binder_name names (cstr_branch_context ind md cd))
    (cstr_branch_context ind md cd) *
  (forget_types (map2 set_binder_name names (cstr_branch_context ind md cd)) = names)) *
  wf_branch_gen cd names.
Proof.
  cbn [trans_constructor_body Ast.Env.cstr_args] in checked.
  unfold abstract_block_context, mapi in checked.
  rw direct_case_names_map_terms in checked.
  split; [|exact (direct_case_names_relation _ _ checked)].
  apply direct_case_names_certificate. rw direct_case_names_trans.
  unfold cstr_branch_context. rw observer_expand_lets_context_names.
  now rw -direct_case_names_trans.
Qed.
