(* Distributed under the terms of the MIT license. *)
(** Declaration lookup for the direct Template evaluator. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation TemplateConversionInference
  TemplateConversionInferenceSoundness TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_lookup_translated ds raw kn :
  trans_global_decls ds = Some raw ->
  template_lookup raw kn =
    match lookup_global ds kn with
    | Some d => trans_global_decl kn d
    | None => None
    end.
Proof.
  induction ds as [|[name d] ds ih] in raw |- *.
  - cbn. intros same. inversion same. reflexivity.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name d) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros same. inversion same; subst raw. cbn [template_lookup lookup_global].
    destruct (ReflectEq.eqb_spec name kn) as [same_name|different].
    + subst name. rw !ReflectEq.eqb_refl. exact (eq_sym decl).
    + assert (other : eqb kn name = false).
      { destruct (ReflectEq.eqb_spec kn name); [congruence|reflexivity]. }
      rw other. exact (ih rest tail).
Qed.


Lemma template_lookup_translated_some ds raw kn d :
  trans_global_decls ds = Some raw -> lookup_global ds kn = Some d ->
  {rd : Ast.Env.global_decl &
    (trans_global_decl kn d = Some rd) * (template_lookup raw kn = Some rd)}.
Proof.
  induction ds as [|[name item] ds ih] in raw, d |- *.
  - cbn [lookup_global]. intros translated impossible. discriminate.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name item) as [rd|] eqn:decl;
      cbn [option_map]; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intros translated. inversion translated; subst raw.
    cbn [lookup_global template_lookup fst snd].
    destruct (eqb kn name) eqn:same.
    + apply ReflectEq.eqb_eq in same. subst name. rw ReflectEq.eqb_refl. intros selected. inversion selected; subst d.
      exists rd. exact (decl, eq_refl).
    + assert (other : eqb name kn = false).
      { destruct (ReflectEq.eqb_spec name kn); [subst name; now rw ReflectEq.eqb_refl in same|reflexivity]. }
      rw other. exact (ih rest d tail).
Qed.

Lemma template_translated_nth {X Y : Type} (f : X -> option Y) xs ys i x :
  map_option_out (map f xs) = Some ys -> nth_error xs i = Some x ->
  {y : Y & (nth_error ys i = Some y) * (f x = Some y)}.
Proof.
  induction xs as [|a xs ih] in ys, i |- *.
  - destruct i; cbn; intros translated impossible; discriminate.
  - cbn [map map_option_out]. destruct (f a) as [b|] eqn:first; [|discriminate].
    destruct (map_option_out (map f xs)) as [rest|] eqn:tail; [|discriminate].
    intros translated. inversion translated; subst ys.
    destruct i as [|i]; cbn [nth_error].
    + intros selected. inversion selected; subst x. exists b. split; [reflexivity|exact first].
    + exact (ih rest i eq_refl).
Qed.

Lemma template_inductive_translated ds raw ind md id :
  trans_global_decls ds = Some raw ->
  lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some id ->
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive raw ind = Some (rmd, rid))}}.
Proof.
  intros translated declared selected.
  destruct (template_lookup_translated_some _ _ _ _ translated declared) as [rd [body lookup]].
  cbn [trans_global_decl] in body.
  destruct (trans_minductive_body _ md) as [rmd|] eqn:block; [|discriminate].
  inversion body; subst rd.
  unfold trans_minductive_body in block.
  destruct (map_option_out _) as [bodies|] eqn:components; [|discriminate].
  inversion block; subst rmd.
  destruct (template_translated_nth _ _ _ _ _ components selected) as [rid [found one]].
  eexists; exists rid. split; [split; [exact block|exact one]|].
  unfold template_inductive. rw lookup. cbn. rw found. reflexivity.
Qed.

Section Constants.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_constant kn cb :
  declared_constant Σ kn cb ->
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb)).
Proof.
  intro declared. rw (template_lookup_translated _ _ _ translated).
  pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  change (lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some (ConstantDecl cb)) in found.
  rw found. reflexivity.
Qed.

Lemma template_infer_trans_constant universes n Γ kn inst cb :
  declared_constant Σ kn cb ->
  template_infer declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (subst_instance inst cb.(cst_type))).
Proof.
  intro declared. rw template_infer_next /template_infer_step /=
    (template_declared_constant _ _ declared).
  cbn. now rw trans_subst_instance.
Qed.

Theorem template_constant_reader_sound universes n {Γ kn inst cb A}
  (typed : typing Σ Γ (tConst kn inst) A) (declared : declared_constant Σ kn cb) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (subst_instance inst cb.(cst_type)))) *
  typing Σ Γ (tConst kn inst) (subst_instance inst cb.(cst_type)).
Proof.
  split; [now apply template_infer_trans_constant|].
  eapply template_source_head_typing; [exact wfΣ|exact typed|]. now constructor.
Qed.

Theorem template_constant_reader_eventually universes {Γ kn inst A}
  (typed : typing Σ Γ (tConst kn inst) A) :
  eventually (template_reader_success Σ declarations universes Γ (tConst kn inst)).
Proof.
  destruct (typing_head_chain typed) as [C [head chain]]. depelim head.
  exists 1. intros [|n] enough; [lia|].
  match goal with declared : declared_constant _ _ _ |- _ =>
    destruct (template_constant_reader_sound universes n typed declared) as [found result] end.
  exact (template_reader_success_intro wfΣ declarations universes (S n) found result).
Qed.

Theorem template_constant_reader_complete universes {Γ kn inst A}
  (typed : typing Σ Γ (tConst kn inst) A) :
  template_reader_complete Σ declarations universes Γ (tConst kn inst).
Proof.
  destruct (typing_head_chain typed) as [C [head chain]]. depelim head.
  match goal with declared : declared_constant _ _ ?cb |- _ =>
    exists (subst_instance inst cb.(cst_type)); split;
      [exact (template_constant_reader_sound universes 0 typed declared).2|]
  end.
  exists 1. intros [|n] enough; [lia|]. now apply template_infer_trans_constant.
Qed.

Lemma template_whnf_trans_constant universes n Γ kn inst cb body :
  declared_constant Σ kn cb -> cb.(cst_body) = Some body ->
  template_whnf declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    template_whnf declarations universes n (trans_local Γ) (trans (subst_instance inst body)).
Proof.
  intros declared defined.
  change ((match template_lookup declarations kn with
    | Some (Ast.Env.ConstantDecl raw) => match raw.(Ast.Env.cst_body) with
      | Some b => template_whnf declarations universes n (trans_local Γ) (subst_instance inst b)
      | None => Some (Ast.tConst kn inst) end
    | _ => None end) =
    template_whnf declarations universes n (trans_local Γ) (trans (subst_instance inst body))).
  rw (template_declared_constant _ _ declared).
  unfold trans_constant_body. cbn. rw defined /= trans_subst_instance. reflexivity.
Qed.

Lemma template_whnf_trans_axiom universes n Γ kn inst cb :
  declared_constant Σ kn cb -> cb.(cst_body) = None ->
  template_whnf declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (tConst kn inst)).
Proof.
  intros declared opaque.
  change ((match template_lookup declarations kn with
    | Some (Ast.Env.ConstantDecl raw) => match raw.(Ast.Env.cst_body) with
      | Some b => template_whnf declarations universes n (trans_local Γ) (subst_instance inst b)
      | None => Some (Ast.tConst kn inst) end
    | _ => None end) = Some (trans (tConst kn inst))).
  rw (template_declared_constant _ _ declared).
  unfold trans_constant_body. cbn. now rw opaque.
Qed.
End Constants.

Lemma template_translated_inductive_type kn count params instance id rid :
  trans_one_ind_body kn count params instance id = Some rid ->
  rid.(Ast.Env.ind_type) = trans id.(ind_type).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.

Lemma template_translated_inductive_constructors kn count params instance id rid :
  trans_one_ind_body kn count params instance id = Some rid ->
  rid.(Ast.Env.ind_ctors) = map (trans_constructor_body kn count params instance) id.(ind_ctors).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.

Section Inductives.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_inductive {ind md id} (declared : declared_inductive Σ ind md id) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}}.
Proof.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  destruct found as [block selected].
  exact (template_inductive_translated _ _ _ _ _ translated block selected).
Qed.

Lemma template_declared_constructor {ind k md id cd}
  (declared : declared_constructor Σ (ind, k) md id cd) :
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_constructor declarations ind k = Some (rmd,
      trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd))}.
Proof.
  destruct declared as [inductive constructor].
  destruct (template_declared_inductive inductive) as [rmd [rid [[block body] lookup]]].
  exists rmd. split; [exact block|]. unfold template_constructor. rw lookup.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor.
  reflexivity.
Qed.

(** The bare head has the full declaration type, rather than the saturated
    node's type. Applying its spine is a separate operation in the reader. *)
Lemma template_infer_bare_inductive universes n Γ ind inst md id :
  declared_inductive Σ ind md id ->
  template_infer declarations universes (S n) (trans_local Γ) (Ast.tInd ind inst) =
    Some (trans (subst_instance inst id.(ind_type))).
Proof.
  intro declared. destruct (template_declared_inductive declared) as [rmd [rid [[block body] lookup]]].
  rw template_infer_next /template_infer_step /= lookup /=.
  rw (template_translated_inductive_type _ _ _ _ _ _ body) trans_subst_instance. reflexivity.
Qed.

Lemma template_infer_inductive_spine universes n Γ ind inst args md id :
  declared_inductive Σ ind md id ->
  template_infer declarations universes (S (S n)) (trans_local Γ) (trans (tInd ind inst args)) =
    template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
      (trans (subst_instance inst id.(ind_type))) (map trans args).
Proof.
  intro declared. destruct args as [|a args].
  - cbn [trans map Ast.mkApps template_apply_type].
    exact (template_infer_bare_inductive universes (S n) Γ ind inst md id declared).
  - change (template_infer declarations universes (S (S n)) (trans_local Γ)
      (Ast.mkApps (Ast.tInd ind inst) (map trans (a :: args))) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (trans (subst_instance inst id.(ind_type))) (map trans (a :: args))).
    rw (template_infer_append declarations universes (S n) (trans_local Γ)
      (Ast.tInd ind inst) (map trans (a :: args)) ltac:(discriminate)).
    cbn [Ast.isApp]. rw (template_infer_bare_inductive universes n Γ ind inst md id declared).
    reflexivity.
Qed.

Lemma template_infer_bare_constructor universes n Γ ind k inst md id cd :
  declared_constructor Σ (ind, k) md id cd ->
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_infer declarations universes (S n) (trans_local Γ) (Ast.tConstruct ind k inst) =
      Some (TemplateConversion.template_constructor_type ind inst rmd
        (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
          (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)))}.
Proof.
  intro declared. destruct (template_declared_constructor declared) as [rmd [block lookup]].
  exists rmd. split; [exact block|]. rw template_infer_next /template_infer_step /= lookup.
  reflexivity.
Qed.
Lemma template_infer_constructor_spine universes n Γ ind k inst args md id cd :
  declared_constructor Σ (ind, k) md id cd ->
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_infer declarations universes (S (S n)) (trans_local Γ)
      (trans (tConstruct ind k inst args)) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (TemplateConversion.template_constructor_type ind inst rmd
          (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
            (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)) (map trans args))}.
Proof.
  intro declared. destruct (template_declared_constructor declared) as [rmd [block lookup]].
  exists rmd. split; [exact block|]. destruct args as [|a args].
  - cbn [trans map Ast.mkApps template_apply_type].
    rw template_infer_next /template_infer_step /= lookup. reflexivity.
  - change (template_infer declarations universes (S (S n)) (trans_local Γ)
      (Ast.mkApps (Ast.tConstruct ind k inst) (map trans (a :: args))) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (TemplateConversion.template_constructor_type ind inst rmd
          (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
            (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)) (map trans (a :: args))).
    rw (template_infer_append declarations universes (S n) (trans_local Γ)
      (Ast.tConstruct ind k inst) (map trans (a :: args)) ltac:(discriminate)).
    cbn [Ast.isApp]. rw template_infer_next /template_infer_step /= lookup. reflexivity.
Qed.

End Inductives.

(** Connect the declaration-level premises above to the public translation
    of an entire environment. This is a successful computation equation,
    rather than an independent assumption about lookup behavior. *)
Lemma template_trans_global_declarations Σ raw :
  trans_global Σ = Some raw ->
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) =
    Some raw.1.(Ast.Env.declarations).
Proof.
  unfold trans_global, trans_global_env.
  destruct (trans_global_decls _) as [ds|] eqn:translated; [|discriminate].
  cbn. intro same. inversion same. reflexivity.
Qed.
