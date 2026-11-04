(* Distributed under the terms of the MIT license. *)
(** Pending inductives expose signatures only. Completed declarations retain
    the ordinary Template representation. In particular, a pending signature
    has no elimination permission, constructor, or projection field. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record template_inductive_signature := {
  signature_name : ident;
  signature_indices : Ast.Env.context;
  signature_sort : sort;
  signature_type : Ast.term;
  signature_relevance : relevance
}.
Record template_mutual_signature := {
  signature_finite : recursivity_kind;
  signature_npars : nat;
  signature_npars_rec : nat;
  signature_params : Ast.Env.context;
  signature_bodies : list template_inductive_signature;
  signature_universes : universes_decl;
  signature_variance : option (list Variance.t)
}.

Definition completed_inductive_signature (d : Ast.Env.one_inductive_body) :=
  {| signature_name := d.(Ast.Env.ind_name);
     signature_indices := d.(Ast.Env.ind_indices);
     signature_sort := d.(Ast.Env.ind_sort);
     signature_type := d.(Ast.Env.ind_type);
     signature_relevance := d.(Ast.Env.ind_relevance) |}.
Definition completed_mutual_signature (d : Ast.Env.mutual_inductive_body) :=
  {| signature_finite := d.(Ast.Env.ind_finite);
     signature_npars := d.(Ast.Env.ind_npars); signature_npars_rec := d.(Ast.Env.ind_npars_rec);
     signature_params := d.(Ast.Env.ind_params);
     signature_bodies := map completed_inductive_signature d.(Ast.Env.ind_bodies);
     signature_universes := d.(Ast.Env.ind_universes);
     signature_variance := d.(Ast.Env.ind_variance) |}.

Inductive template_staged_decl :=
| template_completed : Ast.Env.global_decl -> template_staged_decl
| template_pending : template_mutual_signature -> template_staged_decl.
Definition template_staged_declarations := list (kername * template_staged_decl).
Definition stage_completed (ds : Ast.Env.global_declarations) : template_staged_declarations :=
  map (fun kd => (kd.1, template_completed kd.2)) ds.

Fixpoint staged_lookup (ds : template_staged_declarations) kn :=
  match ds with
  | [] => None
  | (name, d) :: ds => if eqb kn name then Some d else staged_lookup ds kn
  end.
Definition staged_completed_lookup ds kn :=
  match staged_lookup ds kn with Some (template_completed d) => Some d | _ => None end.
Definition staged_signature ds ind : option (template_mutual_signature * template_inductive_signature) :=
  let signature := match staged_lookup ds ind.(inductive_mind) with
    | Some (template_pending s) => Some s
    | Some (template_completed (Ast.Env.InductiveDecl d)) => Some (completed_mutual_signature d)
    | _ => None end in
  match signature with
  | Some s => option_map (fun b => (s,b)) (nth_error s.(signature_bodies) ind.(inductive_ind))
  | None => None end.
Definition staged_completed_inductive ds ind : option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body) :=
  match staged_completed_lookup ds ind.(inductive_mind) with
  | Some (Ast.Env.InductiveDecl d) =>
      option_map (fun b => (d,b)) (nth_error d.(Ast.Env.ind_bodies) ind.(inductive_ind))
  | _ => None end.
Definition staged_constructor ds ind k : option (Ast.Env.mutual_inductive_body * Ast.Env.constructor_body) :=
  match staged_completed_inductive ds ind with
  | Some (d,b) => option_map (fun c => (d,c)) (nth_error b.(Ast.Env.ind_ctors) k)
  | None => None end.
Definition staged_projection ds p : option Ast.Env.projection_body :=
  match staged_completed_inductive ds p.(proj_ind) with
  | Some (d,b) =>
      if Nat.eqb d.(Ast.Env.ind_npars) p.(proj_npars) then
        match b.(Ast.Env.ind_ctors) with
        | _ :: _ => nth_error b.(Ast.Env.ind_projs) p.(proj_arg)
        | [] => None end
      else None
  | None => None end.
Definition staged_elimination ds ind : option allowed_eliminations :=
  option_map (fun db => db.2.(Ast.Env.ind_kelim)) (staged_completed_inductive ds ind).

Lemma staged_pending_unavailable ds kn s :
  staged_lookup ds kn = Some (template_pending s) -> staged_completed_lookup ds kn = None.
Proof. intro found. unfold staged_completed_lookup. now rw found. Qed.
Lemma staged_pending_no_elimination ds ind s :
  staged_lookup ds ind.(inductive_mind) = Some (template_pending s) ->
  staged_elimination ds ind = None.
Proof. intro found. unfold staged_elimination, staged_completed_inductive.
  now rw (staged_pending_unavailable _ _ _ found).
Qed.
Lemma staged_pending_no_constructor ds ind s k :
  staged_lookup ds ind.(inductive_mind) = Some (template_pending s) ->
  staged_constructor ds ind k = None.
Proof. intro found. unfold staged_constructor, staged_completed_inductive.
  now rw (staged_pending_unavailable _ _ _ found).
Qed.
Lemma staged_pending_no_projection ds p s :
  staged_lookup ds p.(proj_ind).(inductive_mind) = Some (template_pending s) ->
  staged_projection ds p = None.
Proof. intro found. unfold staged_projection, staged_completed_inductive.
  now rw (staged_pending_unavailable _ _ _ found).
Qed.

Lemma staged_lookup_completed ds kn :
  staged_lookup (stage_completed ds) kn = option_map template_completed (template_lookup ds kn).
Proof.
  induction ds as [|[name d] ds ih]; cbn [stage_completed map staged_lookup template_lookup fst snd]; [reflexivity|].
  destruct (eqb_spec kn name) as [same|different].
  - subst name. now rw eqb_refl.
  - destruct (eqb_spec name kn); [congruence|exact ih].
Qed.
Lemma staged_completed_inductive_agrees ds ind :
  staged_completed_inductive (stage_completed ds) ind = template_inductive ds ind.
Proof.
  unfold staged_completed_inductive, staged_completed_lookup, template_inductive.
  rw staged_lookup_completed. destruct (template_lookup ds ind.(inductive_mind)) as [[c|d]|]; reflexivity.
Qed.
Lemma staged_constructor_agrees ds ind k :
  staged_constructor (stage_completed ds) ind k = template_constructor ds ind k.
Proof. unfold staged_constructor, template_constructor. now rw staged_completed_inductive_agrees. Qed.

(** The proof-side erasure also works on unfinished PCUIC arities. *)
Definition trans_inductive_signature (d : one_inductive_body) :=
  {| signature_name := d.(ind_name);
     signature_indices := trans_local d.(ind_indices);
     signature_sort := d.(ind_sort);
     signature_type := trans d.(ind_type);
     signature_relevance := d.(ind_relevance) |}.
Definition trans_mutual_signature (d : mutual_inductive_body) :=
  {| signature_finite := d.(ind_finite);
     signature_npars := d.(ind_npars); signature_npars_rec := d.(ind_npars_rec);
     signature_params := trans_local d.(ind_params);
     signature_bodies := map trans_inductive_signature d.(ind_bodies);
     signature_universes := d.(ind_universes);
     signature_variance := d.(ind_variance) |}.

Lemma trans_arities_signature d : trans_mutual_signature (arities_decl d) = trans_mutual_signature d.
Proof.
  unfold trans_mutual_signature. cbn [arities_decl ind_finite ind_npars ind_params ind_bodies ind_universes ind_variance].
  rw map_map. reflexivity.
Qed.
Lemma completed_signature_trans kn n p u d raw :
  trans_one_ind_body kn n p u d = Some raw ->
  completed_inductive_signature raw = trans_inductive_signature d.
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim d); [|discriminate].
  cbn [option_map]. intro same. injection same as <-. reflexivity.
Qed.
Lemma completed_mutual_signature_trans kn d raw :
  trans_minductive_body kn d = Some raw ->
  completed_mutual_signature raw = trans_mutual_signature d.
Proof.
  unfold trans_minductive_body. destruct (map_option_out _) as [bs|] eqn:bodies; [|discriminate].
  cbn [option_map]. intro same. injection same as <-.
  unfold completed_mutual_signature, trans_mutual_signature.
  cbn [Ast.Env.ind_finite Ast.Env.ind_npars Ast.Env.ind_params Ast.Env.ind_bodies Ast.Env.ind_universes Ast.Env.ind_variance].
  f_equal. remember #|ind_bodies d| as n in bodies. clear Heqn.
  clear - bodies. induction (ind_bodies d) as [|b rest ih] in bs, bodies |- *.
  - cbn in bodies. injection bodies as <-. reflexivity.
  - cbn [map map_option_out] in bodies.
    destruct (trans_one_ind_body _ _ _ _ b) as [rb|] eqn:body; [|discriminate].
    destruct (map_option_out _) as [rs|] eqn:tail; [|discriminate].
    injection bodies as <-. cbn [map]. rw (completed_signature_trans _ _ _ _ _ _ body).
    f_equal. exact (ih rs eq_refl).
Qed.

Inductive staged_decl_translation kn : global_decl -> template_staged_decl -> Prop :=
| staged_translate_completed d raw : trans_global_decl kn d = Some raw ->
    staged_decl_translation kn d (template_completed raw)
| staged_translate_pending d :
    staged_decl_translation kn (InductiveDecl (arities_decl d))
      (template_pending (trans_mutual_signature d)).
Definition staged_declarations_translation (ds : global_declarations) (raw : template_staged_declarations) :=
  All2 (fun kd rd => kd.1 = rd.1 /\ staged_decl_translation kd.1 kd.2 rd.2) ds raw.

Lemma staged_translation_completed ds raw :
  trans_global_decls ds = Some raw -> staged_declarations_translation ds (stage_completed raw).
Proof.
  induction ds as [|[name d] ds ih] in raw |- *.
  - cbn. intro same. injection same as <-. constructor.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name d) as [rd|] eqn:head; [|discriminate].
    cbn [option_map]. destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intro same. injection same as <-. constructor.
    + split; [reflexivity|]. now constructor.
    + exact (ih rest tail).
Qed.

Lemma staged_translation_arities ds raw kn d :
  staged_declarations_translation ds raw ->
  staged_declarations_translation ((kn, InductiveDecl (arities_decl d)) :: ds)
    ((kn, template_pending (trans_mutual_signature d)) :: raw).
Proof. intro translated. constructor; [split; [reflexivity|constructor]|exact translated]. Qed.

Lemma staged_lookup_translation ds raw kn :
  staged_declarations_translation ds raw ->
  match lookup_global ds kn, staged_lookup raw kn with
  | Some d, Some r => staged_decl_translation kn d r
  | None, None => True
  | _, _ => False
  end.
Proof.
  intro translated. induction translated as [|[name d] [rname r] ds rs [same head] tail ih];
    [exact I|]. cbn in same. subst rname.
  cbn [lookup_global staged_lookup fst snd]. destruct (eqb_spec kn name) as [same|different].
  - subst name. exact head.
  - exact ih.
Qed.

Lemma staged_signature_translation ds raw ind md id :
  staged_declarations_translation ds raw ->
  lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some id ->
  staged_signature raw ind = Some (trans_mutual_signature md, trans_inductive_signature id).
Proof.
  intros translated declared selected.
  pose proof (related := staged_lookup_translation _ _ ind.(inductive_mind) translated).
  rw declared in related. destruct (staged_lookup raw ind.(inductive_mind)) as [r|] eqn:found;
    [|contradiction].
  unfold staged_signature. rw found. inversion related as [d rd erased|d]; subst.
  - cbn [trans_global_decl] in erased.
    destruct (trans_minductive_body _ _) as [rmd|] eqn:block; [|discriminate].
    injection erased as <-. rw (completed_mutual_signature_trans _ _ _ block).
    cbn [trans_mutual_signature signature_bodies]. rw nth_error_map selected. reflexivity.
  - cbn [trans_mutual_signature signature_bodies].
    cbn [arities_decl ind_bodies] in selected. rw nth_error_map in selected.
    destruct (nth_error (ind_bodies d) ind.(inductive_ind)) as [b|] eqn:body; [|discriminate].
    injection selected as <-. rw nth_error_map body trans_arities_signature. reflexivity.
Qed.

Lemma staged_completed_lookup_translation ds raw kn rd :
  staged_declarations_translation ds raw -> staged_completed_lookup raw kn = Some rd ->
  exists d, lookup_global ds kn = Some d /\ trans_global_decl kn d = Some rd.
Proof.
  intros translated found. pose proof (related := staged_lookup_translation _ _ kn translated).
  unfold staged_completed_lookup in found.
  destruct (staged_lookup raw kn) as [[r|s]|] eqn:lookup; try discriminate.
  injection found as <-. destruct (lookup_global ds kn) as [d|] eqn:source; [|contradiction].
  exists d. split; [reflexivity|]. now inversion related.
Qed.

Lemma staged_signature_lookup ds raw ind sm sb :
  staged_declarations_translation ds raw -> staged_signature raw ind = Some (sm,sb) ->
  exists md id, lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id /\
    sm = trans_mutual_signature md /\ sb = trans_inductive_signature id.
Proof.
  intros translated found. pose proof (related := staged_lookup_translation _ _ ind.(inductive_mind) translated).
  unfold staged_signature in found.
  destruct (staged_lookup raw ind.(inductive_mind)) as [[rd|s]|] eqn:lookup; try discriminate;
    destruct (lookup_global ds ind.(inductive_mind)) as [d|] eqn:source; try contradiction.
  - inversion related as [d' r erased|]; subst.
    destruct d as [cb|md]; cbn [trans_global_decl] in erased.
    + injection erased as <-. discriminate found.
    + destruct (trans_minductive_body _ _) as [rmd|] eqn:block; [|discriminate].
      injection erased as <-. rw (completed_mutual_signature_trans _ _ _ block) in found.
      cbn [trans_mutual_signature signature_bodies] in found. rw nth_error_map in found.
      destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [id|] eqn:body; [|discriminate].
      injection found as <- <-. exists md, id. repeat split; assumption || reflexivity.
  - inversion related as [|md]; subst.
    cbn [trans_mutual_signature signature_bodies] in found. rw nth_error_map in found.
    destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [id|] eqn:body; [|discriminate].
    injection found as <- <-. exists (arities_decl md), (arities_body id).
    split; [reflexivity|]. split.
    + cbn [arities_decl ind_bodies]. now rw nth_error_map body.
    + split; [symmetry; apply trans_arities_signature|reflexivity].
Qed.

Lemma staged_translated_nth_inv {X Y : Type} (f : X -> option Y) xs ys i y :
  map_option_out (map f xs) = Some ys -> nth_error ys i = Some y ->
  {x : X & (nth_error xs i = Some x) * (f x = Some y)}.
Proof.
  intros translated selected. eapply (All2_nth_error_Some_r (P := fun x y => f x = Some y) i y); [|exact selected].
  apply (All2_map_left_inv (P := fun x y => x = Some y) (f := f)).
  now apply map_option_Some.
Qed.

Lemma staged_completed_inductive_lookup ds raw ind rmd rid :
  staged_declarations_translation ds raw ->
  staged_completed_inductive raw ind = Some (rmd,rid) ->
  exists md id, lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id /\
    trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid.
Proof.
  intros translated. unfold staged_completed_inductive.
  destruct (staged_completed_lookup raw ind.(inductive_mind)) as [[cb|block]|] eqn:lookup; try discriminate.
  destruct (staged_completed_lookup_translation _ _ _ _ translated lookup) as [d [source erased]].
  destruct d as [c|md]; cbn [trans_global_decl] in erased; [discriminate|].
  destruct (trans_minductive_body _ _) as [r|] eqn:mind; [|discriminate].
  injection erased as <-.
  destruct (nth_error r.(Ast.Env.ind_bodies) ind.(inductive_ind)) as [one|] eqn:selected; [|discriminate].
  intro same. injection same as <- <-.
  pose proof (bodies := mind). unfold trans_minductive_body in bodies.
  destruct (map_option_out _) as [bs|] eqn:bs_eq; [|discriminate].
  injection bodies as <-. cbn [Ast.Env.ind_bodies] in selected.
  destruct (staged_translated_nth_inv _ _ _ _ _ bs_eq selected) as [id [position body]].
  exists md, id. repeat split; assumption.
Qed.

Lemma staged_constructor_lookup ds raw ind k rmd rcd :
  staged_declarations_translation ds raw -> staged_constructor raw ind k = Some (rmd,rcd) ->
  exists md id cd, lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id /\
    nth_error id.(ind_ctors) k = Some cd /\
    trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd = rcd.
Proof.
  intros translated. unfold staged_constructor.
  destruct (staged_completed_inductive raw ind) as [[rm ri]|] eqn:lookup; [|discriminate].
  destruct (staged_completed_inductive_lookup _ _ _ _ _ translated lookup)
    as [md [id [source [position [block body]]]]].
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map.
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:selected; [|discriminate].
  intro same. injection same as <- <-. exists md, id, cd. repeat split; assumption || reflexivity.
Qed.

(** Starting a constructor-checking stage preserves the completed prefix and
    exposes only the new block's signature. Validity of the signature is a
    proof obligation, discharged by the arity checks before this stage. *)
Definition stage_arities raw kn signature : template_staged_declarations :=
  (kn, template_pending signature) :: stage_completed raw.

Lemma stage_arities_translation Σ raw kn md :
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some raw ->
  staged_declarations_translation (arities_env Σ kn md).1.(PCUICEnvironment.declarations)
    (stage_arities raw kn (trans_mutual_signature md)).
Proof.
  intro translated. apply staged_translation_arities. now apply staged_translation_completed.
Qed.

Lemma staged_constant_translation ds raw kn cb :
  staged_declarations_translation ds raw -> lookup_global ds kn = Some (ConstantDecl cb) ->
  staged_completed_lookup raw kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb)).
Proof.
  intros translated source. pose proof (related := staged_lookup_translation _ _ kn translated).
  rw source in related. unfold staged_completed_lookup.
  destruct (staged_lookup raw kn) as [r|]; [|contradiction].
  inversion related as [d rd erased|]; subst. cbn [trans_global_decl] in erased.
  now injection erased as <-.
Qed.

Lemma staged_constructor_translation ds raw ind k md id cd :
  staged_declarations_translation ds raw ->
  lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some id ->
  nth_error id.(ind_ctors) k = Some cd ->
  exists rmd, trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    staged_constructor raw ind k = Some (rmd,
      trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).
Proof.
  intros translated source position ctor.
  pose proof (related := staged_lookup_translation _ _ ind.(inductive_mind) translated).
  rw source in related. destruct (staged_lookup raw ind.(inductive_mind)) as [r|] eqn:found; [|contradiction].
  inversion related as [d rd erased|d]; subst.
  - cbn [trans_global_decl] in erased.
    destruct (trans_minductive_body _ _) as [rmd|] eqn:block; [|discriminate].
    injection erased as <-. exists rmd. split; [reflexivity|].
    unfold staged_constructor, staged_completed_inductive, staged_completed_lookup. rw found.
    pose proof (bodies := block). unfold trans_minductive_body in bodies.
    destruct (map_option_out _) as [bs|] eqn:bs_eq; [|discriminate].
    injection bodies as <-. cbn [Ast.Env.ind_bodies].
    destruct (template_translated_nth _ _ _ _ _ bs_eq position) as [rid [selected body]].
    rw selected. cbn [option_map].
    rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map ctor. reflexivity.
  - cbn [arities_decl ind_bodies] in position. rw nth_error_map in position.
    destruct (nth_error d.(ind_bodies) ind.(inductive_ind)) as [b|]; [|discriminate].
    injection position as <-. cbn [arities_body ind_ctors] in ctor. destruct k; discriminate.
Qed.

(** Existing reduction and elimination code only needs completed declarations.
    Removing a pending entry must also mask older entries with the same name. *)
Fixpoint staged_completed_view ds : Ast.Env.global_declarations :=
  match ds with
  | [] => []
  | (kn, template_completed d) :: ds => (kn,d) :: staged_completed_view ds
  | (kn, template_pending _) :: ds =>
      filter (fun kd => negb (eqb kn kd.1)) (staged_completed_view ds)
  end.

Lemma template_lookup_remove_name ds blocked kn :
  template_lookup (filter (fun kd => negb (eqb blocked kd.1)) ds) kn =
    if eqb kn blocked then None else template_lookup ds kn.
Proof.
  induction ds as [|[name d] ds ih]; cbn [filter template_lookup fst];
    repeat match goal with
    | |- context [eqb ?x ?y] => destruct (eqb_spec x y); subst; cbn [negb filter template_lookup fst]
    end; try congruence; try exact ih.
Qed.

Lemma staged_completed_view_lookup ds kn :
  template_lookup (staged_completed_view ds) kn = staged_completed_lookup ds kn.
Proof.
  induction ds as [|[name [d|s]] ds ih]; cbn [staged_completed_view template_lookup].
  - reflexivity.
  - unfold staged_completed_lookup at 1. cbn [staged_lookup].
    destruct (eqb_spec kn name) as [same|different].
    + subst name. now rw eqb_refl.
    + destruct (eqb_spec name kn); [congruence|exact ih].
  - rw template_lookup_remove_name. unfold staged_completed_lookup at 1. cbn [staged_lookup].
    destruct (eqb_spec kn name); [reflexivity|exact ih].
Qed.

Lemma staged_completed_view_completed ds : staged_completed_view (stage_completed ds) = ds.
Proof. induction ds as [|[kn d] ds ih]; [reflexivity|].
  change ((kn,d) :: staged_completed_view (stage_completed ds) = (kn,d) :: ds). now rw ih. Qed.

Lemma staged_completed_view_inductive ds ind :
  template_inductive (staged_completed_view ds) ind = staged_completed_inductive ds ind.
Proof. unfold template_inductive, staged_completed_inductive. now rw staged_completed_view_lookup. Qed.
Lemma staged_completed_view_constructor ds ind k :
  template_constructor (staged_completed_view ds) ind k = staged_constructor ds ind k.
Proof. unfold template_constructor, staged_constructor. now rw staged_completed_view_inductive. Qed.

(** Every source declaration that permits elimination has a completed view.
    The pending case is ruled out by its actual PCUIC metadata. *)
Lemma staged_eliminable_translation ds raw ind md id :
  staged_declarations_translation ds raw ->
  lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some id ->
  id.(ind_kelim) <> None ->
  exists rmd rid,
    trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid /\
    staged_completed_inductive raw ind = Some (rmd,rid).
Proof.
  intros translated source position eliminable.
  pose proof (related := staged_lookup_translation _ _ ind.(inductive_mind) translated).
  rw source in related. destruct (staged_lookup raw ind.(inductive_mind)) as [r|] eqn:found; [|contradiction].
  inversion related as [d rd erased|d]; subst.
  - cbn [trans_global_decl] in erased.
    destruct (trans_minductive_body _ _) as [rmd|] eqn:block; [|discriminate].
    injection erased as <-.
    pose proof (bodies := block). unfold trans_minductive_body in bodies.
    destruct (map_option_out _) as [bs|] eqn:bs_eq; [|discriminate].
    injection bodies as <-.
    destruct (template_translated_nth _ _ _ _ _ bs_eq position) as [rid [selected body]].
    eexists _, rid. split; [reflexivity|]. split; [exact body|].
    unfold staged_completed_inductive, staged_completed_lookup. rw found.
    cbn [Ast.Env.ind_bodies]. now rw selected.
  - cbn [arities_decl ind_bodies] in position. rw nth_error_map in position.
    destruct (nth_error d.(ind_bodies) ind.(inductive_ind)) as [b|]; [|discriminate].
    injection position as <-. exfalso. apply eliminable. reflexivity.
Qed.

Lemma staged_elimination_translation ds raw ind md id kelim :
  staged_declarations_translation ds raw ->
  lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some id ->
  id.(ind_kelim) = Some kelim -> staged_elimination raw ind = Some kelim.
Proof.
  intros translated source position permission.
  destruct (staged_eliminable_translation _ _ _ _ _ translated source position)
    as [rmd [rid [block [body found]]]]; [congruence|].
  unfold staged_elimination. rw found. cbn [option_map].
  unfold trans_one_ind_body in body. rw permission in body. injection body as <-. reflexivity.
Qed.

Lemma staged_elimination_lookup ds raw ind kelim :
  staged_declarations_translation ds raw -> staged_elimination raw ind = Some kelim ->
  exists md id, lookup_global ds ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id /\ id.(ind_kelim) = Some kelim.
Proof.
  intros translated. unfold staged_elimination.
  destruct (staged_completed_inductive raw ind) as [[rmd rid]|] eqn:found; [|discriminate].
  cbn [option_map]. intro permission. injection permission as <-.
  destruct (staged_completed_inductive_lookup _ _ _ _ _ translated found)
    as [md [id [source [position [block body]]]]].
  exists md, id. split; [exact source|]. split; [exact position|].
  unfold trans_one_ind_body in body. destruct id.(ind_kelim) as [permission|]; [|discriminate].
  injection body as <-. reflexivity.
Qed.

Lemma staged_signature_completed ds ind :
  staged_signature (stage_completed ds) ind =
    option_map (fun db => (completed_mutual_signature db.1, completed_inductive_signature db.2))
      (template_inductive ds ind).
Proof.
  unfold staged_signature, template_inductive. rw staged_lookup_completed.
  destruct (template_lookup ds ind.(inductive_mind)) as [[c|md]|]; try reflexivity.
  cbn [option_map completed_mutual_signature signature_bodies]. rw nth_error_map.
  destruct (nth_error md.(Ast.Env.ind_bodies) ind.(inductive_ind)); reflexivity.
Qed.

(** The quotient constants of a staged environment, in declaration order and
    without the shadowing filter of the completed view, so that the list agrees
    with the one read off the PCUIC declarations. *)
Fixpoint staged_quot_names_of (ds : template_staged_declarations) : list kername :=
  match ds with
  | [] => []
  | (kn, template_completed (Ast.Env.ConstantDecl cb)) :: ds =>
      match cb.(Ast.Env.cst_quot) with
      | Some _ => kn :: staged_quot_names_of ds
      | None => staged_quot_names_of ds
      end
  | _ :: ds => staged_quot_names_of ds
  end.

Lemma staged_quot_names_translated ds raw :
  staged_declarations_translation ds raw ->
  staged_quot_names_of raw = pcuic_quot_names_of ds.
Proof.
  intros h.
  induction h as [|[kn d] [kn' rd] ds raw [same rel] _ ih]; [reflexivity|].
  cbn in same, rel. subst kn'.
  unfold pcuic_quot_names_of in ih |- *. cbn [filter snd fst].
  destruct rel as [d0 raw' erased|m0].
  - destruct d0 as [cb|m]; cbn [trans_global_decl] in erased.
    + injection erased as e; subst raw'. cbn.
      destruct (cb.(PCUICAst.PCUICEnvironment.cst_quot)); cbn; [f_equal|]; exact ih.
    + destruct (trans_minductive_body kn m); [|discriminate].
      injection erased as e; subst raw'. cbn. exact ih.
  - cbn. exact ih.
Qed.
