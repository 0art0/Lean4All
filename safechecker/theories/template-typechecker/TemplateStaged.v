(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICLiftSubst PCUICContextSubst PCUICAnnotatedSpine PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICUnivSubst PCUICAlphaAdmissible PCUICCtxInst PCUICPrimitiveFree PCUICAstUtils PCUICGlobalEnv PCUICEquality PCUICBranchInstantiation PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate TemplateNatLiteralInference TemplateNatLiteralRule.
From MetaRocq.PCUIC Require Import PCUICNatLiteralInversion PCUICNatLiteralShape.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionVerdicts TemplateConversionOrigins TemplateConversionBackend.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateConversionPartialProofs TemplateConversionHeadRanks TemplateCheckCompleteness TemplateConversionEnvironmentModel PCUICSafeConversionComplete.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require TemplateConversionAgreements PCUICCertifiedComparisonOrder PCUICCertifiedHeadComputation TemplateConversionComparisonRanks TemplateConversionPrincipalReaders TemplateConversionSplitTotality.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
From Partial Require Util Partial PFix.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICComputationalNormalSound PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

(** * TemplateStagedEnvironment *)
(** Pending inductives expose signatures only. Completed declarations retain
    the ordinary Template representation. In particular, a pending signature
    has no elimination permission, constructor, or projection field. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.
Import ssreflect ssrbool.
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

(** A block is not cumulative inside its own declaration: the signature
    exposed while its constructors are checked declares no variance. *)
Definition signature_no_variance (s : template_mutual_signature) :=
  {| signature_finite := s.(signature_finite);
     signature_npars := s.(signature_npars); signature_npars_rec := s.(signature_npars_rec);
     signature_params := s.(signature_params);
     signature_bodies := s.(signature_bodies);
     signature_universes := s.(signature_universes);
     signature_variance := None |}.

Inductive template_staged_decl :=
| template_completed : Ast.Env.global_decl -> template_staged_decl
| template_pending : template_mutual_signature -> template_staged_decl.
(** A staged environment is the checked prefix itself, extended by the
    entries of the current stage. Its meaning is the list [staged_entries]:
    the checked prefix contributes its declarations as completed entries.
    Lookups in the checked prefix use its shared declaration index and the
    completed view of a prefix is the prefix itself, so staging a checked
    environment neither copies nor re-indexes it. *)
Definition template_staged_entries := list (kername * template_staged_decl).
Inductive template_staged_declarations :=
| staged_checked : Ast.Env.global_declarations -> template_staged_declarations
| staged_push : kername -> template_staged_decl -> template_staged_declarations ->
    template_staged_declarations.
Definition stage_completed_reference (ds : Ast.Env.global_declarations) : template_staged_entries :=
  map (fun kd => (kd.1, template_completed kd.2)) ds.
Fixpoint staged_entries (ds : template_staged_declarations) : template_staged_entries :=
  match ds with
  | staged_checked raw => stage_completed_reference raw
  | staged_push kn d tail => (kn, d) :: staged_entries tail
  end.
Definition stage_completed (ds : Ast.Env.global_declarations) : template_staged_declarations :=
  staged_checked ds.
Lemma staged_entries_completed ds :
  staged_entries (stage_completed ds) = stage_completed_reference ds.
Proof. reflexivity. Qed.

Fixpoint staged_lookup_entries (ds : template_staged_entries) kn :=
  match ds with
  | [] => None
  | (name, d) :: ds => if eqb kn name then Some d else staged_lookup_entries ds kn
  end.
Fixpoint staged_lookup (ds : template_staged_declarations) kn :=
  match ds with
  | staged_checked raw => option_map template_completed (template_lookup raw kn)
  | staged_push name d ds => if eqb kn name then Some d else staged_lookup ds kn
  end.
Lemma staged_lookup_entries_completed ds kn :
  staged_lookup_entries (stage_completed_reference ds) kn =
    option_map template_completed (template_lookup ds kn).
Proof.
  induction ds as [|[name d] ds ih]; cbn [stage_completed_reference map staged_lookup_entries template_lookup template_shared_lookup template_equal_lookup template_lookup_list fst snd]; [reflexivity|].
  destruct (eqb_spec kn name) as [same|different].
  - subst name. now rw eqb_refl.
  - destruct (eqb_spec name kn); [congruence|exact ih].
Qed.
Lemma staged_lookup_exact ds kn : staged_lookup ds kn = staged_lookup_entries (staged_entries ds) kn.
Proof.
  induction ds as [raw|name d ds ih]; cbn [staged_lookup staged_entries staged_lookup_entries].
  - symmetry. apply staged_lookup_entries_completed.
  - now rw ih.
Qed.
Definition staged_completed_lookup ds kn :=
  match staged_lookup ds kn with Some (template_completed d) => Some d | _ => None end.
(** Existing reduction and elimination code only needs completed declarations.
    Removing a pending entry must also mask older entries with the same name. *)
Fixpoint staged_completed_view_reference (ds : template_staged_entries) : Ast.Env.global_declarations :=
  match ds with
  | [] => []
  | (kn, template_completed d) :: ds => (kn,d) :: staged_completed_view_reference ds
  | (kn, template_pending _) :: ds =>
      filter (fun kd => negb (eqb kn kd.1)) (staged_completed_view_reference ds)
  end.
Lemma staged_completed_view_reference_completed ds :
  staged_completed_view_reference (stage_completed_reference ds) = ds.
Proof. induction ds as [|[kn d] ds ih]; [reflexivity|]. cbn. now rw ih. Qed.

(** A fresh pending name masks no older declaration. Query the shared index
    before filtering; duplicate pending names retain the original filtering. *)
Definition staged_mask_completed kn ds :=
 match template_shared_lookup ds kn with
 | None => ds
 | Some _ => filter (fun kd => negb (eqb kn kd.1)) ds
 end.
Lemma staged_mask_completed_exact kn ds :
 staged_mask_completed kn ds = filter (fun kd => negb (eqb kn kd.1)) ds.
Proof.
 unfold staged_mask_completed. rw template_shared_lookup_correct.
 destruct (template_lookup_list ds kn) as [declaration|] eqn:found;
   [reflexivity|].
 revert found. induction ds as [|[name declaration] ds ih]; intro found;
   [reflexivity|].
 cbn [template_lookup_list] in found.
 destruct (eqb_spec name kn) as [same|different]; [discriminate|].
 cbn [filter fst]. destruct (eqb_spec kn name) as [same|other]; [congruence|].
 cbn [negb]. f_equal. now apply ih.
Qed.
(** The view of the checked prefix is the prefix itself. A stage entry is
    computed once per staged environment. *)
Definition template_share_completed_view ds
 (compute : unit -> { completed : Ast.Env.global_declarations |
                      completed = staged_completed_view_reference (staged_entries ds) }) := compute tt.
Fixpoint staged_completed_view_witness ds :
 { completed : Ast.Env.global_declarations |
   completed = staged_completed_view_reference (staged_entries ds) }.
Proof.
 (* The share key is the staged node [ds] itself, not a rebuilt copy. *)
 refine (match ds as node return ds = node -> _ with
   | staged_checked raw => fun same_node => _
   | staged_push kn d tail => fun same_node =>
       template_share_completed_view ds (fun _ => _)
   end eq_refl).
 - refine (@exist _ _ raw _). subst ds.
   exact (eq_sym (staged_completed_view_reference_completed raw)).
 - destruct (staged_completed_view_witness tail) as [completed same].
   destruct d as [declaration|signature].
   + refine (@exist _ _ ((kn,declaration)::completed) _). subst ds.
     cbn [staged_entries staged_completed_view_reference]. now rw same.
   + refine (@exist _ _ (staged_mask_completed kn completed) _). subst ds.
     rw staged_mask_completed_exact same. reflexivity.
Defined.
Definition template_equal_completed_view
 (reference efficient : unit -> Ast.Env.global_declarations)
 (agreement : forall _ : unit, efficient tt = reference tt) := reference tt.
Definition staged_completed_view ds : Ast.Env.global_declarations :=
 template_equal_completed_view (fun _ => staged_completed_view_reference (staged_entries ds))
   (fun _ => proj1_sig (staged_completed_view_witness ds))
   (fun _ => proj2_sig (staged_completed_view_witness ds)).
Lemma staged_completed_view_shared_exact ds :
 proj1_sig (staged_completed_view_witness ds) = staged_completed_view_reference (staged_entries ds).
Proof. exact (proj2_sig (staged_completed_view_witness ds)). Qed.

Lemma template_lookup_remove_name ds blocked kn :
  template_lookup (filter (fun kd => negb (eqb blocked kd.1)) ds) kn =
    if eqb kn blocked then None else template_lookup ds kn.
Proof.
  induction ds as [|[name d] ds ih]; cbn [filter template_lookup template_shared_lookup template_equal_lookup template_lookup_list fst];
    repeat match goal with
    | |- context [eqb ?x ?y] => destruct (eqb_spec x y); subst; cbn [negb filter template_lookup template_shared_lookup template_equal_lookup template_lookup_list fst]
    end; try congruence; try exact ih.
Qed.

Lemma staged_completed_view_lookup ds kn :
  template_lookup (staged_completed_view ds) kn = staged_completed_lookup ds kn.
Proof.
  unfold staged_completed_view, template_equal_completed_view, staged_completed_lookup.
  rw staged_lookup_exact. generalize (staged_entries ds) as entries. clear ds. intro ds.
  induction ds as [|[name [d|s]] ds ih]; cbn [staged_completed_view_reference staged_lookup_entries template_lookup template_shared_lookup template_equal_lookup template_lookup_list].
  - reflexivity.
  - destruct (eqb_spec kn name) as [same|different].
    + subst name. now rw eqb_refl.
    + destruct (eqb_spec name kn); [congruence|exact ih].
  - pose proof (template_lookup_remove_name (staged_completed_view_reference ds) name kn) as removed.
    unfold template_lookup, template_shared_lookup, template_equal_lookup in removed.
    rw removed. destruct (eqb_spec kn name); [reflexivity|exact ih].
Qed.

(** The staged lookup already reads the checked prefix through its shared
    index; a pending block is at the head of the stage. *)
Definition staged_find (ds : template_staged_declarations) kn : option template_staged_decl :=
  staged_lookup ds kn.
Lemma staged_find_exact ds kn : staged_find ds kn = staged_lookup ds kn.
Proof. reflexivity. Qed.
Definition staged_signature_reference ds ind : option (template_mutual_signature * template_inductive_signature) :=
  let signature := match staged_lookup ds ind.(inductive_mind) with
    | Some (template_pending s) => Some s
    | Some (template_completed (Ast.Env.InductiveDecl d)) => Some (completed_mutual_signature d)
    | _ => None end in
  match signature with
  | Some s => option_map (fun b => (s,b)) (nth_error s.(signature_bodies) ind.(inductive_ind))
  | None => None end.
Definition staged_signature ds ind : option (template_mutual_signature * template_inductive_signature) :=
  let signature := match staged_find ds ind.(inductive_mind) with
    | Some (template_pending s) => Some s
    | Some (template_completed (Ast.Env.InductiveDecl d)) => Some (completed_mutual_signature d)
    | _ => None end in
  match signature with
  | Some s => option_map (fun b => (s,b)) (nth_error s.(signature_bodies) ind.(inductive_ind))
  | None => None end.
Lemma staged_signature_exact ds ind : staged_signature ds ind = staged_signature_reference ds ind.
Proof. unfold staged_signature, staged_signature_reference. now rw staged_find_exact. Qed.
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
Proof. reflexivity. Qed.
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

Lemma trans_arities_signature d :
  trans_mutual_signature (arities_decl d) = signature_no_variance (trans_mutual_signature d).
Proof.
  unfold signature_no_variance, trans_mutual_signature. cbn [arities_decl ind_finite ind_npars ind_params ind_bodies ind_universes ind_variance].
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
      (template_pending (signature_no_variance (trans_mutual_signature d))).
Definition staged_declarations_translation (ds : global_declarations) (raw : template_staged_declarations) :=
  All2 (fun kd rd => Box (kd.1 = rd.1 /\ staged_decl_translation kd.1 kd.2 rd.2)) ds (staged_entries raw).

Lemma staged_translation_completed ds raw :
  trans_global_decls ds = Some raw -> staged_declarations_translation ds (stage_completed raw).
Proof.
  induction ds as [|[name d] ds ih] in raw |- *.
  - cbn. intro same. injection same as <-. constructor.
  - unfold trans_global_decls. cbn [map map_option_out option_map fst snd].
    destruct (trans_global_decl name d) as [rd|] eqn:head; [|discriminate].
    cbn [option_map]. destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intro same. injection same as <-. constructor.
    + apply box. split; [reflexivity|]. now constructor.
    + exact (ih rest tail).
Qed.

Lemma staged_translation_arities ds raw kn d :
  staged_declarations_translation ds raw ->
  staged_declarations_translation ((kn, InductiveDecl (arities_decl d)) :: ds)
    (staged_push kn (template_pending (signature_no_variance (trans_mutual_signature d))) raw).
Proof. intro translated. constructor; [apply box; split; [reflexivity|constructor]|exact translated]. Qed.

Lemma staged_lookup_translation ds raw kn :
  staged_declarations_translation ds raw ->
  match lookup_global ds kn, staged_lookup raw kn with
  | Some d, Some r => staged_decl_translation kn d r
  | None, None => True
  | _, _ => False
  end.
Proof.
  unfold staged_declarations_translation. rw staged_lookup_exact.
  generalize (staged_entries raw) as entries. clear raw. intros entries translated.
  induction translated as [|[name d] [rname r] ds rs [[same head]] tail ih];
    [exact I|]. cbn in same. subst rname.
  cbn [lookup_global staged_lookup_entries fst snd]. destruct (eqb_spec kn name) as [same|different].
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
  rw staged_signature_exact. unfold staged_signature_reference. rw found. inversion related as [d rd erased|d]; subst.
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
  rw staged_signature_exact in found. unfold staged_signature_reference in found.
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
  exists x, nth_error xs i = Some x /\ f x = Some y.
Proof.
  induction xs as [|x xs ih] in ys, i |- *; cbn.
  - intros [= <-]. destruct i; discriminate.
  - destruct (f x) eqn:head; [|discriminate].
    destruct (map_option_out (map f xs)) as [tail|] eqn:rest; [|discriminate].
    intros [= <-]. destruct i as [|i]; cbn.
    + intros [= <-]. now exists x.
    + intros selected. destruct (ih _ _ eq_refl selected) as [a [position value]].
      now exists a.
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
  staged_push kn (template_pending (signature_no_variance signature)) (stage_completed raw).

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

Lemma staged_completed_view_completed ds : staged_completed_view (stage_completed ds) = ds.
Proof. exact (staged_completed_view_reference_completed ds). Qed.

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
  rw staged_signature_exact. unfold staged_signature_reference, template_inductive. rw staged_lookup_completed.
  destruct (template_lookup ds ind.(inductive_mind)) as [[c|md]|]; try reflexivity.
  cbn [option_map completed_mutual_signature signature_bodies]. rw nth_error_map.
  destruct (nth_error md.(Ast.Env.ind_bodies) ind.(inductive_ind)); reflexivity.
Qed.

(** The quotient constants of a staged environment, in declaration order and
    without the shadowing filter of the completed view, so that the list agrees
    with the one read off the PCUIC declarations. *)
Fixpoint staged_quots_entries (ds : template_staged_entries) : list kername :=
  match ds with
  | [] => []
  | (kn, template_completed (Ast.Env.ConstantDecl cb)) :: ds =>
      match cb.(Ast.Env.cst_quot) with
      | Some _ => kn :: staged_quots_entries ds
      | None => staged_quots_entries ds
      end
  | _ :: ds => staged_quots_entries ds
  end.
Definition staged_quots_of (ds : template_staged_declarations) : list kername :=
  staged_quots_entries (staged_entries ds).

Lemma staged_quots_entries_translated ds raw :
  All2 (fun kd rd => Box (kd.1 = rd.1 /\ staged_decl_translation kd.1 kd.2 rd.2)) ds raw ->
  staged_quots_entries raw = pcuic_quots_of ds.
Proof.
  intros h.
  induction h as [|[kn d] [kn' rd] ds raw [[same rel]] _ ih]; [reflexivity|].
  cbn in same, rel. subst kn'.
  unfold pcuic_quots_of in ih |- *. cbn [filter snd fst].
  destruct rel as [d0 raw' erased|m0].
  - destruct d0 as [cb|m]; cbn [trans_global_decl] in erased.
    + injection erased as e; subst raw'. cbn.
      destruct (cb.(PCUICAst.PCUICEnvironment.cst_quot)); cbn; [f_equal|]; exact ih.
    + destruct (trans_minductive_body kn m); [|discriminate].
      injection erased as e; subst raw'. cbn. exact ih.
  - cbn. exact ih.
Qed.
Lemma staged_quots_translated ds raw :
  staged_declarations_translation ds raw ->
  staged_quots_of raw = pcuic_quots_of ds.
Proof. apply staged_quots_entries_translated. Qed.

(** The variance masks of a staged environment: those of its completed
    blocks. A pending block is not cumulative inside its own declaration
    (its PCUIC side is [arities_decl], which declares no variance), so it
    contributes no entry (TO_REVIEW note 160). *)
Fixpoint staged_masks_entries (ds : template_staged_entries) : PCUICToTemplateMovable.mask_entries :=
  match ds with
  | [] => []
  | (kn, template_completed (Ast.Env.InductiveDecl md)) :: ds =>
      PCUICToTemplateMovable.template_block_masks kn md ++ staged_masks_entries ds
  | _ :: ds => staged_masks_entries ds
  end.
Definition staged_masks_of (ds : template_staged_declarations) : PCUICToTemplateMovable.mask_entries :=
  staged_masks_entries (staged_entries ds).

Lemma staged_masks_entries_translated ds raw :
  All2 (fun kd rd => Box (kd.1 = rd.1 /\ staged_decl_translation kd.1 kd.2 rd.2)) ds raw ->
  staged_masks_entries raw = pcuic_masks_of ds.
Proof.
  intros h.
  induction h as [|[kn d] [kn' rd] ds raw [[same rel]] _ ih]; [reflexivity|].
  cbn in same, rel. subst kn'.
  destruct rel as [d0 raw' erased|m0].
  - destruct d0 as [cb|m]; cbn [trans_global_decl] in erased.
    + injection erased as e; subst raw'. cbn. exact ih.
    + destruct (trans_minductive_body kn m) as [m'|] eqn:block; [|discriminate].
      injection erased as e; subst raw'. cbn [staged_masks_entries pcuic_masks_of].
      rw (PCUICToTemplateMovable.template_block_masks_trans _ _ _ block). now rw ih.
  - cbn [staged_masks_entries pcuic_masks_of fst snd].
    change (PCUICToTemplateMovable.pcuic_block_masks kn (arities_decl m0))
      with (@nil (inductive * list Variance.t)). exact ih.
Qed.
Lemma staged_masks_translated ds raw :
  staged_declarations_translation ds raw ->
  staged_masks_of raw = pcuic_masks_of ds.
Proof. apply staged_masks_entries_translated. Qed.

Definition staged_summary_reference (ds : template_staged_declarations) : template_env_summary :=
  {| summary_quots := staged_quots_of ds; summary_masks := staged_masks_of ds |}.

(** The summary of the checked prefix is its own (shared) summary; a stage
    entry extends it by one declaration, and a pending block adds nothing. *)
Fixpoint staged_summary_of (ds : template_staged_declarations) : template_env_summary :=
  match ds with
  | staged_checked raw => template_summary_of raw
  | staged_push kn (template_completed d) tail => template_summary_extend kn d (staged_summary_of tail)
  | staged_push _ (template_pending _) tail => staged_summary_of tail
  end.

Lemma staged_summary_reference_completed raw :
  staged_summary_reference (stage_completed raw) = template_summary_reference raw.
Proof.
  unfold staged_summary_reference, template_summary_reference, staged_quots_of, staged_masks_of.
  cbn [staged_entries stage_completed].
  induction raw as [|[kn d] raw ih]; [reflexivity|].
  cbn [stage_completed_reference map staged_quots_entries staged_masks_entries fst snd].
  injection ih as quots masks.
  unfold template_quots_of in quots |- *. cbn [filter fst snd template_masks_of].
  destruct d as [cb|md]; cbn [map].
  - destruct cb.(Ast.Env.cst_quot); cbn [map]; now rw ?quots ?masks.
  - now rw quots masks.
Qed.

Lemma staged_summary_exact ds : staged_summary_of ds = staged_summary_reference ds.
Proof.
  induction ds as [raw|kn [d|s] ds ih]; cbn [staged_summary_of].
  - rw staged_summary_reference_completed. unfold template_summary_of, template_equal_summary. reflexivity.
  - rw ih. unfold staged_summary_reference, staged_quots_of, staged_masks_of, template_summary_extend.
    cbn [staged_entries staged_quots_entries staged_masks_entries summary_quots summary_masks].
    destruct d as [cb|md]; [|reflexivity]. destruct cb.(Ast.Env.cst_quot); reflexivity.
  - rw ih. reflexivity.
Qed.

Lemma staged_summary_translated ds raw :
  staged_declarations_translation ds raw ->
  staged_summary_of raw = pcuic_summary_of ds.
Proof.
  intros h. rw staged_summary_exact. unfold staged_summary_reference, pcuic_summary_of.
  rw (staged_quots_translated _ _ h). now rw (staged_masks_translated _ _ h).
Qed.
(** * TemplateStagedConversion *)
Set Default Goal Selector "1".
(** Staged split conversion reuses the existing reduction/comparison steps.
    Completed metadata is exposed through a shadow-preserving projection;
    only reading an inductive's type needs pending signature access. This is
    a partial internal worker: totality on pending environments still needs
    the staged semantic simulation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionVerdicts TemplateConversionOrigins TemplateConversionBackend PartialFixpoint.
Import Equations.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The staged request body answers the signatures of pending inductives
    itself, so its graph is not the reference graph of the completed view. This
    identity announces the staged declarations to the replay of weak-head
    answers ([TemplatePartial.whnf_share]), which keeps the answers of one
    staging apart from those of another and from the reference ones. *)
Definition staged_whnf_graph {A} (ds : template_staged_declarations) (run : unit -> A) : A :=
  run tt.
Definition staged_split_step ds universes :=
  let completed := staged_completed_view ds in
  fun q : template_split_request =>
  match q as q return orec template_split_request template_split_response (template_split_response q) with
  | split_local (request_infer _ (Ast.tInd ind inst)) =>
      o_ret (option_map (fun mdid => subst_instance inst mdid.2.(signature_type))
        (staged_signature ds ind))
  | q => staged_whnf_graph ds (fun _ => TemplateSplit.step completed universes q)
  end.
Definition staged_split_backend ds universes :
    template_split_backend (staged_completed_view ds) universes.
Proof.
  apply (template_reference_backend _ _ false (staged_split_step ds universes)).
  intros [q| |] shared; [destruct q| |]; try reflexivity.
  destruct t; try reflexivity; discriminate shared.
Defined.

Definition staged_split_run ds universes q := computational_pfix (staged_split_step ds universes) q.

(** One staging gives one answer to a weak-head request: an answer recorded
    under the identity of [ds] is the answer of every later run under it. *)
Lemma staged_whnf_answer_unique ds universes Γ t answer answer' :
  graph (staged_split_step ds universes) (split_local (request_whnf Γ t)) answer ->
  graph (staged_split_step ds universes) (split_local (request_whnf Γ t)) answer' ->
  answer = answer'.
Proof. apply graph_functional. Qed.

Lemma staged_split_step_completed ds universes q :
  staged_split_step (stage_completed ds) universes q = TemplateSplit.step ds universes q.
Proof.
  destruct q as [q| |]; [destruct q as [Γ t|Γ t|Γ t| |]| |];
    try (cbn [staged_split_step staged_whnf_graph]; now rw staged_completed_view_completed).
  destruct t; try (cbn [staged_split_step staged_whnf_graph]; now rw staged_completed_view_completed).
  cbn [staged_split_step staged_whnf_graph]. rw staged_signature_completed.
  cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.p_infer_step].
  match goal with
  | |- context [template_inductive ds ?ind] => destruct (template_inductive ds ind) as [[md id]|]
  end; reflexivity.
Qed.

(** Pointwise equality of step trees suffices; no function-extensionality
    axiom is needed to transfer executions between the two fixed points. *)
Lemma staged_graph_step_ext {A B} (f g : forall a : A, orec A B (B a))
    (same : forall a, f a = g a) a (tree : orec A B (B a)) result :
  orec_graph f tree result -> orec_graph g tree result.
Proof.
  intro execution.
  refine (@orec_graph_ind_dep A B f
    (fun a tree result _ => orec_graph g tree result) _ _ _ a tree result execution).
  - intros. constructor.
  - intros a' P k v h d ih. econstructor. exact ih.
  - intros a' x k v w first ihfirst rest ihrest.
    eapply rec_graph; [|exact ihrest].
    unfold graph. rewrite <- same. exact ihfirst.
Qed.

Lemma staged_split_graph_completed ds universes q result :
  graph (staged_split_step (stage_completed ds) universes) q result <->
  graph (TemplateSplit.step ds universes) q result.
Proof.
  split; unfold graph; intro execution.
  - rewrite <- (staged_split_step_completed ds universes q).
    eapply staged_graph_step_ext; [apply staged_split_step_completed|exact execution].
  - rw (staged_split_step_completed ds universes q).
    eapply staged_graph_step_ext; [intro a; symmetry; apply staged_split_step_completed|exact execution].
Qed.

Lemma staged_split_graph_value ds universes q result :
  graph (staged_split_step ds universes) q result -> staged_split_run ds universes q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

Lemma staged_split_value_graph ds universes q result :
  staged_split_run ds universes q ↦ result -> graph (staged_split_step ds universes) q result.
Proof. apply (proj2 (computational_pfix_graph_iff _ _ _)). Qed.

Lemma staged_split_execution_completed ds universes q result :
  staged_split_run (stage_completed ds) universes q ↦ result <->
  template_split_run ds universes q ↦ result.
Proof.
  split; intros [defined computed].
  - apply template_split_graph_value, (proj1 (staged_split_graph_completed ds universes q result)).
    rewrite <- (computed defined). apply computational_pfix_graph.
  - apply staged_split_graph_value, (proj2 (staged_split_graph_completed ds universes q result)).
    rewrite <- (computed defined). apply template_split_run_graph.
Qed.

(** The pending-head reader executes against the genuine source arity
    environment. This lemma concerns reading its declared type; it does not
    replace the instance validation performed by checking mode. *)
Lemma staged_split_inductive_reader {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    (wfΣ : wf Σ) raw (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) raw)
    universes Γ ind inst md id (declared : declared_inductive Σ ind md id) :
  staged_split_run raw universes (split_local (request_infer Γ (Ast.tInd ind inst))) ↦
    Some (trans id.(ind_type)@[inst]).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
  apply staged_split_graph_value. unfold graph. cbn [staged_split_step staged_whnf_graph].
  rw (staged_signature_translation _ _ _ _ _ translated (proj1 source) (proj2 source)).
  cbn [option_map trans_inductive_signature signature_type snd].
  rw trans_subst_instance. constructor.
Qed.

Lemma staged_split_constant_reader {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    (wfΣ : wf Σ) raw (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) raw)
    universes Γ kn inst cb (declared : declared_constant Σ kn cb) :
  staged_split_run raw universes (split_local (request_infer Γ (Ast.tConst kn inst))) ↦
    Some (trans cb.(cst_type)@[inst]).
Proof.
  pose proof (source := declared_constant_to_gen (wfΣ := wfΣ) declared).
  apply staged_split_graph_value. unfold graph.
  cbn [staged_split_step staged_whnf_graph TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.p_infer_step].
  rw staged_completed_view_lookup (staged_constant_translation _ _ _ _ translated source).
  cbn [TemplatePartial.lift_option TemplatePartial.action_bind orec_bind trans_constant_body Ast.Env.cst_type].
  rw trans_subst_instance. constructor.
Qed.

(** The local evaluator interface deliberately leaves global inductive-head
    reading abstract. All other local operations, including their recursive
    comparison effects, use exactly the existing split evaluator. *)
Import TemplateConversionLocalModel TemplateConversionTwoContextsGraph.

Section StagedLocalModel.
Context (ds : template_staged_declarations) (universes : template_universe_comparison).
Let body := staged_split_step ds universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Lemma staged_split_local_compare Γ A s t u result :
  graph body (split_local (request_compare Γ A s t u)) result <->
  graph body (split_compare Γ A s Γ A s t u) result.
Proof.
  apply (@template_backend_local_compare (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

Lemma staged_split_local_neutral Γ t u result :
  graph body (split_local (request_neutral Γ t u)) result <->
  graph body (split_neutral Γ Γ t u) result.
Proof.
  apply (@template_backend_local_neutral (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

Lemma staged_split_import_bind {X Y} (tree : orec template_request template_response X)
    (k : X -> orec template_request template_response Y) x result :
  exec tree x -> exec (k x) result -> exec (orec_bind tree k) result.
Proof.
  apply (@template_backend_import_bind (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

Lemma staged_split_import_bind_inv {X Y} (tree : orec template_request template_response X)
    (k : X -> orec template_request template_response Y) result :
  exec (orec_bind tree k) result -> exists x, exec tree x /\ exec (k x) result.
Proof.
  apply (@template_backend_import_bind_inv (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

(** The staged reader supplies a backend; all local-model laws are shared
    with conversion over completed environments. *)
Definition staged_split_local_model : template_local_model (staged_completed_view ds) universes :=
  @template_backend_local_model (staged_completed_view ds) universes
    (staged_split_backend ds universes).
End StagedLocalModel.

(** * TemplateStagedReaders *)
Set Default Goal Selector "1".
(** Telescope reading over staged declarations. The computation traverses
    raw Template types; annotated telescopes and typing witnesses occur only
    in the proofs. In particular, pending inductives need no elimination
    permission to read their fully applied type. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICLiftSubst PCUICContextSubst PCUICAnnotatedSpine PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICUnivSubst.
Import PCUICAlphaAdmissible PCUICCtxInst.
Import PCUICNormalSound.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionPartialProofs TemplateConversionVerdicts TemplateConversionTwoContexts PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionInferenceSoundness
  TemplateConversionEnvironment TemplateConversionBlock TemplateConversionGlobalSoundness
  TemplateConversionTelescope TemplateConversionLocalModel
  TemplateConversionPartialGraph TemplateConversionPartialInference
  TemplateConversionPartialReduction TemplateConversionPartialPrefixes.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section LocalTelescope.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.
Local Abbreviation exec := template_local_exec.

Lemma template_generic_apply_type_prefix Γ A B args C
    (nonempty : args <> [])
    (prefix : forall H, template_local_call (request_whnf Γ B) (Some H) ->
      template_local_call (request_whnf Γ A) (Some H))
    (continued : exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ B args) (Some C)) :
  exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ A args) (Some C).
Proof.
  destruct args as [|a args]; [contradiction|]. cbn [TemplatePartial.p_apply_type] in continued |- *.
  destruct (template_generic_bind_inv declarations universes _ _ _ continued)
    as [[failed impossible]|[H [read rest]]]; [discriminate impossible|].
  destruct H; try (apply template_local_ret_inv in rest; discriminate rest).
  eapply template_generic_bind.
  - apply template_generic_head, prefix.
    exact (template_generic_call_inv declarations universes (request_whnf Γ B) _ read).
  - exact rest.
Qed.

Lemma template_generic_apply_telescope tel : forall s T σ args C Γ,
  template_source_telescope tel s T σ args = Some C ->
  exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
    (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args)) (Some (trans C)).
Proof.
  induction tel as [|[na [value|] A sa] tel ih]; intros s T σ args C Γ computed;
    destruct args as [|a args].
  all: try solve [cbn [template_source_telescope] in computed; injection computed as <-;
    template_local_constructor].
  - discriminate computed.
  - rw template_telescope_product_cons.
    cbn [mkProd_or_LetIn subst0 subst trans].
    eapply template_generic_apply_type_prefix; [discriminate| |].
    + intros H exposed. apply template_generic_whnf_let. exact exposed.
    + change (exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
        (Ast.subst0 [trans (subst0 σ value)] (trans (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))))
        (map trans (a :: args))) (Some (trans C))).
      rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [subst0 σ value] 0).
      rw /subst1 -(subst_app_simpl [subst0 σ value] σ 0).
      exact (ih s T (subst0 σ value :: σ) (a :: args) C Γ computed).
  - rw template_telescope_product_cons.
    cbn [mkProd_or_LetIn subst0 subst trans map].
    eapply template_generic_apply_type_cons.
    + apply template_generic_whnf_leaf; exact I.
    + rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [a] 0).
      rw /subst1 -(subst_app_simpl [a] σ 0).
      exact (ih s T (a :: σ) args C Γ computed).
Qed.

(** The typed telescope theorem has no search bound. Its annotated result is
    hidden in [Prop], and the actual reader executes directly on the erasure. *)
Lemma template_generic_typed_telescope {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ tel s T args
    (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
    (sorted : Σ ⨾ Γ ⊢ it_mkProd_or_LetIn tel s T : tSort (it_sort_of_prod tel s)) :
  exists C,
    ∥ Σ ⨾ Γ ⊢ C ≡ subst0 (ctx_inst_sub arguments) T : tSort s ∥ /\
    exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
      (trans (it_mkProd_or_LetIn tel s T)) (map trans args)) (Some (trans C)).
Proof.
  pose proof (made := ctx_inst_sub_spec arguments).
  destruct (template_source_telescope_total (List.rev tel) s T [] args _ made) as [C computed].
  exists C. split.
  - constructor. apply (template_source_telescope_conversion wfΣ (List.rev tel) s T [] args _ C Γ).
    + now rw subst_telescope_empty.
    + exact made.
    + exact computed.
    + now rw rev_involutive subst_empty.
  - pose proof (applied := template_generic_apply_telescope (List.rev tel) s T [] args C Γ computed).
    now rw rev_involutive subst_empty in applied.
Qed.
End LocalTelescope.

Section StagedReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (universes : template_universe_comparison).
Let declarations := staged_completed_view ds.
Local Instance staged_model : template_local_model declarations universes :=
  staged_split_local_model ds universes.
Let body := staged_split_step ds universes.

Lemma staged_declared_constant kn cb : declared_constant Σ kn cb ->
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb)).
Proof.
  intro declared. unfold declarations. rw staged_completed_view_lookup.
  apply (staged_constant_translation _ _ _ _ translated).
  exact (declared_constant_to_gen (wfΣ := wfΣ) declared).
Qed.

(** Both directions of the constant translation, as the quotient lemmas of
    the Template step read them. *)
Lemma staged_constants_translated : template_constants_translated Σ declarations.
Proof.
  split; [exact staged_declared_constant|].
  intros c cb lookup. unfold declarations in lookup. rw staged_completed_view_lookup in lookup.
  pose proof (related := staged_lookup_translation _ _ c translated).
  unfold staged_completed_lookup in lookup.
  destruct (lookup_global _ c) as [d|] eqn:found; destruct (staged_lookup ds c) as [[raw|sig]|];
    try contradiction; try discriminate lookup.
  injection lookup as e. subst raw.
  destruct d as [d'|m].
  - exists d'. split; [apply declared_constant_from_gen; exact found|].
    inversion related; subst. match goal with H : trans_global_decl _ _ = Some _ |- _ =>
      cbn in H; now injection H end.
  - exfalso. inversion related; subst. match goal with H : trans_global_decl _ _ = Some _ |- _ =>
      cbn in H; destruct (trans_minductive_body c m); discriminate H end.
Qed.

Lemma staged_delta_prefix Γ kn cb value inst :
  declared_constant Σ kn cb -> cb.(cst_body) = Some value ->
  template_generic_prefix declarations universes (trans_local Γ)
    (trans (tConst kn inst)) (trans value@[inst]).
Proof.
  intros declared defined result execution. rw trans_subst_instance in execution.
  eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
  - exact (staged_declared_constant _ _ declared).
  - unfold trans_constant_body. cbn. rw defined. reflexivity.
  - exact execution.
Qed.

Lemma staged_bare_constructor_reader Γ ind k inst md id cd
    (declared : declared_constructor Σ (ind,k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  graph body (split_local (request_infer Γ (Ast.tConstruct ind k inst)))
    (Some (trans cd.(cstr_type)@[inst])).
Proof.
  pose proof (source := declared_constructor_to_gen (wfΣ := wfΣ) declared).
  destruct (staged_constructor_translation _ _ _ _ _ _ _ translated
    (proj1 (proj1 source)) (proj2 (proj1 source)) (proj2 source)) as [rmd [block found]].
  unfold graph. cbn [body staged_split_step staged_whnf_graph TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.p_infer_step].
  rw staged_completed_view_constructor found. cbn [option_map fst snd].
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
  rw (template_constructor_type_restored ind inst md rmd cd block consistent).
  constructor.
Qed.

(** These witnesses are existential propositions: neither their annotated
    result nor the source typing derivation becomes part of the executable
    reader. *)
Definition staged_reader_complete Γ t : Prop :=
  exists T, ∥ Σ ⨾ Γ ⊢ t : T ∥ /\
    graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans T)).

Theorem staged_inductive_reader_total Γ ind inst args A
    (typed : Σ ⨾ Γ ⊢ tInd ind inst args : A) :
  staged_reader_complete Γ (tInd ind inst args).
Proof.
  destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent) as [telescopeWf sortWf].
  pose proof (bodySorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
    (subst_instance inst id.(ind_sort)) telescopeWf sortWf).
  pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
  destruct (template_generic_typed_telescope declarations universes (model := staged_model)
    wfΣ Γ _ _ _ args instances aritySorted) as [X [[types] applied]].
  change (convSpec0 typing Σ Γ  X (tSort (subst_instance inst id.(ind_sort)))
    (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
  assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists X. split.
  - constructor. eapply type_Conv; [exact original|exact (conv_typing wfΣ _  _ _ _ types).1|now apply conv_Sym].
  - cbn [trans]. eapply (template_generic_infer_mkApps declarations universes (model := staged_model)).
    + apply staged_split_value_graph.
      exact (staged_split_inductive_reader Σ wfΣ ds translated universes _ _ _ _ _ declared).
    + rw (template_inductive_arity wfΣ declared). exact applied.
Qed.

Corollary staged_inductive_reader_value Γ ind inst args A
    (typed : Σ ⨾ Γ ⊢ tInd ind inst args : A) :
  exists T, ∥ Σ ⨾ Γ ⊢ tInd ind inst args : T ∥ /\
    staged_split_run ds universes
      (split_local (request_infer (trans_local Γ) (trans (tInd ind inst args)))) ↦ Some (trans T).
Proof.
  destruct (staged_inductive_reader_total _ _ _ _ _ typed) as [T [checked execution]].
  exists T. split; [exact checked|now apply staged_split_graph_value].
Qed.
Theorem staged_constructor_reader_total Γ ind k inst args A
    (typed : Σ ⨾ Γ ⊢ tConstruct ind k inst args : A) :
  staged_reader_complete Γ (tConstruct ind k inst args).
Proof.
  destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
  pose proof (bodySorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
  pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
  destruct (template_generic_typed_telescope declarations universes (model := staged_model)
    wfΣ Γ _ _ _ args instances aritySorted) as [X [[types] applied]].
  rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
  assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists X. split.
  - constructor. eapply type_Conv;
      [exact original|exact (conv_typing wfΣ _  _ _ _ types).1|now apply conv_Sym].
  - cbn [trans]. eapply (template_generic_infer_mkApps declarations universes (model := staged_model)).
    + exact (staged_bare_constructor_reader _ _ _ _ _ _ _ declared consistent).
    + rw (template_constructor_arity wfΣ declared). exact applied.
Qed.

Corollary staged_constructor_reader_value Γ ind k inst args A
    (typed : Σ ⨾ Γ ⊢ tConstruct ind k inst args : A) :
  exists T, ∥ Σ ⨾ Γ ⊢ tConstruct ind k inst args : T ∥ /\
    staged_split_run ds universes
      (split_local (request_infer (trans_local Γ) (trans (tConstruct ind k inst args)))) ↦ Some (trans T).
Proof.
  destruct (staged_constructor_reader_total _ _ _ _ _ _ typed) as [T [checked execution]].
  exists T. split; [exact checked|now apply staged_split_graph_value].
Qed.
(** Functionality connects any successful execution to the typed result
    established above, without extracting an annotated witness. *)
Lemma staged_reader_result_sound Γ t raw :
  staged_reader_complete Γ t ->
  staged_split_run ds universes
    (split_local (request_infer (trans_local Γ) (trans t))) ↦ Some raw ->
  exists T, ∥ Σ ⨾ Γ ⊢ t : T ∥ /\ trans T = raw.
Proof.
  intros [T [typed complete]] execution.
  pose proof (same := graph_functional body _ _ _ complete
    (staged_split_value_graph _ _ _ _ execution)).
  injection same as same. exists T. split; assumption.
Qed.
End StagedReaders.

(** Constructor checking uses this exact provisional environment: only the
    completed prefix needs an ordinary erasure. The new block is represented
    by signatures, with no manufactured elimination permissions. *)
Corollary arities_inductive_reader_value {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) raw kn md
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some raw)
    (wfAr : wf (arities_env Σ kn md)) universes Γ ind inst args A
    (typed : arities_env Σ kn md ⨾ Γ ⊢ tInd ind inst args : A) :
  exists T, ∥ arities_env Σ kn md ⨾ Γ ⊢ tInd ind inst args : T ∥ /\
    staged_split_run (stage_arities raw kn (trans_mutual_signature md)) universes
      (split_local (request_infer (trans_local Γ) (trans (tInd ind inst args)))) ↦ Some (trans T).
Proof.
  exact (staged_inductive_reader_value wfAr _
    (stage_arities_translation Σ raw kn md translated) universes _ _ _ _ _ typed).
Qed.

(** * TemplateStagedReduction *)
Set Default Goal Selector "1".
(** Head-reduction simulation over staged declarations. A pending signature
    can be read, but completed case metadata requires evidence of elimination
    permission or an actual constructor. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICEquality PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation PCUICAnnotatedCumulTyping PCUICConversionBoundary.
Import PCUICNormalSound PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionVerdicts TemplateConversionHeadRanks TemplateConversionTwoContexts TemplateCheckCompleteness TemplateConversionEnvironmentModel.
Import PCUICAnnotatedProjection.
Import PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionAgreements TemplateConversionOrigins PCUICCertifiedComparisonOrder PCUICCertifiedHeadComputation TemplateConversionSimulations.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Import TemplateConversionTranslation TemplateConversionCase TemplateConversionContexts
  TemplateConversionEnvironment TemplateConversionLocalModel TemplateConversionPartialGraph
  TemplateConversionPartialReduction TemplateConversionPartialSimulation
  TemplateConversionPartialPrefixes TemplateConversionHeadOrder.
Import TemplateConversionSingleton TemplateConversionPartialOrder TemplateConversionPartialTypes
  TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionHeadOrder
  TemplateConversionApplication TemplateConversionHeadProgress TemplateConversionTypeHeadShape
  TemplateConversionPartialEndpoint TemplateConversionHeadReduction.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Section StagedReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (universes : template_universe_comparison).
Let declarations := staged_completed_view ds.
Context `{model : template_local_model declarations universes}.

Lemma staged_declared_eliminable_inductive ind md id
    (declared : declared_inductive Σ ind md id) (eliminable : id.(ind_kelim) <> None) :
  exists rmd rid,
    (trans_minductive_body ind.(inductive_mind) md = Some rmd /\
     trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) /\
    template_inductive declarations ind = Some (rmd, rid).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
  destruct (staged_eliminable_translation _ _ _ _ _ translated (proj1 source) (proj2 source) eliminable)
    as [rmd [rid [block [body lookup]]]].
  exists rmd, rid. split; [exact (conj block body)|].
  unfold declarations. now rw staged_completed_view_inductive.
Qed.

Lemma staged_declared_constructor_inductive ind k md id cd
    (declared : declared_constructor Σ (ind, k) md id cd) :
  exists rmd rid,
    (trans_minductive_body ind.(inductive_mind) md = Some rmd /\
     trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) /\
    template_inductive declarations ind = Some (rmd, rid).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
  destruct (staged_constructor_translation _ _ _ _ _ _ _ translated (proj1 source) (proj2 source) (proj2 declared))
    as [rmd [block constructor]].
  cbn [fst snd] in constructor. unfold staged_constructor in constructor.
  destruct (staged_completed_inductive ds ind) as [[rm ri]|] eqn:lookup; [|discriminate].
  destruct (staged_completed_inductive_lookup _ _ _ _ _ translated lookup)
    as [md' [id' [global [position [block' body]]]]].
  change (lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id) in source.
  rw (proj1 source) in global. injection global as <-.
  rw (proj2 source) in position. injection position as <-.
  exists rm, ri. split; [exact (conj block' body)|].
  unfold declarations. now rw staged_completed_view_inductive.
Qed.

(** The source interface exposes only capabilities justified by source
    evidence. A missing completed lookup is never an eta record. *)
Definition staged_environment_view : template_environment_view Σ declarations.
Proof.
  constructor.
  - intros. eapply staged_declared_constant; eassumption.
  - exact staged_declared_eliminable_inductive.
  - exact staged_declared_constructor_inductive.
  - intros ind md id declared nonrecord.
    unfold declarations. rw staged_completed_view_inductive.
    destruct (staged_completed_inductive ds ind) as [[rmd rid]|] eqn:lookup; [|reflexivity].
    destruct (staged_completed_inductive_lookup _ _ _ _ _ translated lookup)
      as [md' [id' [global [position [block one]]]]].
    pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
    change (lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind) = Some (InductiveDecl md) /\
      nth_error md.(ind_bodies) ind.(inductive_ind) = Some id) in source.
    rw (proj1 source) in global. injection global as <-.
    rw (proj2 source) in position. injection position as <-.
    rw (TemplateConversionRecordTelescope.template_translated_eta_record _ _ _ _ _ _ one).
    exact nonrecord.
Qed.

Definition staged_source_reader :
    template_split_source_reader Σ declarations universes (staged_split_backend ds universes).
Proof.
  constructor. intros Γ ind inst md id declared.
  exact (staged_split_value_graph ds universes _ _
    (staged_split_inductive_reader Σ wfΣ ds translated universes Γ ind inst md id declared)).
Qed.

Lemma staged_typed_case_eliminable Γ ci p c brs T md id
    (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : T)
    (declared : declared_inductive Σ ci.(ci_ind) md id) : id.(ind_kelim) <> None.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [actual [returned [scrutinee [side branches]]]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) actual)) as [-> ->].
  destruct side. intro absent. rw absent in allowed_elim. discriminate allowed_elim.
Qed.

Lemma staged_case_congruence Γ ci p c c' brs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (eliminable : id.(ind_kelim) <> None) (relevant : id.(ind_relevance) = Relevant)
    (prefix : template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c')) :
  template_generic_prefix declarations universes (trans_local Γ)
    (trans (tCase ci p c brs)) (trans (tCase ci p c' brs)).
Proof.
  destruct (staged_declared_eliminable_inductive _ _ _ declared eliminable)
    as [rawmd [rawid [[block raw] lookup]]].
  apply template_generic_prefix_relevant_case with (md := rawmd) (id := rawid).
  - exact lookup.
  - rw (template_translated_relevance _ _ _ _ _ _ raw). exact relevant.
  - exact prefix.
Qed.

Lemma staged_typed_case_congruence Γ ci p c c' brs md id T
    (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : T)
    (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
    (prefix : template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c')) :
  template_generic_prefix declarations universes (trans_local Γ)
    (trans (tCase ci p c brs)) (trans (tCase ci p c' brs)).
Proof.
  apply (staged_case_congruence Γ ci p c c' brs md id declared).
  - exact (staged_typed_case_eliminable Γ ci p c brs T md id typed declared).
  - exact relevant.
  - exact prefix.
Qed.

Theorem staged_contraction_prefix Γ t u (step : template_head_contraction Σ Γ t u) :
  template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
  destruct step.
  - apply template_partial_simulate_rel. rw e. cbn. now rw e0.
  - intros result execution. rw trans_subst_instance in execution.
    eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
    + exact (staged_declared_constant wfΣ ds translated _ _ d).
    + unfold trans_constant_body. cbn. rw e. reflexivity.
    + exact execution.
  - apply template_partial_simulate_zeta.
  - exact (template_partial_simulate_beta declarations universes Γ
      na sa sb A B na' sa' sb' A' B' body a []).
  - eapply template_partial_simulate_cofix_projection. exact e.
  - apply template_partial_simulate_projection. exact e.
  - apply template_partial_simulate_string.
Qed.

Theorem staged_contractions_prefix Γ t u (trace : template_head_contractions Σ Γ t u) :
  template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
  induction trace.
  - apply template_generic_prefix_refl.
  - eapply template_generic_prefix_trans; [apply staged_contraction_prefix; exact t0|exact IHtrace].
Qed.

Lemma staged_iota Γ ci p c brs md id cd br k inst args result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev md.(ind_params)@[p.(puinst)]))
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (instances : template_masked_compare universes ci.(ci_ind) inst p.(puinst) = Some true)
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans c))
   (Some (trans (tConstruct ci.(ci_ind) k inst args))))
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) result.
Proof.
 destruct (staged_declared_constructor_inductive _ _ _ _ _ (conj declared constructor)) as [rawmd [rawid [[block raw] lookup]]].
 apply template_generic_whnf_case.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw lookup (template_translated_relevance _ _ _ _ _ _ raw) relevant.
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
 cbn [template_erased_predicate]. rw ReflectEq.eqb_refl.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances nth_error_map branch /=.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) nth_error_map constructor /=.
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
 destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
 rw computed /=. unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
 rw reduct. apply template_generic_head. exact reduced.
Qed.

Theorem staged_typed_iota
 {Γ ci p brs md id br k inst args T} result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : T)
 (instances : template_masked_compare universes ci.(ci_ind) inst p.(puinst) = Some true)
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ)
   (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs))) result.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof (proj1 constructor) as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
 { destruct side. assumption. }
 destruct branches as [size branches].
 pose proof (shape := (All2i_nth_error branches (proj2 constructor) branch).1).
 eapply staged_iota; [exact declared|exact relevant|exact (proj2 constructor)|exact branch|
   exact shape|exact consistent|exact parameters|exact arity|exact instances| |exact reduced].
 apply template_partial_simulate_constructor.
Qed.
Theorem staged_singleton_simulation Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : T) guard result
 (compared : template_local_call (request_compare (trans_local (D.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (D.ic_left d)) (trans (D.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (D.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl) && guard) eqn:answer.
 - apply Bool.andb_true_iff in answer as [fields accepted].
   subst guard.
   destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:same.
   + change (eqb (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = true) in same.
     apply ReflectEq.eqb_eq in same. rw -same. exact (continued eq_refl).
   +
     apply template_generic_whnf_case.
     destruct (staged_declared_eliminable_inductive _ _ _ d.(D.ic_declared)
       (staged_typed_case_eliminable Γ ci p c brs T _ _ typed d.(D.ic_declared)))
       as [rawmd [rawid [[block metadata] lookup]]].
     pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
     unfold TemplatePartial.p_case_step.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
       (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
       d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
     cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw (template_singleton_motive_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
     rw (template_singleton_branch_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     eapply template_generic_bind.
     * apply template_generic_compare.
       unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.syntax_equal.
       rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
       exact compared.
     * rw template_constructor_proof_fields fields. cbn.
       unfold TemplatePartial.p_singleton_finish.
       cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
       destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
       rw trans_local_length in computed.
       unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
       rw trans_local_length computed reduct.
       change (eqb_template_term (trans (D.ic_reduct d))
         (Ast.tCase ci (template_erased_predicate p) (trans c)
           (map template_erased_branch brs)) = false) in same.
       rw raw_branches in same.
       rw same. apply template_generic_head. exact (continued eq_refl).
 - apply template_generic_whnf_case.
   destruct (staged_declared_eliminable_inductive _ _ _ d.(D.ic_declared)
       (staged_typed_case_eliminable Γ ci p c brs T _ _ typed d.(D.ic_declared)))
     as [rawmd [rawid [[block metadata] lookup]]].
   pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
     (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
     d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
   cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw (template_singleton_motive_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
   rw (template_singleton_branch_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   eapply template_generic_bind.
   + apply template_generic_compare.
     unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.syntax_equal.
       rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
     exact compared.
   + rw template_constructor_proof_fields answer.
     pose proof (shape := f_equal trans
       (f_equal (fun branches => tCase ci p c branches) d.(D.ic_one_branch))).
     rw shape. template_local_constructor.
Qed.

Corollary staged_certified_singleton Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) guard result
 (compared : template_local_call (request_compare (trans_local (C.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (C.ic_left d)) (trans (C.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(C.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (C.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 exact (staged_singleton_simulation Γ ci p c brs _
   (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   guard result compared continued).
Qed.
Section Ranked.
Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Let local_type_agreement (p : template_type_origin (Σ := Σ)) : Prop :=
 template_local_call (template_partial_type_request p)
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison p))).

Theorem staged_ranked_singleton_step Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 w (rest : C.whred Σ Γ (C.ic_reduct d) w)
 (stop : C.whnf Σ Γ w) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := w; head_task_red := C.dn_red_step Σ Γ _ _ w
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr nparams left right equal params) rest;
      head_task_stop := stop |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 (forall Δ t (query : template_head_task (Σ := Σ) Δ t),
    template_partial_obligation_lt (partial_evaluation (task_head Δ t query))
      (partial_evaluation parent) ->
    forall A, Σ ⨾ Δ ⊢ t : A -> template_local_call (request_whnf (trans_local Δ) (trans t))
      (Some (trans query.(head_task_end)))) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) (Some (trans w)).
Proof.
 cbn zeta. intros earlier_comparisons earlier_heads.
 pose proof (compared := earlier_comparisons _
   (template_partial_step_guard_lower wfΣ Γ ci p c brs d nl nr left right equal nparams params w rest stop)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ _ left right)
   (normal_case_guard_comparison _ _ _ _ equal) in compared.
 replace (Some (trans w)) with
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && true then Some (trans w)
    else Some (trans (tCase ci p c brs)))
   by (rw (normal_case_guard_fields _ _ _ _ equal); reflexivity).
 apply (staged_certified_singleton Γ ci p c brs d true (trans w) compared).
 intro accepted.
 pose (query := ({| head_task_end := w; head_task_red := rest; head_task_stop := stop |}
   : template_head_task (Σ := Σ) Γ (C.ic_reduct d))).
 eapply (earlier_heads Γ (C.ic_reduct d) query).
 - apply template_partial_evaluation_lower, template_head_reduct_smaller.
 - exact (template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison d.(C.ic_case_typing)
     (C.dn_iota_irrel Σ Γ ci p c brs d nl nr nparams left right equal params)).
Qed.

Theorem staged_ranked_singleton_stop Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := tCase ci p c brs; head_task_red := red;
      head_task_stop := C.dn_whnf_ne Σ Γ _
        (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr nparams left right different params) |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (tCase ci p c brs))).
Proof.
 cbn zeta. intro earlier.
 pose proof (compared := earlier _
   (template_partial_stuck_guard_lower wfΣ Γ ci p c brs d nl nr left right different nparams params red)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ _ left right) in compared.
 pose proof (run := staged_certified_singleton Γ ci p c brs d
   (normal_form_eqb Σ nl nr) (trans (tCase ci p c brs)) compared
   ltac:(intro accepted; change (normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) in accepted;
     rw different in accepted; discriminate)).
 now destruct (constructor_fields_are_proofs d.(C.ic_cdecl) && normal_form_eqb Σ nl nr) in run.
Qed.
End Ranked.
End StagedReduction.

Section StagedEndpoints.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Let declarations := staged_completed_view ds.
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Context `{model : template_local_model declarations universes}.

Lemma staged_quot_complete : template_quot_complete declarations universes.
Proof.
  intros kn cb found quot. unfold declarations in found. rw staged_completed_view_lookup in found.
  destruct (staged_completed_lookup_translation _ _ _ _ translated found) as [d [look erased]].
  destruct d as [d|m]; cbn [trans_global_decl] in erased; [|destruct (trans_minductive_body kn m); discriminate].
  injection erased as <-.
  unfold template_quot_registered.
  change (template_quot_names universes) with (pcuic_quots_of Σ.1.(PCUICEnvironment.declarations)).
  apply (pcuic_quot_registered_of_lookup _ _ _ look).
  cbn [trans_constant_body Ast.Env.cst_quot] in quot. exact quot.
Qed.

Theorem staged_certified_neutral_endpoint j (cert : C.certified_derivation Σ j) :
 template_partial_neutral_endpoint_statement j cert.
Proof.
 induction cert; cbn [template_partial_neutral_endpoint_statement] in *; try exact I.
 - intros ready T typed hr. clear ready. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   apply template_generic_whnf_assumption with (d := trans_decl decl).
   + unfold trans_local. now rw nth_error_map selected.
   + change (option_map trans decl.(decl_body) = None). now rw empty.
 - intros ready T typed hr.
   exact (template_partial_endpoint_constant wfΣ staged_quot_complete Γ c u decl (staged_declared_constant wfΣ ds translated c decl d) d e).
 - intros ready T typed hr.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   destruct (IHcert child_ready _ (annotated_app_head typed)
     (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj typed hr)) as [bare spine].
   change (template_partial_neutral_endpoint Γ (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_partial_neutral_endpoint. rw trans_mkApps. cbn [map aa_arg]. split.
   + apply (spine e [trans a]). intro completes.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_nil _ (template_spine_completes_app na sA sB A B f a [] plain completes)) end.
   + intros nonfix args incomplete. rw AstUtils.mkApps_app. apply (spine e (trans a :: args)).
     intro completes. apply incomplete.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_app na sA sB A B f a args plain completes) end.
 - intros ready U typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready T t (template_case_scrutinee_relevant wfΣ hInj hNorm d e typed t))).
   destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ d
     (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed d))
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_case_stuck; [exact lookup| |exact bare|exact parts|].
   + rw (template_translated_relevance _ _ _ _ _ _ raw). exact e.
   + destruct h; try contradiction; exact I.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   pose proof (compared := ready _ _ _ _ _ _ cert1 cert2
     ltac:(change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2 + csize cert3)); lia)).
   pose proof (run := staged_certified_singleton wfΣ ds translated universes Γ ci p c brs d _
     (trans (tCase ci p c brs)) compared
     ltac:(intro accepted; unfold normal_case_guard in e; congruence)).
   unfold normal_case_guard in e. now rw e in run.
 - intros ready T typed hr. subst brs. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ d
     (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed d))
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ raw) e.
   assert (empty : rawid.(Ast.Env.ind_ctors) = []).
   { rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) e0. reflexivity. }
   rw empty. template_local_constructor.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready _ scrutinee
     (PCUICErasureNormalDeterminism.projection_record_relevant wfΣ hNorm hInj typed hr))).
   eapply template_generic_whnf_projection; [exact bare|].
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_projection_stuck; [exact parts|].
   destruct h; try contradiction; exact I.
 - intros ready T typed hr.
   change (template_partial_neutral_endpoint Γ (mkApps (tFix mfix idx) [])).
   apply template_partial_endpoint_fix. apply template_generic_whnf_leaf. exact I.
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   apply template_generic_application_fix_short with (rarg := narg) (value := trans fn).
   + rw trans_unfold_fix e. reflexivity.
   + rw -map_map nth_error_map e0. reflexivity.
 - intros ready T typed hr.
   change (template_partial_endpoint_guards (S (csize cert))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj hNorm typed e selected argument sorted).
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   apply template_partial_endpoint_fix. rw trans_mkApps. apply template_partial_fix_spine_stop.
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans annot.(aa_arg))).
   { now rw nth_error_map selected. }
   destruct (relevance_of_sort annot.(aa_sdom)) eqn:sort_rel.
   + pose proof (bare := proj1 (IHcert child_ready _ argument (template_sorted_relevant sorted sort_rel))).
     pose proof (shape := template_certified_neutral_type_head _ _ cert).
     unfold template_supported_type_head in shape.
     destruct (AstUtils.decompose_app (trans annot.(aa_arg))) as [h fields] eqn:parts.
     rw parts in shape. cbn [fst] in shape.
     assert (blocked : template_local_exec
       (TemplatePartial.p_application_step declarations universes (trans_local Γ)
         (Ast.tFix (map template_erased_definition mfix) idx)
         (map (fun a => trans a.(aa_arg)) args))
       (Some (Ast.mkApps (Ast.tFix (map template_erased_definition mfix) idx)
         (firstn narg (map (fun a => trans a.(aa_arg)) args) ++ trans annot.(aa_arg) ::
           skipn (S narg) (map (fun a => trans a.(aa_arg)) args))))).
     { eapply template_generic_application_fix_stuck.
       - rw trans_unfold_fix e. reflexivity.
       - exact raw_selected.
       - exact relevance.
       - exact bare.
       - exact parts.
       - destruct h; try contradiction; exact I. }
     rw -(template_spine_selected_split _ _ _ raw_selected) in blocked. exact blocked.
   + eapply template_generic_application_fix_irrelevant; [|exact raw_selected|exact relevance].
     rw trans_unfold_fix e. reflexivity.
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   eapply template_generic_application_fix_irrelevant.
   + rw trans_unfold_fix e. reflexivity.
   + now rw nth_error_map e0.
   + exact (template_typed_fix_relevance wfΣ hInj hNorm typed e e0 t i).
 (** The eliminators stuck on their matched node are bodyless constant spines,
     which the Template weak head step leaves untouched. *)
 - intros ready T typed hr. quot_stuck_endpoint (template_partial_endpoint_quot_stuck wfΣ hInj hNorm staged_quot_complete (staged_constants_translated wfΣ ds translated)) typed cert IHcert ready wfΣ hNorm hInj.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant wfΣ hInj hNorm staged_quot_complete (staged_constants_translated wfΣ ds translated)) typed.
 - intros ready T typed hr. exfalso.
   refine (PCUICErasureNormalDeterminism.quot_ind_relevant_absurd wfΣ hNorm hInj _ _ typed hr); eassumption.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant wfΣ hInj hNorm staged_quot_complete (staged_constants_translated wfΣ ds translated)) typed.
Qed.

(** A sorted arity is a relevant type: its sort is a product sort ending in
    the successor of a sort. *)
Lemma staged_arity_nonproof B : forall Γ s sT, arity_concl B = Some s ->
 Σ ⨾ Γ ⊢ B : tSort sT -> Sort.is_sprop sT = false.
Proof.
 induction B; intros Γ s0 sT concl typed; cbn [arity_concl] in concl; try discriminate concl.
 - match type of typed with typing _ _ (tSort ?k) _ =>
     assert (wfs : wf_sort Σ k)
       by exact (PCUICWfUniverses.typing_sort_wf wfΣ typed) end.
   rw (PCUICNormalComplete.sort_is_prop_unique wfΣ hNorm hInj typed
     (type_Sort Σ Γ _ (typing_wf_local typed) wfs)).
   match goal with |- Sort.is_sprop (Sort.super ?k) = false => destruct k; reflexivity end.
 - pose proof (PCUICTelescopeWf.inversion_Prod_codom typed) as cod.
   rw (PCUICNormalComplete.sort_is_prop_unique wfΣ hNorm hInj typed
     (type_Prod _ _ _ _ _ _ _ (PCUICAnnotatedSpine.annotated_prod_decl typed) cod)).
   match goal with |- Sort.is_sprop (Sort.sort_of_product ?a ?b) = false =>
     transitivity (Sort.is_sprop b); [destruct a, b; reflexivity|] end.
   exact (IHB2 _ _ _ concl cod).
Qed.

Lemma staged_arity_relevant B Γ s sT : arity_concl B = Some s ->
 Σ ⨾ Γ ⊢ B : tSort sT -> is_relevant typing Σ Γ B.
Proof.
 intros concl typed. exists sT. split; [exact typed|constructor].
 pose proof (staged_arity_nonproof B _ _ _ concl typed) as e.
 destruct sT; cbn in e |- *; first [reflexivity|discriminate e].
Qed.

(** The weak head normal form of an arity lift is the lift of one, and its
    function is typed at the stored arity, a relevant type; so the statement
    is proved by induction on the size of the certificate. *)
Lemma staged_certified_whnf_endpoint_bounded n : forall Γ t (normal : C.whnf Σ Γ t),
 csize normal <= n ->
 template_partial_endpoint_guards (S (csize normal)) -> forall T,
 Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
 induction n as [n IH] using Wf_nat.lt_wf_ind.
 intros Γ t normal bound ready T typed relevant.
 depelim normal.
 all: try solve [apply template_generic_whnf_leaf; exact I].
 all: try solve [match goal with |- context [trans (tPrim ?q)] => destruct q as [? []] end; apply template_generic_whnf_leaf; exact I].
 - assert (child_ready : template_partial_endpoint_guards (csize normal)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   exact (proj1 (staged_certified_neutral_endpoint _ normal child_ready T typed relevant)).
 - apply template_generic_whnf_atomic_spine. exact I.
 - apply template_generic_whnf_atomic_spine. exact I.
 - rw trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
 (** A lift translates to its code, which is typed at a sort and so relevant. *)
 - change (trans (tUp s s' A)) with (trans A).
   assert (child_ready : template_partial_endpoint_guards (csize normal)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   pose proof (code := PCUICErasureNormalDeterminism.up_code_typing typed).
   exact (proj1 (staged_certified_neutral_endpoint _ normal child_ready _ code
     (PCUICErasureNormalDeterminism.sort_relevant wfΣ code))).
 - change (trans (tUp s s' (tInd i u args))) with (trans (tInd i u args)).
   cbn [trans]. rw ?trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
 (** An arity lift translates to its function. *)
 - match goal with |- context [trans (tUpA ?T0 ?s0 ?f0)] =>
     change (trans (tUpA T0 s0 f0)) with (trans f0) end.
   destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sA & sB & A & B & s & sT & sU & eT & hf & hT & hc & _).
   subst.
   assert (rel : is_relevant typing Σ Γ (tProd na sA sB A B)).
   { exact (staged_arity_relevant (tProd na sA sB A B) _ _ _ hc hT). }
   assert (child_ready : template_partial_endpoint_guards (S (csize normal))).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (S (csize normal) <= S (S (csize normal))). lia. }
   refine (IH (csize normal) _ _ _ normal (le_n _) child_ready _ hf rel).
   change (S (csize normal) <= n) in bound. lia.
Qed.

Theorem staged_certified_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : Σ ⨾ Γ ⊢ t : T) (relevant : is_relevant typing Σ Γ T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
 exact (staged_certified_whnf_endpoint_bounded _ Γ t normal (le_n _) ready T typed relevant).
Qed.

Corollary staged_contracted_endpoint Γ t u
 (trace : template_head_contractions Σ Γ t u) (normal : C.whnf Σ Γ u)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : Σ ⨾ Γ ⊢ u : T) (relevant : is_relevant typing Σ Γ T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans u)).
Proof.
 apply (staged_contractions_prefix wfΣ ds translated universes Γ t u trace).
 exact (staged_certified_whnf_endpoint Γ u normal ready T typed relevant).
Qed.
End StagedEndpoints.

(** * TemplateStagedHeadProgress *)
Set Default Goal Selector "1".
(** The retained termination order also governs head evaluation in a staged
    environment. Comparison and head hypotheses are requested only for the
    strictly smaller tasks already selected by the ordinary proof. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.
Import PCUICToTemplate.
Import TemplateConversionPartialProofs TemplateConversionComparisonRanks PCUICFixArgumentRelevance TemplateCheckCompleteness TemplateConversionTwoContexts.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound
  PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateCheckCompleteness TemplateConversionComparisonRanks.TemplateConversionRankProgress TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialCongruence TemplateConversionPartialEndpoint TemplateConversionPartialOrder TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionPartialIota TemplateConversionPartialSingleton PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section StagedHeadProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Let declarations := staged_completed_view ds.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_universes Σ).
Context `{model : template_local_model declarations universes}.

Theorem staged_wrap_reducing_case Γ w ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (typed_child : Σ ⨾ Γ ⊢ c : T)
  (ready : template_wrap_ready (Σ := Σ) w (tCase ci p c brs))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tCase ci p c brs)))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun c => typing Σ Γ c T) (fun c => template_wrap w (tCase ci p c brs)) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (tCase ci p x brs) I ready)
      (C.dn_step_case Σ Γ ci p x y brs T md id declared relevant typed step)))
    as [prefix same_length].
  intros A0 wtyped0 wrel0.
  destruct (template_wrap_typed wfΣ Γ w _ A0 wtyped0 wrel0) as [Y0 [typed_case _]].
  destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ declared
    (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed_case declared))
    as [rawmd [rawid [[block body] lookup]]].
  refine (template_partial_head_context_progress wfΣ hInj hHeads hNorm hComparison Γ c T (fun c => template_wrap w (tCase ci p c brs))
    typed_child parent inner inner_smaller prefix _ _ _ _ A0 wtyped0 wrel0).
  - now rw same_length.
  - intro equal. cbv beta. rw !template_wrap_trans.
    assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
    { now rw (template_translated_relevance _ _ _ _ _ _ body). }
    exact (template_generic_head_equal_case declarations universes (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (trans inner.(head_task_end))
      (map template_erased_branch brs) rawmd rawid lookup raw_relevant equal).
  - intros X typed scrutinee_relevant.
    destruct (template_wrap_typed wfΣ Γ w _ X typed scrutinee_relevant) as [Y [typed' relevant']].
    exact (template_case_scrutinee_relevant wfΣ hInj hNorm declared relevant typed' typed_child).
  - exact earlier.
Qed.


Lemma staged_wrap_primitive_step Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (ready : template_wrap_ready (Σ := Σ) w t)
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w t))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A typed rel.
  exact (staged_contraction_prefix wfΣ ds translated universes Γ t u contraction _
    (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w t u step ready parent earlier A typed rel)).
Qed.

Lemma staged_wrap_atom_primitive_spine Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (ready : template_wrap_ready (Σ := Σ) w (mkApps t outer))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t outer)))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (staged_wrap_primitive_step Γ w t u step contraction ready parent earlier).
  - exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w t u step (a :: outer) atom
      ltac:(discriminate) ready parent earlier).
Qed.

Local Ltac partial_primitive_spine source_step w outer ready parent earlier :=
  lazymatch type of source_step with
  | C.certified_derivation ?env (C.nj_step ?ctx ?src ?dst) =>
      let primitive := fresh "primitive" in
      assert (primitive : template_head_contraction env ctx src dst) by (econstructor; eassumption);
      exact (staged_wrap_atom_primitive_spine ctx w src dst source_step primitive eq_refl outer ready parent earlier)
  end.

Local Ltac wrap_intro w parent :=
  apply (template_partial_wrap_progress _ w _ parent);
  let X0 := fresh "X0" in let wtyped := fresh "wtyped" in let wrel := fresh "wrel" in
  intros X0 wtyped wrel;
  let X := fresh "X" in let typed := fresh "typed" in let rel := fresh "rel" in
  destruct (template_wrap_typed wfΣ _ w _ X0 wtyped wrel) as [X [typed rel]].

Theorem staged_head_step j (cert : C.certified_derivation Σ j) :
  template_partial_step_statement j cert.
Proof.
  induction cert; cbn [template_partial_step_statement] in *; try exact tt.
  all: intros w outer parent ready bounded earlier.
  all: lazymatch type of bounded with
    | certified_derivation_size _ ?step < _ => pose (source_step := step)
    end.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    exact (template_partial_simulate_beta declarations universes Γ
      na sA sB A B na' sA' sB' A' B' b a outer _ next).
  - partial_primitive_spine source_step w outer ready parent earlier.
  - assert (selected : ∑ decl, (nth_error Γ i = Some decl) * (decl.(decl_body) = Some body)).
    { clear -e. destruct (nth_error Γ i) as [decl|] eqn:found; [|discriminate e].
      cbn in e. injection e as defined. exists decl. exact (eq_refl, defined). }
    destruct selected as [decl [found defined]]. partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (staged_typed_iota wfΣ ds translated universes (Some (trans parent.(head_task_end)))
        d e e0 e1 typed (template_iota_instance_agreement wfΣ hInj hNorm typed)
        (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel)).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
        template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
      assert (guard_lower : template_task_lt (task_types _ _ _ _ guard_task)
        (task_head Γ _ parent)).
      { left. change (csize cert1 + csize cert2 < template_head_task_size parent).
        change (S (csize cert1 + csize cert2 + csize cert3) < template_head_task_size parent) in bounded. lia. }
      replace (Some (trans parent.(head_task_end))) with
        (if constructor_fields_are_proofs d.(C.ic_cdecl) && true
         then Some (trans parent.(head_task_end)) else Some (trans (tCase ci p c brs)))
        by (rw (normal_case_guard_fields _ _ _ _ e); reflexivity).
      apply (staged_certified_singleton wfΣ ds translated universes Γ ci p c brs d true
        (trans parent.(head_task_end))).
      * pose proof (compared := earlier _ guard_lower).
        change (template_local_call (request_compare (trans_local (C.ic_context d))
          (Ast.tSort Sort.type0) (Sort.super Sort.type0)
          (trans (C.ic_left d)) (trans (C.ic_right d))) (Some (normal_form_eqb Σ nl nr))) in compared.
        now rw (normal_case_guard_comparison _ _ _ _ e) in compared.
      * intro accepted. exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    pose (value := trans parent.(head_task_end)).
    change (template_local_call (request_whnf (trans_local Γ)
      (trans (mkApps (mkApps fn args) outer))) (Some value)) in next.
    change (template_local_call (request_whnf (trans_local Γ)
      (trans (mkApps (mkApps (tFix mfix idx) args) outer))) (Some value)).
    rw -mkApps_app in next.
    rewrite <- mkApps_app.
    assert (typed_flat : typing Σ Γ (mkApps (tFix mfix idx) (args ++ outer)) X).
    { rw mkApps_app. exact typed. }
    assert (inside : narg < #|args|) by (apply nth_error_Some; rw e1; discriminate).
    assert (selected : nth_error (args ++ outer) narg = Some a).
    { rw nth_error_app1; assumption. }
    assert (constructor : isConstruct_app a.(aa_arg) = true).
    { pose proof e0 as selected_constructor. unfold is_constructor in selected_constructor.
      now rw nth_error_map e1 in selected_constructor. }
    exact (template_partial_constructor_fix wfΣ hInj hNorm Γ mfix idx (args ++ outer)
      X narg fn a Targ (Some value) typed_flat e selected constructor t0 i next).
  - subst narg.
    assert (flattened : mkApps (mkApps (tFix mfix idx) (pre ++ a :: suffix)) outer =
      mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))).
    { rw -mkApps_app -app_assoc. reflexivity. }
    pose (wflattened := f_equal (template_wrap w) flattened).
    assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))))
      by (rw -flattened; exact ready).
    pose (flat_parent := template_head_task_transport wflattened parent).
    destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback].
    apply readback.
    destruct (template_wrap_fix_argument_smaller wfΣ hInj hHeads hNorm hComparison w a e eq_refl
      (Targ; (t, i)) flat_ready flat_parent) as [inner smaller].
    exact (template_partial_wrap_reducing_fix_argument wfΣ hInj hHeads hNorm hComparison Γ w mfix idx pre a (suffix ++ outer) fn Targ
      e t i flat_ready flat_parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier).
  (** The quotient steps follow the Template step: the eliminator's matched
      node is a [Quot.mk] spine, which the Template step recognizes after
      reducing it to itself, or that node reduces first. *)
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      pose (value := trans parent.(head_task_end));
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)))) (Some value)) in next;
      rw trans_mkApps in next; cbn [map aa_arg] in next;
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]) outer))) (Some value));
      rewrite <- mkApps_app;
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5; n6] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n6 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotLift,
        targ : typing _ _ (aa_arg n6) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        refine (template_partial_constructor_quot wfΣ hInj hNorm (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ c u decl QuotLift ([n1; n2; n3; n4; n5; n6] ++ outer)
          X 5 n6 mk3 n4 Tq (Some value) d kd eq_refl typed_flat eq_refl eq_refl _ _ targ rel next);
        rw spine; [exact (template_partial_quot_mk_stop wfΣ (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ mk u' decl' [mk1; mk2; mk3'] dmk kmk)
                  |exact (template_quot_mk_spine_some (staged_constants_translated wfΣ ds translated) mk u' decl' mk1 mk2 mk3' dmk kmk)]
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotLift,
      targ : typing _ _ (aa_arg ?n6) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n6) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)))
        by (rw -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison (pre := [n1; n2; n3; n4; n5]) (suffix := outer) w n6 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument wfΣ hInj hHeads hNorm hComparison (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ w c u decl QuotLift [n1; n2; n3; n4; n5] n6 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_lift_arg Σ Γ c u decl n1 n2 n3 n4 n5 (template_replace_argument n6 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      pose (value := trans parent.(head_task_end));
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)))) (Some value)) in next;
      rw trans_mkApps in next; cbn [map aa_arg] in next;
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5]) outer))) (Some value));
      rewrite <- mkApps_app;
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n5 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotInd,
        targ : typing _ _ (aa_arg n5) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        refine (template_partial_constructor_quot wfΣ hInj hNorm (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ c u decl QuotInd ([n1; n2; n3; n4; n5] ++ outer)
          X 4 n5 mk3 n4 Tq (Some value) d kd eq_refl typed_flat eq_refl eq_refl _ _ targ rel next);
        rw spine; [exact (template_partial_quot_mk_stop wfΣ (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ mk u' decl' [mk1; mk2; mk3'] dmk kmk)
                  |exact (template_quot_mk_spine_some (staged_constants_translated wfΣ ds translated) mk u' decl' mk1 mk2 mk3' dmk kmk)]
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotInd,
      targ : typing _ _ (aa_arg ?n5) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n5) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)))
        by (rw -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison (pre := [n1; n2; n3; n4]) (suffix := outer) w n5 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument wfΣ hInj hHeads hNorm hComparison (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ w c u decl QuotInd [n1; n2; n3; n4] n5 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_ind_arg Σ Γ c u decl n1 n2 n3 n4 (template_replace_argument n5 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - apply (IHcert w (mk_app_annot na sA sB A B a :: outer) parent ready).
    + change (S (csize cert) < template_head_task_size parent) in bounded.
      change (csize cert < template_head_task_size parent). lia.
    + exact earlier.
  - destruct outer as [|a outer].
    + destruct (template_wrap_case_scrutinee_smaller wfΣ w d e ready parent) as [inner smaller].
      exact (staged_wrap_reducing_case Γ w ci p c brs T mdecl idecl d e t ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + intros X0 wtyped wrel.
      destruct (template_wrap_typed wfΣ Γ w _ X0 wtyped wrel) as [X [typed rel]].
      destruct (annotated_projection_inversion typed)
        as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
      destruct (template_wrap_projection_scrutinee_smaller w ready parent) as [inner smaller].
      exact (template_partial_wrap_reducing_projection wfΣ hInj hHeads hNorm hComparison Γ w p u pars s c _ scrutinee ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The lift steps [dn_up_refl], [dn_up_up], [dn_up_prod] are invisible to
     [trans], which erases [tUp]: Template continues with the same term. A
     lift is a type, so it is never applied. *)
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* A step under a lift with distinct sorts steps the lift's code: the
     code's own step certificate runs inside the lift frame. *)
  - destruct outer as [|a outer].
    + destruct w as [[s0 s0']|]; [destruct ready as [_ []]|].
      refine (IHcert (Some (s, s')) [] parent _ _ earlier).
      * split; [assumption|cbn [mkApps template_not_up]; assumption].
      * change (S (csize cert) < template_head_task_size parent) in bounded.
        change (csize cert < template_head_task_size parent). lia.
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The lazy push of an arity lift is invisible to [trans], which erases
     the lift: Template continues with the same term. *)
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    rw trans_mkApps. rw trans_mkApps TemplateConversionSimulations.TemplateConversionReduction.trans_up_at in next. exact next.
  (* A step under an arity lift steps the lifted function, which Template
     sees as the head of the spine. *)
  - destruct (template_wrap_lift_smaller wfΣ Γ w T s' f outer ready parent) as [inner smaller].
    exact (template_partial_wrap_reducing_lift_head wfΣ hInj hHeads hNorm hComparison Γ w T s' f outer ready parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
        source_step ready parent earlier X0 wtyped wrel).
      rw ?template_wrap_trans in next |- *.
      rw TemplateNatLiteralInference.template_native_view_erasure in next.
      assert (stopped : template_local_call
        (request_whnf (trans_local Γ) (Ast.native_nat_constructor ind value))
        (Some (Ast.native_nat_constructor ind value))).
      { unfold Ast.native_nat_constructor. destruct (NatLit.pred_view value).
        - apply template_generic_whnf_atomic_spine. exact I.
        - apply template_generic_whnf_leaf. exact I. }
      pose proof (same := template_local_functional _ _ _ stopped next).
      rw -same. apply template_generic_whnf_nat.
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* A literal steps to its expansion. *)
  - partial_primitive_spine source_step w outer ready parent earlier.
Qed.

Lemma staged_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (earlier : forall child, template_task_lt child
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}) -> template_partial_head_call_progress child) :
 template_partial_head_call_progress
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}).
Proof.
 intros T typed rel.
 eapply (staged_certified_whnf_endpoint wfΣ hInj hNorm ds translated Γ t normal); [|exact typed|exact rel].
 intros Δ A B n m r left right lower.
 pose (guard_task := ({| type_task_left := left; type_task_right := right |} :
   template_type_task (Σ := Σ) Δ A B r)).
 apply (earlier (task_types Δ A B r guard_task)).
 left. exact lower.
Qed.

Theorem staged_head_body Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  destruct parent as [w red stop]. unfold C.whred in red. depelim red.
  - exact (staged_whnf_endpoint Γ t stop earlier).
  - pose proof (step_progress := staged_head_step _ red1).
    cbn [template_partial_step_statement] in step_progress.
    apply (step_progress None [] {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stop |} I); [|exact earlier].
    change (csize red1 < S (csize red1 + csize red2) + csize stop). lia.
Qed.


(** Head evaluation is discharged by the shared accessibility hypothesis.
    The hypothesis for each child is selected in the caller's own forest. *)
Theorem staged_head_body_shared Γ t (parent : template_head_task (Σ := Σ) Γ t)
 (earlier : forall child,
   template_partial_obligation_lt (partial_evaluation child)
     (partial_evaluation (task_head Γ t parent)) -> template_partial_head_call_progress child) :
 template_partial_head_call_progress (task_head Γ t parent).
Proof.
 apply staged_head_body. intros child lower.
 exact (earlier child (template_partial_evaluation_lower child _ lower)).
Qed.


Corollary staged_head_body_terminates Γ t
 (parent : template_head_task (Σ := Σ) Γ t)
 (earlier : forall child, template_task_lt child (task_head Γ t parent) ->
   template_partial_head_call_progress child) A (typed : Σ ⨾ Γ ⊢ t : A) (rel : is_relevant typing Σ Γ A) :
 template_local_run (request_whnf (trans_local Γ) (trans t))
   ↦ Some (trans parent.(head_task_end)).
Proof.
 apply template_local_graph_value.
 exact (staged_head_body Γ t parent earlier A typed rel).
Qed.

End StagedHeadProgress.

(** Specialize the generic proof to the actual staged split evaluator. The
    premise is the joint induction hypothesis on strictly smaller tasks;
    closing comparison progress remains a separate obligation. *)
Corollary staged_split_head_body_terminates {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
    Γ t (parent : template_head_task (Σ := Σ) Γ t)
    (earlier : forall child, template_task_lt child (task_head Γ t parent) ->
      template_partial_head_call_progress (model := staged_split_local_model ds (template_universes Σ)) child)
    A (typed : Σ ⨾ Γ ⊢ t : A) (rel : is_relevant typing Σ Γ A) :
  staged_split_run ds (template_universes Σ)
    (split_local (request_whnf (trans_local Γ) (trans t))) ↦ Some (trans parent.(head_task_end)).
Proof.
  apply staged_split_graph_value.
  exact (staged_head_body wfΣ hInj hHeads hNorm hComparison ds translated
    (model := staged_split_local_model ds (template_universes Σ)) Γ t parent earlier A typed rel).
Qed.

(** * TemplateStagedPrincipalReaders *)
Set Default Goal Selector "1".
(** Principal inference over staged declarations follows the existing retained
    certificate order, including cases, projections and recursive spines. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICEquality PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation PCUICAnnotatedCumulTyping PCUICConversionBoundary.
Import PCUICNormalSound PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionVerdicts TemplateConversionHeadRanks TemplateConversionTwoContexts TemplateCheckCompleteness.
Import PCUICAnnotatedProjection.
Import PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionAgreements TemplateConversionOrigins PCUICCertifiedComparisonOrder PCUICCertifiedHeadComputation TemplateConversionSimulations.
Import TemplateConversionPrincipalReaders.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Import TemplateConversionTranslation TemplateConversionCase TemplateConversionContexts
  TemplateConversionEnvironment TemplateConversionLocalModel TemplateConversionPartialGraph
  TemplateConversionPartialReduction TemplateConversionPartialSimulation
  TemplateConversionPartialPrefixes TemplateConversionHeadOrder.
Import TemplateConversionSingleton TemplateConversionPartialOrder TemplateConversionPartialTypes
  TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionHeadOrder
  TemplateConversionApplication TemplateConversionHeadProgress TemplateConversionTypeHeadShape
  TemplateConversionPartialEndpoint TemplateConversionHeadReduction.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Import PartialFixpoint.
Import TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources
  TemplateConversionCertifiedReader TemplateConversionPartialInference
  TemplateConversionPartialSimulation.

Section StagedPrincipalReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (universes : template_universe_comparison).
Let declarations := staged_completed_view ds.
Context `{local_model : template_local_model declarations universes}.
Local Abbreviation exec := (template_local_exec).

Lemma staged_infer_source_constant Γ kn cb inst :
 declared_constant Σ kn cb ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans cb.(cst_type)@[inst])).
Proof.
 intro declared. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tConst kn inst))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type))))).
 cbn [TemplatePartial.p_infer_step trans TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (staged_declared_constant wfΣ ds translated kn cb declared).
 rw trans_subst_instance. template_local_constructor.
Qed.

Lemma staged_principal_case_reader Γ ci p c brs md id T
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : T) :
 template_local_call (request_infer (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c))).
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (wfΣ := wfΣ) declared')) as [-> ->].
 destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ declared'
   (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared'))
   as [rawmd [rawid [[block metadata] lookup]]].
 apply (template_local_returns_graph
   (request_infer (trans_local Γ) (trans (tCase ci p c brs))) eq_refl).
 change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c)))).
 cbn [TemplatePartial.p_infer_step trans Ast.pinvert]. rw lookup.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_case_motive_application wfΣ declared' scrutinee side block metadata).
 template_local_constructor.
Qed.

Definition staged_principal_reader_model : template_reader_model (Σ := Σ).
Proof.
 refine {| reader_head := fun Γ t h => template_local_call
     (request_whnf (trans_local Γ) (trans t)) (Some (trans h));
   reader_infer := fun Γ f T => template_local_call
     (request_infer (trans_local Γ) (trans f)) (Some (trans T));
   reader_spine := fun Γ T args R => exec
     (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ) (trans T)
       (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)) |}.
 - intros Γ f T declared. destruct declared.
   + now apply template_partial_infer_source_rel.
   + now apply staged_infer_source_constant.
 - intros Γ T. template_local_constructor.
 - intros Γ T nb sc sd D E a args R exposed rest.
   apply template_generic_apply_type_cons with (na := nb) (dom := trans D) (cod := trans E).
   + exact exposed.
   + rw -(trans_subst E [a.(aa_arg)] 0). exact rest.
 - intros Γ na sa sb A B f a T nb sc sd D E inferred exposed.
   cbn [trans]. rw trans_subst.
   eapply template_generic_infer_mkApp; eassumption.
 - intros Γ0 p u pars s c X md id cd pd v args dp hn inf W hd hs.
   pose proof (eW := principal_trans_strip W). rw hs in eW. cbv beta in hd. rw -eW in hd.
   eapply (TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress.template_generic_infer_projection (staged_environment_view wfΣ ds translated) universes); eassumption.
 - intros. eapply staged_principal_case_reader; eassumption.
 - intros Γ defs idx decl selected.
   apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tFix defs idx))) eq_refl).
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (trans (tFix defs idx))) (Some (trans decl.(dtype)))).
   cbn [TemplatePartial.p_infer_step trans]. rw nth_error_map selected.
   template_local_constructor.
 - intros Γ h T args R inferred applied.
   rw trans_mkApps. eapply template_generic_infer_mkApps; eassumption.
Defined.
End StagedPrincipalReaders.

Section CertifiedReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let declarations := staged_completed_view ds.
Let body := staged_split_step ds universes.
Local Instance principal_staged_model : template_local_model declarations universes :=
  staged_split_local_model ds universes.
Let model := staged_principal_reader_model wfΣ ds translated universes.

(** Every recursive exposure uses a strict subcertificate in the shared
    forest. The inferred type and the retained trace are chosen together. *)
Theorem staged_certified_neutral_reader Γ f n A s
 (cert : C.deep_neutral Σ Γ f n A s) :
 {T : term & {source : template_principal_source (Σ := Σ) Γ f T &
   (Σ ⨾ Γ ⊢ f : T) *
   {W : term & {s0 : sort & principal_exposure W A s0 s *
   {trace : C.whred Σ Γ T W &
     ((Σ ⨾ Γ ⊢ T : tSort s0) * (csize trace < csize cert)) *
     (forall evidence : template_partial_evidence (Σ := Σ),
       csize cert <= comparison_forest_size evidence.1 ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_partial_evidence_lt
           (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query))
           evidence ->
         forall u, Σ ⨾ Δ ⊢ U : tSort u ->
         graph body (split_local (request_whnf (trans_local Δ) (trans U)))
           (Some (trans query.(head_task_end)))) ->
       graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T)))}}}}}.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ f n A s cert)
   as [T [source typed]].
 destruct (template_model_reader wfΣ hNorm hInj model _ cert _ source)
   as [W [s0 [ex [trace [[sorted lower] read]]]]].
 exists T, source. split; [exact typed|].
 exists W, s0. split; [exact ex|]. exists trace. split; [exact (sorted, lower)|].
 intros evidence bounded earlier.
 apply (read _ bounded). intros Δ U query smaller.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact smaller.
Qed.

Theorem staged_certified_spine_reader Γ h T args n R
 (cert : C.deep_spine Σ Γ h T args n R) evidence
 (bounded : csize cert <= comparison_forest_size evidence.1)
 (earlier : forall Δ U (query : template_head_task (Σ := Σ) Δ U),
   template_partial_evidence_lt
     (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
   forall u, Σ ⨾ Δ ⊢ U : tSort u ->
   graph body (split_local (request_whnf (trans_local Δ) (trans U)))
     (Some (trans query.(head_task_end)))) :
 orec_returns body (template_split_import
   (TemplatePartial.p_apply_type TemplatePartial.call_whnf
     (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args))) (Some (trans R)).
Proof.
 destruct (template_model_spine_reader wfΣ hNorm hInj model _ cert R
   (template_certified_spine_source _ cert)) as [same run].
 apply (run _ bounded). intros Δ U query lower.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact lower.
Qed.
End CertifiedReaders.

Import TemplateConversionPrincipalOrder.
Section Induction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
 (universes : template_universe_comparison).
Let body := staged_split_step ds universes.
Variable core_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition staged_principal_progress (request : template_principal_obligation (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => core_progress q
 | principal_read Γ f =>
     exists T, ∥ template_principal_source (Σ := Σ) Γ f T * (Σ ⨾ Γ ⊢ f : T) ∥ /\
       graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T))
 | principal_apply Γ T args =>
     exists R, ∥ template_principal_spine (Σ := Σ) Γ T args R ∥ /\
       orec_returns body (template_split_import (TemplatePartial.p_apply_type TemplatePartial.call_whnf
         (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args))) (Some (trans R))
 end.

(** Only the core comparison/evaluation cases remain obligations of the
    caller. The inference and spine cases are proved here, using the same
    recursive hypothesis that handles singleton guards. *)
Theorem staged_principal_simulation_induction
 (head_progress : forall Γ U (query : template_head_task (Σ := Σ) Γ U),
   core_progress (partial_evaluation (task_head Γ U query)) ->
   forall u, Σ ⨾ Γ ⊢ U : tSort u ->
   graph body (split_local (request_whnf (trans_local Γ) (trans U))) (Some (trans query.(head_task_end))))
 (step : forall parent evidence, template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
      template_partial_evidence_lt residual evidence -> staged_principal_progress child) ->
   core_progress parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
   staged_principal_progress request.
Proof.
 assert (progress : forall evidence request,
   template_principal_represents request evidence -> staged_principal_progress request).
 { intro evidence. induction (template_partial_evidence_well_founded evidence)
     as [evidence accessible earlier].
   intros request represented. destruct request as [parent|Γ f|Γ T args].
   - apply (step parent evidence represented). intros child residual selected lower.
     exact (earlier residual lower child selected).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (staged_certified_neutral_reader wfΣ hNorm hInj ds translated universes Γ f n A s cert)
       as [T [source [typed [W [s0 [ex [trace [[sorted smaller] read]]]]]]]].
     exists T. split; [exact (sq (source, typed))|].
     apply (read ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU. apply (head_progress Δ U query) with (u := u); [|exact typedU].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     exists A. split; [exact (sq (template_certified_spine_source _ cert))|].
     apply (staged_certified_spine_reader wfΣ hNorm hInj ds translated universes Γ h T args n A cert
       ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typed. apply (head_progress Δ U query) with (u := u); [|exact typed].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl). }
 intros request [[evidence represented]]. exact (progress evidence request represented).
Qed.
End Induction.

(** * TemplateStagedTotality *)
Set Default Goal Selector "1".
(** Typed conversion in environments containing pending arity signatures.
    The shared comparison induction is instantiated with staged head progress;
    pending declarations never acquire constructor or elimination metadata. *)
Import PCUICPrimitiveFree.
Import TemplateConversionSplitTotality TemplateConversionBackend TemplateConversionEnvironmentModel.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitInferred.
Import utils config BasicAst Universes Reflect PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete
  PCUICNormalSound PCUICToTemplate TemplateConversion TemplateConversionPartial
  TemplateConversionPartialProofs.TemplateConversionPartialOrder
  TemplateConversionOrigins.TemplateConversionTypeOrigins
  TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionTwoContexts
  TemplateConversionSplitValues.TemplateConversionTwoContextsFunctionAgreement
  TemplateConversionSplitTypes.TemplateConversionTwoContextsRecords
  TemplateConversionSplitTypes.TemplateConversionTwoContextsConstructors
  TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypes
  TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues
  TemplateConversionSplitValues.TemplateConversionTwoContextsValueReduction
  TemplateConversionSplitValues.TemplateConversionTwoContextsEtaCoverage
  TemplateConversionSplitValues.TemplateConversionTwoContextsConstructorMismatch
  TemplateConversionSplitValues.TemplateConversionTwoContextsCofixAgreement
  TemplateConversionSplitValues.TemplateConversionTwoContextsCofixSpines
  TemplateConversionSplitValues.TemplateConversionTwoContextsOpaqueValues
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch
  TemplateSyntaxEquality
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch
  PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties
  PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison Equations ssreflect
  Logic.Eqdep_dec PCUICSize TemplateConversionHeadRanks.TemplateConversionRank
  TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder
  TemplateConversionPrincipalReaders.TemplateConversionPrincipalReaderOrder
  TemplateConversionPrincipalReaders.TemplateConversionCertifiedReader PCUICCertifiedComparisonOrder
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsReader PartialFixpoint
  TemplateConversionVerdicts.TemplateConversionLocalModel
  TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel
  TemplateConversionOrigins.TemplateConversionTwoContextsGraph
  TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress
  TemplateConversionPartialProofs.TemplateConversionPartialTypes
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement
  TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeValues
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsApplications
  TemplateConversionSplitValues.TemplateConversionTwoContextsOrdinarySpines
  TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness
  TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts
  TemplateConversionSplitValues.TemplateConversionTwoContextsFixAgreement
  TemplateConversionSplitValues.TemplateConversionTwoContextsRecursiveSpines
  TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypeValues
  TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeReduction
  TemplateConversionSplitValues.TemplateConversionTwoContextsCases
  TemplateConversionSplitValues.TemplateConversionTwoContextsNeutralCoverage
  TemplateConversionSplitValues.TemplateConversionTwoContextsValueTypeReduction
  TemplateConversionSplitValues.TemplateConversionTwoContextsFunctionReduction
  TemplateConversionTwoContextsValueCoverage Partial PFix Lia TemplateConversionTwoContextsJoint
  Util PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICContextSubst PCUICClosedTyp PCUICLiftSubst PCUICSubstitution PCUICCtxInst
  PCUICTelescopeWf PCUICComputationalNormalSound
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionBlock
  TemplateConversionHeadRanks.TemplateConversionReaderPlan
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionFoundations.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionTelescope
  TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress
  TemplateConversionPartialProofs.TemplateConversionPartialReduction
  TemplateConversionPartialProofs.TemplateConversionPartialGraph
  TemplateConversionTwoContextsTotal ssrbool PCUICContextConversionTyp
  TemplateConversionTwoContextsReaderTotal.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition isconv_template_staged ds universes Γ A s t u : partial (option bool) :=
  staged_split_run ds universes (split_compare Γ A s Γ A s t u).

(** The staged pipeline is the shared one over the staged runner. *)
Definition infer_template_conversion_staged ds universes Γ t u : partial (option bool) :=
 infer_template_conversion_with (staged_split_run ds universes) Γ t u.


Section Totality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Local Abbreviation universes := (template_universes Σ).
Let declarations := staged_completed_view ds.
Local Instance staged_backend : template_split_backend declarations universes :=
  staged_split_backend ds universes.
Local Instance staged_reader : template_split_source_reader Σ declarations universes staged_backend :=
  staged_source_reader wfΣ ds translated universes.
Let environment := staged_environment_view wfΣ ds translated.
Let head_rule := staged_head_body wfΣ hInj hHeads hNorm hComparison ds translated
  (model := template_split_local_model declarations universes).
Let joint := template_split_joint_induction wfΣ hInj hHeads hNorm hComparison environment head_rule.
Let body := staged_split_step ds universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Theorem staged_value_total (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (origin_forest_supported_value (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent value)
   as [[forest represented]].
 apply (template_split_joint_value wfΣ hInj hHeads hNorm hComparison parent value).
 apply (joint
   (principal_core (partial_comparison (simulation_value parent)))).
 apply sq. exists (forest,0). split; [exact represented|reflexivity].
Qed.

Theorem isconv_template_staged_total {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (staged_value_total (origin_own_request problem) eq_refl) as [answer [computed agrees]].
 exists answer. split; [|exact agrees].
 apply staged_split_graph_value. exact computed.
Qed.

Corollary isconv_template_staged_defined {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 defined (isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u)).
Proof.
 destruct (isconv_template_staged_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.

(** No certificate is constructed by this checker at runtime. Logical deep
    normalization supplies accessibility; the returned boolean is precisely
    the certified checker's verdict. *)
Theorem isconv_template_staged_certified_agreement {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦
 Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)).
Proof.
 destruct (isconv_template_staged_total left right sorted) as [answer [computed agrees]].
 destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)
   as [accepted|error rejected]; cbn.
 - assert (same : answer = true) by (apply agrees; exact accepted). now rw -same.
 - destruct answer; [|exact computed]. exfalso. apply rejected, agrees. reflexivity.
Qed.

Corollary isconv_template_staged_iff {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 (isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some true) <->
 ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥.
Proof.
 destruct (isconv_template_staged_total left right sorted) as [answer [computed agrees]].
 split.
 - intro accepted. destruct computed as [terminates result], accepted as [_ accepts].
   apply agrees. specialize (result terminates). specialize (accepts terminates). congruence.
 - intro converted. pose proof (proj2 agrees converted) as same. now rw same in computed.
Qed.
Theorem staged_type_head_total Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 {H : term & (Σ ⨾ Γ ⊢ A ≡ H : tSort s) * C.whnf Σ Γ H *
   graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans H))}.
Proof. exact (template_backend_type_head_total wfΣ hInj hHeads hNorm hComparison environment head_rule Γ A s sorted). Qed.

Definition staged_structural_reader_complete Γ t : Type :=
 {X : term & (Σ ⨾ Γ ⊢ t : X) * graph body
   (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}.

Lemma staged_structural_reader_immediate Γ t
 (immediate : template_partial_immediate_reader (trans t))
 (shared : template_split_shared_request (split_local (request_infer (trans_local Γ) (trans t))) = true)
 (reader : template_immediate_complete Σ declarations Γ t) : staged_structural_reader_complete Γ t.
Proof.
 destruct reader as [X [typed computed]]. exists X. split; [exact typed|].
 exact (template_split_immediate_inference declarations universes _ _ _ immediate shared computed).
Qed.

Lemma staged_structural_prim_reader_total Γ p A
 (typed : Σ ⨾ Γ ⊢ tPrim p : A) : staged_structural_reader_complete Γ (tPrim p).
Proof.
 destruct (inversion_tPrim typed) as (c & cd & wfΓ & hc & hd & hinv & hyps).
 exists (prim_type p c). split; [exact (type_Prim _ _ _ _ _ wfΓ hc hd hinv hyps)|].
 unfold primitive_constant in hc.
 destruct p as [tag m]; destruct m as [i|fl|st|a]; cbn in hc.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tInt i)) (Some (trans (prim_type (primInt; primIntModel i) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tFloat fl)) (Some (trans (prim_type (primFloat; primFloatModel fl) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tString st)) (Some (trans (prim_type (primString; primStringModel st) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type)))) (Some (trans (prim_type (primArray; primArrayModel a) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn zeta. cbn [trans option_map]. constructor.
Qed.

Lemma staged_structural_inductive_reader_total Γ ind inst args A
 (typed : Σ ⨾ Γ ⊢ tInd ind inst args : A) : staged_structural_reader_complete Γ (tInd ind inst args).
Proof.
 destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent) as [telescopeWf sortWf].
 pose proof (bodySorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
   (subst_instance inst id.(ind_sort)) telescopeWf sortWf).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_source_telescope_typed wfΣ Γ _ _ _ args instances aritySorted)
   as [X [types computed]].
 change (convSpec0 typing Σ Γ  X (tSort (subst_instance inst id.(ind_sort)))
   (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
 assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Conv; [exact original|exact (conv_typing wfΣ _  _ _ _ types).1|now apply conv_Sym].
 - cbn [trans]. eapply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApps declarations universes
     (model := template_backend_local_model declarations universes (backend := staged_backend))).
   + eapply template_view_inductive_reader. exact declared.
   + rw (template_inductive_arity wfΣ declared).
     pose proof (applied := template_generic_apply_telescope declarations universes
       (model := template_split_local_model declarations universes)
       (List.rev (ind_telescope md id inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

Lemma staged_structural_constructor_reader_total Γ ind k inst args A
 (typed : Σ ⨾ Γ ⊢ tConstruct ind k inst args : A) : staged_structural_reader_complete Γ (tConstruct ind k inst args).
Proof.
 destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
 pose proof (bodySorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_source_telescope_typed wfΣ Γ _ _ _ args instances aritySorted)
   as [X [types computed]].
 rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
 assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Conv; [exact original|exact (conv_typing wfΣ _  _ _ _ types).1|now apply conv_Sym].
 - cbn [trans]. eapply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApps declarations universes
     (model := template_backend_local_model declarations universes (backend := staged_backend))).
   + exact (template_backend_constructor_reader wfΣ declarations environment universes _ _ _ _ _ _ _ declared consistent).
   + rw (template_constructor_arity wfΣ declared).
     pose proof (applied := template_generic_apply_telescope declarations universes
       (model := template_split_local_model declarations universes)
       (List.rev (cstr_telescope ind md cd inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

(** Inference recurses only into source subterms. The normalization calls
    needed to expose their inferred types have already been proved total. *)

Lemma staged_leaves Γ t T (typed : Σ ⨾ Γ ⊢ t : T) (leaf : template_split_leaf t) :
 staged_structural_reader_complete Γ t.
Proof.
 destruct t as [i|ident|i es|s|s s' A|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|defs k|defs k|prim|T0 s' f| native_ind native_value | ]; try contradiction.
 - destruct (inversion_tConst typed) as [cb [wfΓ [declared consistent]]].
   exists (subst_instance inst cb.(cst_type)). split.
   + eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor.
   + exact (template_split_infer_source_constant environment universes _ _ _ _ declared).
 - exact (staged_structural_inductive_reader_total _ _ _ _ _ typed).
 - exact (staged_structural_constructor_reader_total _ _ _ _ _ _ typed).
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
   exists (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c). split.
   + exact (template_source_head_typing wfΣ typed
       (head_Case Σ Γ ci p c brs p.(pindices) md id declared eq_refl)).
   + exact (staged_principal_case_reader wfΣ ds translated universes (local_model := template_split_local_model declarations universes) Γ ci p c brs md id T declared typed).
 - exact (staged_structural_prim_reader_total _ _ _ typed).
 - destruct (TemplateAnnotationSearch.principal_type_complete wfΣ typed) as [X [principal inferred]].
   cbn [TemplateAnnotationSearch.principal_type] in principal. injection principal as <-.
   destruct (literal_typed_metadata _ _ _ _ typed) as [md [[view found] member]].
   assert (computed : TemplateNatLiteralInference.template_nat_literal_type declarations native_ind =
     Some (Ast.tInd native_ind [])).
   { unfold TemplateNatLiteralInference.template_nat_literal_type. rw member. cbn [Nat.eqb].
     assert (names : forall xs key, TemplateNatRegistration.literal_lookup xs key = template_lookup xs key).
     { intros xs key;induction xs as [|[name decl] xs ih];cbn [TemplateNatRegistration.literal_lookup template_lookup template_shared_lookup template_equal_lookup template_lookup_list].
       - reflexivity.
       - destruct (eqb_spec key name);destruct (eqb_spec name key);subst;try congruence;exact ih. }
     rw names. change (match template_lookup (staged_completed_view ds) native_ind.(inductive_mind) with
       | Some (Ast.Env.InductiveDecl raw) => if TemplateNatLiteralRule.template_nat_rule_shapeb raw
         then Some (Ast.tInd native_ind []) else None
       | _ => None end = Some (Ast.tInd native_ind [])).
     rw staged_completed_view_lookup. unfold staged_completed_lookup.
     pose proof (related := staged_lookup_translation _ _ native_ind.(inductive_mind) translated).
     change (lookup_global Σ.1.(PCUICEnvironment.declarations) native_ind.(inductive_mind) =
       Some (InductiveDecl md)) in found. rw found in related.
     destruct (staged_lookup ds native_ind.(inductive_mind)) as [[rd|signature]|] eqn:selected;
       [| |contradiction].
     - assert (erased : trans_global_decl native_ind.(inductive_mind) (InductiveDecl md) = Some rd)
         by (inversion related;subst;eassumption).
       cbn [trans_global_decl] in erased.
       destruct (trans_minductive_body native_ind.(inductive_mind) md) as [raw|] eqn:block;
         cbn in erased;try discriminate erased.
       injection erased as <-. cbn.
       rw (TemplateNatLiteralRule.literal_rule_view_erases _ _ _ view block). reflexivity.
     - exfalso. inversion related;subst. exact (literal_rule_arities_rejected _ _ view). }
   exists (tInd native_ind [] []). split;[exact inferred|].
   apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tNat native_ind native_value))
     (Some (Ast.tInd native_ind []))).
   cbn [TemplatePartial.p_infer_step]. rw computed. constructor.
 - (* a string literal is inferred at String *)
   destruct (TemplateAnnotationSearch.principal_type_complete wfΣ typed) as [X [principal inferred]].
   cbn [TemplateAnnotationSearch.principal_type] in principal. injection principal as <-.
   eexists. split;[exact inferred|].
   apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   constructor.
Qed.

(** The structural readers of the staged checker, elaborating at every type
    between the inferred and the assigned one. *)
Theorem staged_reader_full_total t Γ T (typed : Σ ⨾ Γ ⊢ t : T) :
 template_backend_reader_full (backend := staged_backend) Γ t T.
Proof. exact (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves t Γ T typed). Qed.

Theorem staged_reader_total t Γ T (typed : Σ ⨾ Γ ⊢ t : T) :
 template_backend_reader_complete (backend := staged_backend) Γ t T.
Proof. exact (template_backend_reader_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves t Γ T typed). Qed.

Theorem staged_sort_total {Γ A s} (typed : Σ ⨾ Γ ⊢ A : tSort s) :
 template_backend_sort_complete (backend := staged_backend) Γ A s.
Proof. exact (template_backend_sort_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves typed). Qed.

Theorem infer_template_conversion_staged_total {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves
   (fun Γ t u A s left right sorted => isconv_template_staged_total left right sorted) left right sorted).
Qed.

Theorem infer_template_conversion_staged_types {Γ X Y a b}
 (hX : Σ ⨾ Γ ⊢ X : tSort a) (hY : Σ ⨾ Γ ⊢ Y : tSort b) :
 exists answer,
 infer_template_conversion_staged ds universes (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
 (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥).
Proof.
 exact (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves
   (fun Γ t u A s left right sorted => isconv_template_staged_total left right sorted) hX hY).
Qed.

Corollary infer_template_conversion_staged_defined {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 defined (infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u)).
Proof.
 destruct (infer_template_conversion_staged_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.

Theorem infer_template_conversion_staged_certified_agreement {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦
 Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)).
Proof.
 destruct (infer_template_conversion_staged_total left right sorted) as [answer [computed agrees]].
 destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)
   as [accepted|error rejected]; cbn.
 - assert (same : answer = true) by (apply agrees; exact accepted). now rw -same.
 - destruct answer; [|exact computed]. exfalso. apply rejected, agrees. reflexivity.
Qed.

Corollary infer_template_conversion_staged_iff {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 (infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦ Some true) <->
 ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥.
Proof.
 destruct (infer_template_conversion_staged_total left right sorted) as [answer [computed agrees]].
 split.
 - intro accepted. destruct computed as [terminates result], accepted as [_ accepts].
   apply agrees. specialize (result terminates). specialize (accepts terminates). congruence.
 - intro converted. pose proof (proj2 agrees converted) as same. now rw same in computed.
Qed.
Theorem staged_conv_complete {Γ X A sX sA}
 (hX : Σ ⨾ Γ ⊢ X : tSort sX) (hA : Σ ⨾ Γ ⊢ A : tSort sA) (r : PCUICArityRaise.Raise Σ Γ X A) :
 exists plan, TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans X) (trans A) ↦ Some (Some plan).
Proof.
 exact (template_backend_conv_complete wfΣ hInj hHeads hNorm hComparison environment head_rule
   Γ X A sX sA hX hA r).
Qed.

Theorem staged_conv_total {Γ X A sX sA}
 (hX : Σ ⨾ Γ ⊢ X : tSort sX) (hA : Σ ⨾ Γ ⊢ A : tSort sA) :
 exists r, TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans X) (trans A) ↦ Some r.
Proof.
 exact (template_backend_conv_total wfΣ hInj hHeads hNorm hComparison environment head_rule
   Γ X A sX sA hX hA).
Qed.

Theorem staged_conv_sound {Γ B A sB sA plan}
 (hB : Σ ⨾ Γ ⊢ B : tSort sB) (hA : Σ ⨾ Γ ⊢ A : tSort sA)
 (run : TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans B) (trans A) ↦ Some (Some plan)) :
 TemplateConversionCumulSound.cumul_sound (Σ := Σ) Γ B A plan.
Proof.
 exact (template_backend_conv_sound wfΣ hInj hHeads hNorm hComparison environment head_rule hB hA run).
Qed.
End Totality.
