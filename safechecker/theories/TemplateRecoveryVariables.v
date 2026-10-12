(* Distributed under the terms of the MIT license. *)
(** Variables in the computational syntax retained by annotation recovery. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICOnFreeVars PCUICUnivSubst.
From MetaRocq.SafeChecker Require Import PCUICPositivityAnnotations TemplateBidirectional TemplateAnnotationSearch.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Fixpoint template_free_vars (P : nat -> bool) (t : Ast.term) : bool :=
  match t with
  | Ast.tRel n => P n
  | Ast.tVar _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _
  | Ast.tConstruct _ _ _ | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => true
  | Ast.tEvar _ args => forallb (template_free_vars P) args
  | Ast.tCast t _ A => template_free_vars P t && template_free_vars P A
  | Ast.tProd _ A B | Ast.tLambda _ A B =>
    template_free_vars P A && template_free_vars (shiftnP 1 P) B
  | Ast.tLetIn _ b A t => template_free_vars P b && template_free_vars P A
    && template_free_vars (shiftnP 1 P) t
  | Ast.tApp f args => template_free_vars P f && forallb (template_free_vars P) args
  | Ast.tProj _ c => template_free_vars P c
  | Ast.tCase _ p c brs => forallb (template_free_vars P) p.(Ast.pparams)
    && template_free_vars (shiftnP #|p.(Ast.pcontext)| P) p.(Ast.preturn)
    && template_free_vars P c
    && forallb (fun b => template_free_vars (shiftnP #|b.(Ast.bcontext)| P) b.(Ast.bbody)) brs
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
    forallb (fun d => template_free_vars P d.(TemplateBasicAst.dtype)
      && template_free_vars (shiftnP #|defs| P) d.(TemplateBasicAst.dbody)) defs
  | Ast.tArray _ arr def ty => forallb (template_free_vars P) arr
    && template_free_vars P def && template_free_vars P ty
  end.

Lemma template_free_vars_mkApps P f args :
  template_free_vars P (Ast.mkApps f args) =
    template_free_vars P f && forallb (template_free_vars P) args.
Proof.
  destruct args as [|a args]; [cbn; now rw andb_true_r|].
  destruct f; cbn; try reflexivity. rw forallb_app. now rw andb_assoc.
Qed.

Lemma erased_context_variables (P : nat -> nat -> bool) Γ k :
  test_context_k (fun n => on_free_vars (P n)) k (erased_context Γ).
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  cbn [erased_context List.map test_context_k]. apply/andP; split; [exact ih|reflexivity].
Qed.

Lemma computational_variables_translation P t :
  template_free_vars P (trans t) = on_free_vars P (annotation_skeleton t).
Proof.
  induction t in P |- * using term_forall_list_ind;
    cbn [trans annotation_skeleton]; rw ?template_free_vars_mkApps;
    cbn [template_free_vars on_free_vars];
    autorewrite with map;
    unfold test_def, map_def_su, test_predicate_k, test_branch_k in *;
    cbn in *; rw ?erased_context_variables;
    repeat match goal with
    | h : forall Q, template_free_vars Q (trans ?x) = _ |- context [template_free_vars ?R (trans ?x)] => rw (h R)
    end;
    rw ?andb_true_r ?andb_true_l ?andb_assoc;
    try easy; try solve [repeat progress (f_equal; solve_all)].
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; intros x hx; apply hx].
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; intros x [ht hb]; cbn; now rw ht hb].
  - destruct X as [params [indices [contexts returns]]].
    assert (params_same : forallb (template_free_vars P) (map trans (pparams p)) =
      forallb (on_free_vars P) (map annotation_skeleton (pparams p))).
    { rw !forallb_map. eapply All_forallb_eq_forallb; [exact params|]. intros x hx. apply hx. }
    assert (branches_same :
      forallb (fun br => template_free_vars (shiftnP #|map decl_name (bcontext br)| P)
        (trans (bbody br))) l =
      forallb (fun br => test_context_k (fun k => on_free_vars (closedP k xpredT))
        #|map annotation_skeleton (pparams p)| (erased_context (bcontext br)) &&
        on_free_vars (shiftnP #|erased_context (bcontext br)| P)
          (annotation_skeleton (bbody br))) l).
    { eapply All_forallb_eq_forallb; [exact X0|]. intros br [context body].
      rw erased_context_variables. cbn. unfold erased_context. rw !length_map. apply body. }
    rw params_same branches_same. unfold erased_context. rw !length_map.
    now rw returns.
  - destruct p as [tag val]. destruct val; cbn [trans_prim template_free_vars test_prim] in *;
      try reflexivity.
    unfold tPrimProp in X. cbn in X.
    change (forallb (template_free_vars P) (map trans (array_value a)) &&
      template_free_vars P (trans (array_default a)) && template_free_vars P (trans (array_type a)) =
      forallb (fun x => on_free_vars P (annotation_skeleton x)) (array_value a) &&
      on_free_vars P (annotation_skeleton (array_default a)) &&
      on_free_vars P (annotation_skeleton (array_type a))).
    destruct X as [type [default elements]]. rw type default forallb_map.
    f_equal. f_equal. eapply All_forallb_eq_forallb; [exact elements|]. intros x hx. apply hx.
Qed.

Lemma skeleton_preserves_free_vars P t :
  on_free_vars P t -> on_free_vars P (annotation_skeleton t).
Proof.
  induction t in P |- * using term_forall_list_ind; intros source; cbn in *;
    autorewrite with map in *;
    unfold test_def, map_def_su, test_predicate_k, test_branch_k in *;
    cbn in *; rw ?erased_context_variables;
    autorewrite with map in *; cbn in *;
    repeat (rtoProp; cbn in *; solve_all); try easy.
  all: try apply erased_context_variables.
  all: unfold erased_context; rw length_map; eauto.
Qed.

Lemma skeleton_preserves_closedness n t : closedn n t -> closedn n (annotation_skeleton t).
Proof.
  rw !closedP_on_free_vars. apply skeleton_preserves_free_vars.
Qed.

Lemma computational_lambda_closed n Δ C s body
    (context_closed : closedn_ctx n Δ)
    (body_closed : closedn (n + #|Δ|) (annotation_skeleton body)) :
  closedn n (annotation_skeleton (it_mkLambda_or_LetIn Δ C s body)).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in C, s, body, context_closed, body_closed |- *.
  - cbn in body_closed |- *. now rw Nat.add_0_r in body_closed.
  - rw closedn_ctx_cons in context_closed. move/andP: context_closed=> [tail declaration].
    rw it_mkLambda_or_LetIn_cons. apply ih; [exact tail|].
    cbn in body_closed. rw Nat.add_succ_r in body_closed.
    unfold closed_decl, test_decl in declaration. cbn in declaration.
    move/andP: declaration=> [value domain].
    change (closedn (n + #|Δ|) (tLetIn na Sort.type0 (annotation_skeleton b)
      (annotation_skeleton A) (annotation_skeleton body) (tSort Sort.type0))).
    cbn [closedn]. apply/andP; split; [|reflexivity].
    apply/andP; split; [|exact body_closed]. apply/andP; split.
    + exact (skeleton_preserves_closedness _ _ value).
    + exact (skeleton_preserves_closedness _ _ domain).
  - rw closedn_ctx_cons in context_closed. move/andP: context_closed=> [tail declaration].
    rw it_mkLambda_or_LetIn_cons. apply ih; [exact tail|].
    cbn in body_closed. rw Nat.add_succ_r in body_closed.
    unfold closed_decl, test_decl in declaration. cbn in declaration.
    change (closedn (n + #|Δ|) (tLambda na Sort.type0 Sort.type0
      (annotation_skeleton A) (tSort Sort.type0) (annotation_skeleton body))).
    cbn [closedn]. apply/andP; split; [|exact body_closed].
    apply/andP; split; [exact (skeleton_preserves_closedness _ _ declaration)|reflexivity].
Qed.

Lemma computational_inductive_eta_closed ind inst Δ T s (context_closed : closed_ctx Δ) :
  closedn 0 (annotation_skeleton
    (it_mkLambda_or_LetIn Δ T s (tInd ind inst (to_extended_list Δ)))).
Proof.
  apply computational_lambda_closed; [exact context_closed|].
  cbn. rw forallb_map. eapply forallb_impl; [|exact (closedn_to_extended_list Δ)].
  intros arg member closed. exact (skeleton_preserves_closedness _ _ closed).
Qed.

Lemma computational_constructor_eta_closed ind i inst Δ T s (context_closed : closed_ctx Δ) :
  closedn 0 (annotation_skeleton
    (it_mkLambda_or_LetIn Δ T s (tConstruct ind i inst (to_extended_list Δ)))).
Proof.
  apply computational_lambda_closed; [exact context_closed|].
  cbn. rw forallb_map. eapply forallb_impl; [|exact (closedn_to_extended_list Δ)].
  intros arg member closed. exact (skeleton_preserves_closedness _ _ closed).
Qed.

Lemma closed_computational_variables P t
    (closed : closedn 0 (annotation_skeleton t)) : template_free_vars P (trans t).
Proof.
  rw computational_variables_translation.
  rw -(on_free_vars_ext (shiftnP 0 P) P (annotation_skeleton t) (shiftnP0 P)).
  exact (closedn_on_free_vars (P := P) closed).
Qed.

Theorem readback_preserves_variables : forall raw out,
  template_adaptation raw out -> forall P,
    template_free_vars P raw -> template_free_vars P out.
Proof.
  fix ih 3. intros raw out read.
  destruct read as [t|t kind A t' read|na A B A' B' readA readB|
    na A b A' b' readA readb|na b A t b' A' t' readb readA readt|
    f args f' args' readf readargs|pr c c' readc|
    ci p p' c c' brs brs' instances names readparams readreturn readc readbranches|
    raw ds n readdefs|raw ds n readdefs|ind inst Δ T s context_closed|
    ind i inst Δ T s context_closed]; intros P source.
  - exact source.
  - cbn in source. move/andP: source=> [term type]. exact (ih _ _ read P term).
  - cbn in source. cbn. move/andP: source=> [domain body]. apply/andP; split.
    + exact (ih _ _ readA P domain).
    + exact (ih _ _ readB (shiftnP 1 P) body).
  - cbn in source. cbn. move/andP: source=> [domain body]. apply/andP; split.
    + exact (ih _ _ readA P domain).
    + exact (ih _ _ readb (shiftnP 1 P) body).
  - cbn in source. cbn. move/andP: source=> [/andP [value type] body].
    apply/andP; split; [apply/andP; split|].
    + exact (ih _ _ readb P value).
    + exact (ih _ _ readA P type).
    + exact (ih _ _ readt (shiftnP 1 P) body).
  - rw template_free_vars_mkApps in source. rw template_free_vars_mkApps.
    move/andP: source=> [head arguments]. apply/andP; split.
    + exact (ih _ _ readf P head).
    + clear -ih P readargs arguments.
      revert args args' readargs arguments. fix loop 3.
      intros args args' related absent. destruct related as [|raw out raws outs read tail].
      * reflexivity.
      * cbn in absent |- *. move/andP: absent=> [head rest]. apply/andP; split.
        -- exact (ih _ _ read P head).
        -- exact (loop _ _ tail rest).
  - cbn in source. cbn. exact (ih _ _ readc P source).
  - cbn in source. cbn. move/andP: source=> [/andP [/andP [parameters returns] scrutinee] branches].
    apply/andP; split; [apply/andP; split; [apply/andP; split|]|].
    + remember (Ast.pparams p) as raws. remember (Ast.pparams p') as outs.
      clear -ih P readparams parameters.
      revert raws outs readparams parameters. fix loop 3.
      intros raws outs related absent. destruct related as [|raw out raws outs read tail].
      * reflexivity.
      * cbn in absent |- *. move/andP: absent=> [head rest]. apply/andP; split.
        -- exact (ih _ _ read P head).
        -- exact (loop _ _ tail rest).
    + rw -names. exact (ih _ _ readreturn (shiftnP #|Ast.pcontext p| P) returns).
    + exact (ih _ _ readc P scrutinee).
    + clear -ih P readbranches branches.
      revert brs brs' readbranches branches. fix loop 3.
      intros brs brs' related absent.
      destruct related as [|br br' brs brs' [names read] tail].
      * reflexivity.
      * cbn in absent |- *. move/andP: absent=> [head rest]. apply/andP; split.
        -- rw -names. exact (ih _ _ read (shiftnP #|Ast.bcontext br| P) head).
        -- exact (loop _ _ tail rest).
  - cbn in source. cbn. rw -(All2_length readdefs).
    pose (Q := shiftnP #|raw| P).
    change (is_true (forallb (fun d => template_free_vars P (TemplateBasicAst.dtype d) &&
      template_free_vars Q (TemplateBasicAst.dbody d)) ds)).
    change (is_true (forallb (fun d => template_free_vars P (TemplateBasicAst.dtype d) &&
      template_free_vars Q (TemplateBasicAst.dbody d)) raw)) in source.
    clearbody Q. clear -ih P Q readdefs source.
    revert raw ds readdefs source. fix loop 3.
    intros raw ds related absent.
    destruct related as [|d d' raw ds [names [rargs [readtype readbody]]] tail].
    + reflexivity.
    + cbn in absent |- *. move/andP: absent=> [/andP [type body] rest].
      apply/andP; split; [apply/andP; split|].
      * exact (ih _ _ readtype P type).
      * exact (ih _ _ readbody Q body).
      * exact (loop _ _ tail rest).
  - cbn in source. cbn. rw -(All2_length readdefs).
    pose (Q := shiftnP #|raw| P).
    change (is_true (forallb (fun d => template_free_vars P (TemplateBasicAst.dtype d) &&
      template_free_vars Q (TemplateBasicAst.dbody d)) ds)).
    change (is_true (forallb (fun d => template_free_vars P (TemplateBasicAst.dtype d) &&
      template_free_vars Q (TemplateBasicAst.dbody d)) raw)) in source.
    clearbody Q. clear -ih P Q readdefs source.
    revert raw ds readdefs source. fix loop 3.
    intros raw ds related absent.
    destruct related as [|d d' raw ds [names [rargs [readtype readbody]]] tail].
    + reflexivity.
    + cbn in absent |- *. move/andP: absent=> [/andP [type body] rest].
      apply/andP; split; [apply/andP; split|].
      * exact (ih _ _ readtype P type).
      * exact (ih _ _ readbody Q body).
      * exact (loop _ _ tail rest).
  - apply closed_computational_variables.
    exact (computational_inductive_eta_closed _ _ _ _ _ context_closed).
  - apply closed_computational_variables.
    exact (computational_constructor_eta_closed _ _ _ _ _ _ context_closed).
Qed.


(** Every returned certificate carries readback, so this holds independently
    of the fuel at which inference or checking succeeded. *)
Theorem inferred_subject_variables {cf : checker_flags} {Σ : global_env_ext}
    Γ raw (result : inferred_term (Σ := Σ) Γ raw) P
    (source : template_free_vars P raw) :
  on_free_vars P (annotation_skeleton result.π1).
Proof.
  pose proof (read := map_squash snd result.π2.π2). destruct read as [read].
  rw -computational_variables_translation.
  exact (readback_preserves_variables _ _ read P source).
Qed.

Theorem checked_subject_variables {cf : checker_flags} {Σ : global_env_ext}
    Γ raw A (result : checked_term (Σ := Σ) Γ raw A) P
    (source : template_free_vars P raw) :
  on_free_vars P (annotation_skeleton result.π1).
Proof.
  pose proof (read := map_squash snd result.π2). destruct read as [read].
  rw -computational_variables_translation.
  exact (readback_preserves_variables _ _ read P source).
Qed.
