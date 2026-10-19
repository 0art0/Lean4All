(* Distributed under the terms of the MIT license. *)
(** Source-structural type reads that need only literal type heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionInference
 TemplateConversionApplication TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_literal_type_head (_ : Ast.Env.context) (A : Ast.term) : option Ast.term :=
 match A with
 | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tInd _ _ => Some A
 | Ast.tApp (Ast.tInd i u) args => Some (Ast.mkApps (Ast.tInd i u) args)
 | _ => None
 end.

Definition template_literal_sort
 (infer : Ast.Env.context -> Ast.term -> option Ast.term) Γ A : option sort :=
 match infer Γ A with Some (Ast.tSort s) => Some s | _ => None end.

(** A match that stores no indices may be typed through its scrutinee's
    head, which literal heads cannot predict, so it is not read literally. *)
Definition template_stores_indices (t : Ast.term) : bool :=
 match t with
 | Ast.tCase _ p _ _ => match p.(Ast.pinvert) with Some _ => true | None => false end
 | _ => true
 end.

Fixpoint template_literal_infer declarations fuel Γ t : option Ast.term :=
 match fuel with
 | 0 => None
 | S fuel => if template_stores_indices t then
     template_infer_step declarations template_literal_type_head
       (template_literal_sort (template_literal_infer declarations fuel))
       (template_literal_infer declarations fuel) Γ t
   else None
 end.

(** Only the source nodes traversed by inference contribute to this bound.
    Arguments and recursive bodies are not visited by the reader. *)
Fixpoint template_reader_height (t : Ast.term) : nat :=
 match t with
 | Ast.tProd _ A B => S (Nat.max (template_reader_height A) (template_reader_height B))
 | Ast.tLambda _ _ body | Ast.tLetIn _ _ _ body => S (template_reader_height body)
 | Ast.tApp f _ => S (template_reader_height f)
 | Ast.tCase _ _ c _ | Ast.tProj _ c => S (template_reader_height c)
 | _ => 1
 end.

Section CallbackSimulation.
Context (declarations : Ast.Env.global_declarations).
Variables (head head' : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of sort_of' : Ast.Env.context -> Ast.term -> option sort)
 (infer infer' : Ast.Env.context -> Ast.term -> option Ast.term).
Hypothesis heads : forall Γ A H, head Γ A = Some H -> head' Γ A = Some H.
Hypothesis sorts : forall Γ A s, sort_of Γ A = Some s -> sort_of' Γ A = Some s.
Hypothesis readers : forall Γ t A, infer Γ t = Some A -> infer' Γ t = Some A.

Lemma template_apply_type_callback_simulation args : forall Γ A B,
 template_apply_type head Γ A args = Some B -> template_apply_type head' Γ A args = Some B.
Proof.
 induction args as [|a args ih]; intros Γ A B run; [exact run|].
 cbn [template_apply_type] in run |- *.
 destruct (head Γ A) as [H|] eqn:exposed; [|discriminate run].
 rw (heads _ _ _ exposed). destruct H; try discriminate run.
 exact (ih _ _ _ run).
Qed.

Lemma template_infer_step_callback_simulation Γ t A :
 template_stores_indices t ->
 template_infer_step declarations head sort_of infer Γ t = Some A ->
 template_infer_step declarations head' sort_of' infer' Γ t = Some A.
Proof.
 destruct t; cbn [template_infer_step template_stores_indices]; intros stored run;
   try exact run; try discriminate run.
 - destruct (sort_of Γ t1) as [sa|] eqn:domain; [|discriminate run].
   destruct (sort_of (Ast.Env.vass na t1 :: Γ) t2) as [sb|] eqn:codomain; [|discriminate run].
   now rw (sorts _ _ _ domain) (sorts _ _ _ codomain).
 - destruct (infer (Ast.Env.vass na t1 :: Γ) t2) as [B|] eqn:body; [|discriminate run].
   now rw (readers _ _ _ body).
 - destruct (infer (Ast.Env.vdef na t1 t2 :: Γ) t3) as [B|] eqn:body; [|discriminate run].
   now rw (readers _ _ _ body).
 - destruct (infer Γ t) as [X|] eqn:function; [|discriminate run].
   rw (readers _ _ _ function). exact (template_apply_type_callback_simulation _ _ _ _ run).
 - destruct (Ast.pinvert type_info) as [indices|]; [exact run|discriminate stored].
 - destruct (infer Γ t) as [X|] eqn:scrutinee; [|discriminate run].
   destruct (head Γ X) as [H|] eqn:exposed; [|discriminate run].
   now rw (readers _ _ _ scrutinee) (heads _ _ _ exposed).
Qed.
End CallbackSimulation.

Section SourceBudgets.
Context (declarations : Ast.Env.global_declarations).

Lemma template_literal_infer_monotone budget : forall larger Γ t A,
 budget <= larger -> template_literal_infer declarations budget Γ t = Some A ->
 template_literal_infer declarations larger Γ t = Some A.
Proof.
 induction budget as [|budget ih]; intros [|larger] Γ t A enough run;
   try discriminate run; try lia.
 cbn [template_literal_infer] in run |- *.
 destruct (template_stores_indices t) eqn:stored; [|discriminate run].
 eapply template_infer_step_callback_simulation; [| | |exact stored|exact run].
 - intros. assumption.
 - intros Δ X s sorted. unfold template_literal_sort in sorted |- *.
   destruct (template_literal_infer declarations budget Δ X) as [R|] eqn:read;
     [|discriminate sorted].
   now rw (ih larger Δ X R ltac:(lia) read).
 - intros Δ x R read. exact (ih larger Δ x R ltac:(lia) read).
Qed.

(** The recognition budget is fixed by source structure. Increasing it
    cannot recognize additional sources, so it is not an evaluation limit. *)
Theorem template_literal_infer_height_suffices t : forall budget Γ A,
 template_literal_infer declarations budget Γ t = Some A ->
 template_literal_infer declarations (template_reader_height t) Γ t = Some A.
Proof.
 induction t; intros [|budget] Γ A run; try discriminate run;
   cbn [template_literal_infer template_reader_height template_infer_step template_literal_sort
     template_stores_indices] in run |- *; try exact run; try discriminate run.
 - unfold template_literal_sort in run |- *.
   destruct (template_literal_infer declarations budget Γ t1) as [X|] eqn:domain;
     [|discriminate run].
   destruct X; try discriminate run.
   destruct (template_literal_infer declarations budget (Ast.Env.vass na t1 :: Γ) t2)
     as [Y|] eqn:codomain; [|discriminate run].
   destruct Y; try discriminate run.
   rw (template_literal_infer_monotone (template_reader_height t1)
     (Nat.max (template_reader_height t1) (template_reader_height t2)) Γ t1 _
     (Nat.le_max_l _ _) (IHt1 budget _ _ domain)).
   now rw (template_literal_infer_monotone (template_reader_height t2)
     (Nat.max (template_reader_height t1) (template_reader_height t2))
     (Ast.Env.vass na t1 :: Γ) t2 _ (Nat.le_max_r _ _) (IHt2 budget _ _ codomain)).
 - destruct (template_literal_infer declarations budget (Ast.Env.vass na t1 :: Γ) t2)
     as [X|] eqn:body; [|discriminate run].
   now rw (IHt2 budget _ _ body).
 - destruct (template_literal_infer declarations budget (Ast.Env.vdef na t1 t2 :: Γ) t3)
     as [X|] eqn:body; [|discriminate run].
   now rw (IHt3 budget _ _ body).
 - destruct (template_literal_infer declarations budget Γ t) as [X|] eqn:function;
     [|discriminate run].
   now rw (IHt budget _ _ function).
 - destruct (Ast.pinvert type_info) as [indices|]; [exact run|discriminate run].
 - destruct (template_literal_infer declarations budget Γ t) as [X|] eqn:scrutinee;
     [|discriminate run].
   now rw (IHt budget _ _ scrutinee).
Qed.
End SourceBudgets.

Section LiteralSimulation.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma template_literal_head_compute fuel Γ A H :
 template_literal_type_head Γ A = Some H ->
 template_whnf declarations universes (S (S fuel)) Γ A = Some H.
Proof.
 destruct A; cbn [template_literal_type_head]; intro run; try discriminate run;
   try (injection run as <-; reflexivity).
 destruct A; try discriminate run. injection run as <-. destruct args; reflexivity.
Qed.

Theorem template_literal_infer_bound budget : forall fuel Γ t A,
 (2 * budget + 2 <= fuel)%nat ->
 template_literal_infer declarations budget Γ t = Some A ->
 template_infer declarations universes fuel Γ t = Some A.
Proof.
 induction budget as [|budget ih]; intros fuel Γ t A enough run; [discriminate run|].
 destruct fuel as [|[|[|[|fuel]]]]; try lia.
 cbn [template_literal_infer] in run.
 destruct (template_stores_indices t) eqn:stored; [|discriminate run].
 rw template_infer_next.
 eapply template_infer_step_callback_simulation; [| | |exact stored|exact run].
 - intros Δ X H literal. exact (template_literal_head_compute (S fuel) Δ X H literal).
 - intros Δ X s literal. unfold template_literal_sort in literal.
   destruct (template_literal_infer declarations budget Δ X) as [R|] eqn:inferred;
     [|discriminate literal].
   destruct R; try discriminate literal. injection literal as ->.
   rw template_sort_next (ih (S (S fuel)) Δ X (Ast.tSort s) ltac:(lia) inferred).
   reflexivity.
 - intros Δ x R inferred. exact (ih (S (S (S fuel))) Δ x R ltac:(lia) inferred).
Qed.

Definition template_literal_reader_progress Γ t :
 option ({A : Ast.term & eventually (fun fuel =>
   template_infer declarations universes fuel Γ t = Some A)}).
Proof.
 destruct (template_literal_infer declarations (template_reader_height t) Γ t) as [A|] eqn:read;
   [|exact None].
 refine (Some (A; _)). exists ((2 * template_reader_height t + 2)%nat).
 intros fuel enough. exact (template_literal_infer_bound _ fuel Γ t A enough read).
Defined.

Definition template_literal_sort_progress Γ t :
 option ({s : sort & eventually (fun fuel =>
   template_sort declarations universes fuel Γ t = Some s)}).
Proof.
 destruct (template_literal_reader_progress Γ t) as [[A read]|]; [|exact None].
 destruct A;
   try (lazymatch type of read with
     | eventually (fun fuel => _ = Some (Ast.tSort _)) => fail
     | _ => exact None
     end).
 refine (Some (s; _)). destruct read as [bound done].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 rw template_sort_next (done (S fuel) ltac:(lia)). reflexivity.
Defined.

Definition template_literal_argument_progress Γ t :
 option ({A : Ast.term & {s : sort &
   eventually (fun fuel => template_infer declarations universes fuel Γ t = Some A) *
   eventually (fun fuel => template_sort declarations universes fuel Γ A = Some s)}}).
Proof.
 destruct (template_literal_reader_progress Γ t) as [[A read]|]; [|exact None].
 destruct (template_literal_sort_progress Γ A) as [[s sorted]|]; [|exact None].
 exact (Some (A; s; (read, sorted))).
Defined.

(** The evaluator reads the recursive argument's relevance from the
    fixpoint's declared type, so neither of these endpoints reads a type. *)
Lemma template_raw_irrelevant_fix_eventually Γ ds idx args narg body arg
 (unfolded : template_unfold false ds idx = Some (narg, body))
 (selected : nth_error args narg = Some arg)
 (relevance : template_fix_relevance ds idx = Some Irrelevant) :
 eventually (fun fuel => template_whnf declarations universes fuel Γ
   (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args)).
Proof.
 exists 2. intros [|[|fuel]] enough; try lia.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   Γ (Ast.tFix ds idx) (first :: args) = Some (Ast.mkApps (Ast.tFix ds idx) (first :: args))).
 unfold template_application_step. now rw unfolded selected relevance.
Qed.

Definition template_nonconstructor_head (t : Ast.term) : bool :=
 match (AstUtils.decompose_app t).1 with Ast.tConstruct _ _ _ => false | _ => true end.

Lemma template_raw_stuck_fix_eventually Γ ds idx args narg body arg
 (unfolded : template_unfold false ds idx = Some (narg, body))
 (selected : nth_error args narg = Some arg) (blocked : template_nonconstructor_head arg = true)
 (relevance : template_fix_relevance ds idx = Some Relevant) :
 eventually (fun fuel => template_whnf declarations universes fuel Γ arg = Some arg) ->
 eventually (fun fuel => template_whnf declarations universes fuel Γ
   (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args)).
Proof.
 intros [bound exposed].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 pose proof (head_arg := exposed (S fuel) ltac:(lia)).
 pose proof (split_args := template_spine_selected_split _ _ _ selected).
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   Γ (Ast.tFix ds idx) (first :: args) = Some (Ast.mkApps (Ast.tFix ds idx) (first :: args))).
 unfold template_application_step. rw unfolded selected relevance head_arg.
 unfold template_nonconstructor_head in blocked.
 destruct (AstUtils.decompose_app arg) as [h values].
 destruct h; try discriminate blocked; now rw -split_args.
Qed.

Definition template_literal_stuck_fix_progress Γ ds idx args narg body arg
 (unfolded : template_unfold false ds idx = Some (narg, body))
 (selected : nth_error args narg = Some arg) (blocked : template_nonconstructor_head arg = true) :
 option ((eventually (fun fuel => template_whnf declarations universes fuel Γ arg = Some arg)) ->
   eventually (fun fuel => template_whnf declarations universes fuel Γ
     (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args))).
Proof.
 destruct (template_fix_relevance ds idx) as [[]|] eqn:relevance; [| |exact None].
 - exact (Some (template_raw_stuck_fix_eventually Γ ds idx args narg body arg
     unfolded selected blocked relevance)).
 - exact (Some (fun _ => template_raw_irrelevant_fix_eventually Γ ds idx args narg body arg
     unfolded selected relevance)).
Defined.

(** A fixpoint whose recursive argument is declared irrelevant is a head
    normal form as soon as the argument is present. *)
Definition template_literal_irrelevant_fix_progress Γ ds idx args :
 option (eventually (fun fuel => template_whnf declarations universes fuel Γ
   (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args))).
Proof.
 destruct (template_unfold false ds idx) as [[narg body]|] eqn:unfolded; [|exact None].
 destruct (nth_error args narg) as [arg|] eqn:selected; [|exact None].
 destruct (template_fix_relevance ds idx) as [[]|] eqn:relevance; [exact None| |exact None].
 exact (Some (template_raw_irrelevant_fix_eventually Γ ds idx args narg body arg
   unfolded selected relevance)).
Defined.
End LiteralSimulation.
