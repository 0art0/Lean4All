From MetaRocq.UntypedSafeChecker Require Import UntypedRecursiveTests UntypedOpaqueTests.
(** Executable acceptance tests for quotient declarations.

    The fixture mirrors Lean's quotient primitives: an inductive [Eq] of the
    shape [quot_eq_shape] demands, a two-constructor inductive [Bool], and the
    four opaque constants [Quot], [Quot.mk], [Quot.lift] and [Quot.ind] whose
    types are the readback of the schema [quot_type].  The tests show that the
    Template direct kernel environment checker accepts this environment, that
    it rejects a mistyped [Quot.lift] or a retroknowledge without [Quot.mk],
    and that the split conversion checker reduces [Quot.lift] applied to
    [Quot.mk]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Template Require Import -(notations) Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICQuotSchemaTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductive TemplateDirectKernelEnvironment TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectConstructorCheck TemplateConstructorReadback TemplateStaged TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend TemplateDirectPositivity TemplateDirectCheck TemplateDirectDeclarationTests TemplateDirectInductiveTests TemplateConversionTestFixtures.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionCumul.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** * The fixture *)

Definition quot_test_kn name : kername := (MPfile ["QuotTest"], name).
Definition quot_kn := quot_test_kn "Quot".
Definition quot_mk_kn := quot_test_kn "Quot.mk".
Definition quot_lift_kn := quot_test_kn "Quot.lift".
Definition quot_ind_kn := quot_test_kn "Quot.ind".
Definition eq_kn := quot_test_kn "Eq".
Definition bool_kn := quot_test_kn "Bool".

Definition quot_test_name (s : string) rel := mkBindAnn (nNamed s) rel.
Definition quot_test_lu := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition quot_test_su := sType quot_test_lu.

(** [Eq.{u} {α : Sort u} (a : α) : α -> SProp] with the single constructor
    [refl : Eq α a a]. *)
Definition eq_params : Ast.Env.context :=
  [Ast.Env.vass (quot_test_name "a" Relevant) (Ast.tRel 0);
   Ast.Env.vass (quot_test_name "α" Relevant) (Ast.tSort quot_test_su)].
Definition eq_indices : Ast.Env.context :=
  [Ast.Env.vass (quot_test_name "b" Relevant) (Ast.tRel 1)].
Definition eq_refl_ctor := direct_abstract_constructor eq_kn 1 2 [quot_test_lu]
  {| Ast.Env.cstr_name := "refl"; Ast.Env.cstr_args := []; Ast.Env.cstr_indices := [Ast.tRel 0];
     Ast.Env.cstr_type :=
       TemplateConstructorReadback.template_constructor_type eq_kn 0 [quot_test_lu] eq_params [] [Ast.tRel 0];
     Ast.Env.cstr_arity := 0 |}.
Definition eq_body : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := "Eq"; Ast.Env.ind_indices := eq_indices; Ast.Env.ind_sort := sSProp;
     Ast.Env.ind_type := template_products eq_params (template_products eq_indices (Ast.tSort sSProp));
     Ast.Env.ind_kelim := IntoSProp; Ast.Env.ind_ctors := [eq_refl_ctor]; Ast.Env.ind_projs := [];
     Ast.Env.ind_relevance := Irrelevant |}.
Definition eq_decl : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 2; Ast.Env.ind_npars_rec := 2; Ast.Env.ind_params := eq_params;
     Ast.Env.ind_bodies := [eq_body];
     Ast.Env.ind_universes := Polymorphic_ctx ([nAnon], UnivConstraintSet.empty);
     Ast.Env.ind_variance := None |}.

(** [Bool : Set] with the constructors [true] and [false]; two constructors so
    that conversion at [Bool] cannot be settled by eta. *)
Definition bool_ctor name := direct_abstract_constructor bool_kn 1 0 []
  {| Ast.Env.cstr_name := name; Ast.Env.cstr_args := []; Ast.Env.cstr_indices := [];
     Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type bool_kn 0 [] [] [] [];
     Ast.Env.cstr_arity := 0 |}.
Definition bool_body : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := "Bool"; Ast.Env.ind_indices := []; Ast.Env.ind_sort := Sort.type0;
     Ast.Env.ind_type := Ast.tSort Sort.type0; Ast.Env.ind_kelim := IntoAny;
     Ast.Env.ind_ctors := [bool_ctor "true"; bool_ctor "false"]; Ast.Env.ind_projs := [];
     Ast.Env.ind_relevance := Relevant |}.
Definition bool_decl : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 0; Ast.Env.ind_npars_rec := 0; Ast.Env.ind_params := [];
     Ast.Env.ind_bodies := [bool_body]; Ast.Env.ind_universes := Monomorphic_ctx;
     Ast.Env.ind_variance := None |}.

(** The quotient constants: opaque, with the schema's type, universes and
    relevance. *)
Definition quot_test_constant k : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := trans (PCUICEnvironment.quot_type quot_kn quot_mk_kn eq_kn k);
     Ast.Env.cst_body := None;
     Ast.Env.cst_universes :=
       Polymorphic_ctx (repeat nAnon (PCUICEnvironment.quot_nlevels k), UnivConstraintSet.empty);
     Ast.Env.cst_relevance := relevance_of_sort (quot_sort quot_kn quot_mk_kn eq_kn k);
     Ast.Env.cst_quot := Some k ; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |}.

Definition quot_test_retro : Retroknowledge.t :=
  {| Retroknowledge.retro_int63 := None; Retroknowledge.retro_float64 := None;
     Retroknowledge.retro_string := None; Retroknowledge.retro_array := None;
     Retroknowledge.retro_quot := Some quot_kn; Retroknowledge.retro_quot_mk := Some quot_mk_kn;
     Retroknowledge.retro_eq := Some eq_kn |}.

Definition quot_test_inductives : Ast.Env.global_declarations :=
  [(bool_kn, Ast.Env.InductiveDecl bool_decl);
   (eq_kn, Ast.Env.InductiveDecl eq_decl)].
Definition quot_test_declarations : Ast.Env.global_declarations :=
  [(quot_ind_kn, Ast.Env.ConstantDecl (quot_test_constant QuotInd));
   (quot_lift_kn, Ast.Env.ConstantDecl (quot_test_constant QuotLift));
   (quot_mk_kn, Ast.Env.ConstantDecl (quot_test_constant QuotMk));
   (quot_kn, Ast.Env.ConstantDecl (quot_test_constant QuotType))]
  ++ quot_test_inductives.
Definition quot_test_env := direct_prefix declaration_test_univs quot_test_retro quot_test_declarations.

(** * Observing the kernel environment checker

    [direct_base_kernel_environment] is a partial computation whose nodes are
    binds, conditionals and partial fixed points; the tactic below walks it,
    certifying each fixed point with [solve_partial_graph].  The guard rejects
    every fixpoint, which is harmless here since no fixpoint appears.  The
    public [direct_kernel_environment] additionally runs the uniform-parameter
    check on each inductive block; its abstraction calls partial split runs
    under guard nodes, which [solve_partial_graph] cannot certify, so these
    observations use the base run.  Constants, including the quotient
    schema checked here, take the same path in both runs. *)

Definition quot_test_guard := direct_completed_guard inductive_test_guard.
Definition quot_test_worker := direct_inductive true inductive_test_guard.

Lemma hasdef_ret_eq {A} (a b : A) : a = b -> p_ret a ↦ b.
Proof. intros ->; apply hasdef_ret. Qed.

Ltac quot_head_of t :=
  lazymatch t with
  | ?f _ => quot_head_of f
  | _ => t
  end.

(** Compute the rightmost non-functional argument that is not yet in normal
    form, so that a stuck fixpoint or match can take its next step. *)
Ltac quot_force_arg e k :=
  lazymatch e with
  | ?f ?x =>
      let T := type of x in
      lazymatch T with
      | _ -> _ => quot_force_arg f k
      | _ =>
        let r := eval vm_compute in x in
        tryif constr_eq x r then quot_force_arg f k else (change x with r; k)
      end
  | context [if ?b then _ else _] =>
      let r := eval vm_compute in b in
      lazymatch r with
      | true => change b with r; k
      | false => change b with r; k
      | _ => fail 1 "stuck computation:" e
      end
  | _ => fail 1 "stuck computation:" e
  end.

From MetaRocq.Utils Require Import CertifiedShortcut.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticBackend TemplateNatBooleanBackend TemplateNatWorkerBackend TemplateCertifiedStrategy.

Ltac quot_step :=
  cbv beta iota zeta delta [template_cumul_conv direct_cumul_run];
  first [test_opaque_delta_step | test_recursive_delta_step quot_step | test_lazy_delta_step quot_step |
  lazymatch goal with
  | |- p_ret _ ↦ _ => first [apply hasdef_ret_eq; vm_compute; reflexivity | apply hasdef_ret]
  | |- direct_bind _ _ ↦ _ =>
      unfold direct_bind; eapply hasdef_bind; [quot_step|cbv beta iota; quot_step]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [quot_step|quot_step]
  | |- template_split_run _ _ _ ↦ _ => apply template_split_graph_value; solve_partial_graph
  | |- @template_backend_run ?ds ?universes (arithmetic_worker_driver _ _ _ _) ?request ↦ _ =>
      unfold template_backend_run;
      cbn [arithmetic_worker_driver template_shortcut_driver template_split_execute template_backend_driver
        template_completed_backend template_reference_backend];
      unfold shortcut_run;
      refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      solve_partial_graph
  | |- @template_backend_run ?ds ?universes (TemplateNatContextStage.arithmetic_worker_driver _ _ _ _ _) ?request ↦ _ =>
      unfold template_backend_run;
      cbn [TemplateNatContextStage.arithmetic_worker_driver
        TemplateNatContextStage.arithmetic_worker_frozen_driver arithmetic_worker_driver template_shortcut_driver
        template_split_execute template_backend_driver template_completed_backend template_reference_backend];
      unfold shortcut_run;
      refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      solve_partial_graph
  | |- template_backend_run _ _ _ ↦ _ => apply template_backend_graph_value; solve_partial_graph
  | |- direct_positivity _ _ _ _ _ ↦ _ => apply direct_positivity_graph_value; solve_partial_graph
  | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold direct_backend_cumul, template_cumul_policy_with;
      first [apply hasdef_ret
      | refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
        unfold graph; apply orec_returns_graph; quot_step]
  | |- template_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold template_backend_cumul, template_cumul_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; quot_step
  | |- orec_returns _ (o_ret _) _ => apply returns_ret
  | |- orec_returns _ (orec_bind (o_lift _) _) _ =>
      eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); quot_step|cbv beta iota; quot_step]
  | |- orec_returns _ (o_rec _ _) _ =>
      eapply returns_call; [unfold graph; apply orec_returns_graph; quot_step|cbv beta iota; quot_step]
  | |- orec_returns _ _ _ =>
      first
        [ progress cbn [template_cumul_policy_step template_cumul_step template_cumul_heads cumul_accept cumul_prod_plan]
        | match goal with
          | |- context [if ?b then _ else _] =>
              let reduced := eval vm_compute in b in change b with reduced; cbv beta iota
          | |- context [match template_sort_compare ?u ?x ?y with _ => _ end] =>
              let reduced := eval vm_compute in (template_sort_compare u x y) in
              change (template_sort_compare u x y) with reduced; cbv beta iota
          | |- context [match template_sort_leq ?u ?x ?y with _ => _ end] =>
              let reduced := eval vm_compute in (template_sort_leq u x y) in
              change (template_sort_leq u x y) with reduced; cbv beta iota
          end ]; quot_step
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); quot_step|]; cbv beta iota);
      cbn; constructor
  | |- ?e ↦ ?v =>
      let e' := eval lazy beta iota zeta in e in
      tryif constr_eq e e' then
        lazymatch e with
        | (if ?b then _ else _) =>
            let r := eval vm_compute in b in
            lazymatch r with
            | true => change b with r
            | false => change b with r
            | _ =>
              (* a two-constructor match on another type (e.g. a list) *)
              let hr := quot_head_of r in
              tryif is_constructor hr then change b with r
              else fail 1 "condition did not compute:" b
            end; quot_step
        | _ =>
            let h := quot_head_of e in
            lazymatch h with
            | _ _ => quot_force_arg e quot_step
            | _ =>
              tryif (let e'' := eval red in e in change (e'' ↦ v)) then quot_step
              else quot_force_arg e quot_step
            end
        end
      else (lazy beta iota zeta; quot_step)
  end].

(** * Acceptance, declaration by declaration *)

Example quot_eq_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs quot_test_retro
    [] eq_kn (Ast.Env.InductiveDecl eq_decl)
  ↦ Some (Ast.Env.InductiveDecl eq_decl).
Proof. quot_step. Qed.

Example quot_bool_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs quot_test_retro
    [(eq_kn, Ast.Env.InductiveDecl eq_decl)] bool_kn (Ast.Env.InductiveDecl bool_decl)
  ↦ Some (Ast.Env.InductiveDecl bool_decl).
Proof. quot_step. Qed.

Example quot_quot_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs quot_test_retro
    quot_test_inductives quot_kn (Ast.Env.ConstantDecl (quot_test_constant QuotType))
  ↦ Some (Ast.Env.ConstantDecl (quot_test_constant QuotType)).
Proof. quot_step. Qed.

Example quot_mk_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs quot_test_retro
    (skipn 3 quot_test_declarations) quot_mk_kn (Ast.Env.ConstantDecl (quot_test_constant QuotMk))
  ↦ Some (Ast.Env.ConstantDecl (quot_test_constant QuotMk)).
Proof. quot_step. Qed.

Example quot_lift_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs quot_test_retro
    (skipn 2 quot_test_declarations) quot_lift_kn (Ast.Env.ConstantDecl (quot_test_constant QuotLift))
  ↦ Some (Ast.Env.ConstantDecl (quot_test_constant QuotLift)).
Proof. quot_step. Qed.

Example quot_ind_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs quot_test_retro
    (skipn 1 quot_test_declarations) quot_ind_kn (Ast.Env.ConstantDecl (quot_test_constant QuotInd))
  ↦ Some (Ast.Env.ConstantDecl (quot_test_constant QuotInd)).
Proof. quot_step. Qed.

(** * Acceptance of the whole environment

    The kernel environment checker returns the environment unchanged. *)

Ltac quot_environment :=
  unfold direct_base_kernel_environment, direct_global_environment, direct_prefix;
  cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge];
  fold quot_test_guard; fold quot_test_worker;
  lazymatch goal with
  | |- (if ?b then _ else _) ↦ _ =>
      let r := eval vm_compute in b in change b with r; lazy beta iota
  end;
  eapply direct_bind_some; [| apply hasdef_ret];
  unfold direct_global_declarations, quot_test_declarations, quot_test_inductives;
  cbn [app]; lazy beta iota zeta.

(** One declaration of the environment: the rest first, then the declaration
    itself, which the given lemma certifies. *)
Ltac quot_node lemma :=
  eapply direct_bind_some; [| eapply direct_bind_some; [exact lemma | apply hasdef_ret]].

Example quot_environment_accepted :
  direct_base_kernel_environment true inductive_test_guard quot_test_env ↦ Some quot_test_env.
Proof.
  quot_environment.
  quot_node quot_ind_accepted.
  quot_node quot_lift_accepted.
  quot_node quot_mk_accepted.
  quot_node quot_quot_accepted.
  quot_node quot_bool_accepted.
  quot_node quot_eq_accepted.
  apply hasdef_ret.
Qed.

(** * Rejections *)

(** [Quot.lift] with the codomain [β] replaced by [α]. *)
Definition quot_lift_wrong_codomain : Ast.Env.constant_body :=
  let c := quot_test_constant QuotLift in
  {| Ast.Env.cst_type :=
       match c.(Ast.Env.cst_type) with
       | Ast.tProd a A (Ast.tProd r R (Ast.tProd b B (Ast.tProd f F (Ast.tProd h H (Ast.tProd q Q _))))) =>
           Ast.tProd a A (Ast.tProd r R (Ast.tProd b B (Ast.tProd f F (Ast.tProd h H (Ast.tProd q Q (Ast.tRel 5))))))
       | t => t
       end;
     Ast.Env.cst_body := None; Ast.Env.cst_universes := c.(Ast.Env.cst_universes);
     Ast.Env.cst_relevance := c.(Ast.Env.cst_relevance); Ast.Env.cst_quot := Some QuotLift ; Ast.Env.cst_height := c.(Ast.Env.cst_height); Ast.Env.cst_abbrev := c.(Ast.Env.cst_abbrev); Ast.Env.cst_opaque := c.(Ast.Env.cst_opaque)  |}.

Example quot_lift_wrong_codomain_differs :
  eqb quot_lift_wrong_codomain.(Ast.Env.cst_type) (quot_test_constant QuotLift).(Ast.Env.cst_type) = false.
Proof. vm_compute. reflexivity. Qed.

Example quot_lift_wrong_codomain_checks :
  direct_quot_checks (skipn 2 quot_test_declarations) (direct_sortb true (LevelSet.add Level.lzero (LevelSet.add (Level.lvar 0) (LevelSet.singleton (Level.lvar 1))))) (fun _ _ => true)
    quot_test_retro quot_lift_kn QuotLift quot_kn quot_mk_kn eq_kn quot_lift_wrong_codomain = false.
Proof. vm_compute. reflexivity. Qed.

Example quot_lift_wrong_codomain_rejected :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs quot_test_retro
    (skipn 2 quot_test_declarations) quot_lift_kn (Ast.Env.ConstantDecl quot_lift_wrong_codomain)
  ↦ None.
Proof. quot_step. Qed.

Definition quot_test_bad_declarations : Ast.Env.global_declarations :=
  [(quot_ind_kn, Ast.Env.ConstantDecl (quot_test_constant QuotInd));
   (quot_lift_kn, Ast.Env.ConstantDecl quot_lift_wrong_codomain)]
  ++ skipn 2 quot_test_declarations.

Example quot_environment_wrong_codomain_rejected :
  direct_base_kernel_environment true inductive_test_guard
    (direct_prefix declaration_test_univs quot_test_retro quot_test_bad_declarations) ↦ None.
Proof.
  unfold direct_base_kernel_environment, direct_global_environment, direct_prefix.
  cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge].
  fold quot_test_guard; fold quot_test_worker.
  lazymatch goal with
  | |- (if ?b then _ else _) ↦ _ =>
      let r := eval vm_compute in b in change b with r; lazy beta iota
  end.
  apply direct_bind_none.
  unfold direct_global_declarations, quot_test_bad_declarations, quot_test_declarations, quot_test_inductives.
  cbn [app skipn]; lazy beta iota zeta.
  apply direct_bind_none.
  eapply direct_bind_some; [| apply direct_bind_none; exact quot_lift_wrong_codomain_rejected].
  quot_node quot_mk_accepted.
  quot_node quot_quot_accepted.
  quot_node quot_bool_accepted.
  quot_node quot_eq_accepted.
  apply hasdef_ret.
Qed.

(** Without [retro_quot_mk] the quotient schema is unavailable, so even [Quot]
    is rejected. *)
Definition quot_test_retro_without_mk : Retroknowledge.t :=
  {| Retroknowledge.retro_int63 := None; Retroknowledge.retro_float64 := None;
     Retroknowledge.retro_string := None; Retroknowledge.retro_array := None;
     Retroknowledge.retro_quot := Some quot_kn; Retroknowledge.retro_quot_mk := None;
     Retroknowledge.retro_eq := Some eq_kn |}.

Example quot_without_mk_rejected :
  direct_global_declaration true quot_test_guard quot_test_worker declaration_test_univs
    quot_test_retro_without_mk quot_test_inductives quot_kn (Ast.Env.ConstantDecl (quot_test_constant QuotType))
  ↦ None.
Proof. quot_step. Qed.

(** * Reduction of [Quot.lift] applied to [Quot.mk]

    In the fixture environment, with [α := β := Bool], [r x y := Eq Bool true true],
    [f := fun _ => true] and [h := fun a b _ => Eq.refl Bool true], the term
    [Quot.lift α r β f h (Quot.mk α r true)] converts to [f true] and to [true],
    and not to [false]. *)

Definition quot_test_set := Universe.make LevelExpr.set.
Definition quot_test_bool := Ast.tInd (mkInd bool_kn 0) [].
Definition quot_test_true := Ast.tConstruct (mkInd bool_kn 0) 0 [].
Definition quot_test_false := Ast.tConstruct (mkInd bool_kn 0) 1 [].
Definition quot_test_eq_true :=
  Ast.tApp (Ast.tInd (mkInd eq_kn 0) [quot_test_set]) [quot_test_bool; quot_test_true; quot_test_true].
Definition quot_test_r :=
  Ast.tLambda (quot_test_name "x" Relevant) quot_test_bool
    (Ast.tLambda (quot_test_name "y" Relevant) quot_test_bool quot_test_eq_true).
Definition quot_test_f := Ast.tLambda (quot_test_name "x" Relevant) quot_test_bool quot_test_true.
Definition quot_test_h :=
  Ast.tLambda (quot_test_name "a" Relevant) quot_test_bool
    (Ast.tLambda (quot_test_name "b" Relevant) quot_test_bool
      (Ast.tLambda (quot_test_name "p" Irrelevant) quot_test_eq_true
        (Ast.tApp (Ast.tConstruct (mkInd eq_kn 0) 0 [quot_test_set]) [quot_test_bool; quot_test_true]))).
Definition quot_test_mk :=
  Ast.tApp (Ast.tConst quot_mk_kn [quot_test_set]) [quot_test_bool; quot_test_r; quot_test_true].
Definition quot_test_lift :=
  Ast.tApp (Ast.tConst quot_lift_kn [quot_test_set; quot_test_set])
    [quot_test_bool; quot_test_r; quot_test_bool; quot_test_f; quot_test_h; quot_test_mk].

Definition quot_test_isconv t u :=
  isconv_template_split quot_test_declarations (template_environment_universes UnivConstraintSet.empty MetaRocq.Common.Environment.Retroknowledge.empty (template_summary_of quot_test_declarations))
    [] quot_test_bool Sort.type0 t u.

Example quot_lift_mk_reduces :
  quot_test_isconv quot_test_lift (Ast.tApp quot_test_f [quot_test_true]) ↦ Some true.
Proof. unfold quot_test_isconv, isconv_template_split. quot_step. Qed.

Example quot_lift_mk_reduces_to_true :
  quot_test_isconv quot_test_lift quot_test_true ↦ Some true.
Proof. unfold quot_test_isconv, isconv_template_split. quot_step. Qed.

Example quot_lift_mk_not_false :
  quot_test_isconv quot_test_lift quot_test_false ↦ Some false.
Proof. unfold quot_test_isconv, isconv_template_split. quot_step. Qed.
