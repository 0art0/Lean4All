(** * Environments without primitive values

    [type_Prim] types a primitive value only when the environment's
    retroknowledge names the constant standing for its type.  An
    environment whose retroknowledge is empty therefore types no
    primitive value at all.  The executable checkers of this
    development do not infer or compare primitive values; their
    soundness and completeness statements assume such an environment
    through the class [PrimitiveFree]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitive PCUICWfUniverses.
From Equations.Prop Require Import DepElim.

Definition primitive_free (Σ : global_env) : Prop :=
  Σ.(retroknowledge) = Retroknowledge.empty.

Class PrimitiveFree (Σ : global_env_ext) : Prop :=
  primitive_free_ext : primitive_free Σ.1.

Lemma primitive_free_constant Σ tag :
  primitive_free Σ -> primitive_constant Σ tag = None.
Proof. intro h. unfold primitive_constant. rewrite h. now destruct tag. Qed.

(** The weaker condition the export of a checked environment needs: no
    primitive type is registered, so no primitive value is typable.  Unlike
    [primitive_free], it leaves the other fields of the retroknowledge
    (Lean's quotient interface) free. *)
Definition no_primitive_types (Σ : global_env) : Prop :=
  forall tag, primitive_constant Σ tag = None.

Definition no_primitive_types_retro (r : Retroknowledge.t) : Prop :=
  r.(Retroknowledge.retro_int63) = None /\ r.(Retroknowledge.retro_float64) = None /\
  r.(Retroknowledge.retro_string) = None /\ r.(Retroknowledge.retro_array) = None.

Lemma no_primitive_types_retro_spec Σ :
  no_primitive_types Σ <-> no_primitive_types_retro Σ.(retroknowledge).
Proof.
  unfold no_primitive_types, no_primitive_types_retro, primitive_constant. split.
  - intros h. repeat split; [exact (h primInt)|exact (h primFloat)|exact (h primString)|exact (h primArray)].
  - intros (h1 & h2 & h3 & h4) []; assumption.
Qed.

Lemma primitive_free_no_primitive_types Σ : primitive_free Σ -> no_primitive_types Σ.
Proof. intros h tag. exact (primitive_free_constant Σ tag h). Qed.

Lemma typing_tPrim_absurd {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  {hfree : PrimitiveFree Σ} {Γ p T} : Σ ⨾ Γ ⊢ tPrim p : T -> False.
Proof.
  intro h. depind h; [|eauto..].
  rewrite (primitive_free_constant _ _ hfree) in e. discriminate e.
Qed.

(** Extending the declarations keeps the retroknowledge, so the class
    propagates to every environment built by prepending declarations. *)
#[global] Instance primitive_free_add_global_decl (Σ : global_env_ext) d
  {hfree : PrimitiveFree Σ} : PrimitiveFree (add_global_decl Σ.1 d, Σ.2).
Proof. exact hfree. Qed.

#[global] Instance primitive_free_arities_env (Σ : global_env_ext) kn mdecl
  {hfree : PrimitiveFree Σ} : PrimitiveFree (arities_env Σ kn mdecl).
Proof. exact hfree. Qed.

(** ** Well-registered primitives

    A registered primitive constant must be declared with the invariants
    the typing rule [type_Prim] asks for.  A primitive-free environment
    satisfies this vacuously; a checked environment establishes it by
    inspecting the declarations named by its retroknowledge. *)

Class RetroknowledgeWellformed (Σ : global_env_ext) : Prop :=
  retroknowledge_wellformed : forall tag c cdecl,
    primitive_constant Σ tag = Some c -> declared_constant Σ c cdecl ->
    primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None.

#[global] Instance retroknowledge_wellformed_of_free (Σ : global_env_ext)
  {hfree : PrimitiveFree Σ} : RetroknowledgeWellformed Σ.
Proof.
  intros tag c cdecl h. rewrite (primitive_free_constant _ _ hfree) in h. discriminate h.
Qed.

(** ** Well-formed retroknowledge as an invariant of environment prefixes

    [retroknowledge_wellformed_env] is the class above read on a bare
    environment; it holds of the empty prefix and is preserved by adding a
    declaration that is either not registered or carries the invariants.
    The two hand-built declarations are the elaborations the kernel uses
    for registered constants of the expected shape. *)


Definition retroknowledge_wellformed_env (Σ : global_env) : Prop :=
  forall tag c cdecl, primitive_constant Σ tag = Some c -> declared_constant Σ c cdecl ->
    primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None.

Lemma retroknowledge_wellformed_of_env (Σ : global_env_ext) :
  retroknowledge_wellformed_env Σ.1 -> RetroknowledgeWellformed Σ.
Proof. intro h. exact h. Qed.

Lemma retroknowledge_wellformed_nil univs retro :
  retroknowledge_wellformed_env (mk_global_env univs [] retro).
Proof. intros tag c cdecl _ h. destruct h. Qed.

Lemma retroknowledge_wellformed_cons univs retro ds kn d :
  retroknowledge_wellformed_env (mk_global_env univs ds retro) ->
  (forall tag cdecl, primitive_constant (mk_global_env univs ds retro) tag = Some kn ->
    d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None) ->
  retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro).
Proof.
  intros prefix new tag c cdecl hc [here|there].
  - injection here as e1 e2. subst. exact (new tag cdecl hc eq_refl).
  - exact (prefix tag c cdecl hc there).
Qed.

Definition prim_scalar_decl : constant_body :=
  {| cst_type := tSort Sort.type0; cst_body := None;
     cst_universes := Monomorphic_ctx; cst_relevance := rel_of_Type; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

Definition prim_array_sort : sort := sType (Universe.of_level (Level.lvar 0)).

Definition prim_array_decl : constant_body :=
  {| cst_type := tImpl (Sort.super prim_array_sort) (Sort.super prim_array_sort)
       (tSort prim_array_sort) (tSort prim_array_sort);
     cst_body := None; cst_universes := Polymorphic_ctx array_uctx; cst_relevance := rel_of_Type; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

Lemma prim_scalar_decl_typed {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) (kn : kername) :
  on_constant_decl (lift_typing typing) (Σ, Monomorphic_ctx) kn prim_scalar_decl.
Proof.
  unfold on_constant_decl. split; [|exact (box I)]. cbn. split; [exact tt|].
  exists (Sort.super Sort.type0). split; [|constructor; split; [exact I|apply relevance_super]].
  apply type_Sort; [constructor|apply wf_sort_type0].
Qed.


Lemma prim_array_sort_wf {cf : checker_flags} (Σ : global_env) :
  wf_sort (Σ, Polymorphic_ctx array_uctx) prim_array_sort.
Proof.
  unfold prim_array_sort. cbn [wf_sort]. intros l hl.
  unfold Universe.of_level in hl. apply LevelExprSet.singleton_spec in hl. subst l. cbn.
  apply LevelSet.union_spec. left. cbn.
  apply LevelSet.add_spec. left. reflexivity.
Qed.

Lemma prim_array_decl_typed {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) (kn : kername) :
  on_constant_decl (lift_typing typing) (Σ, Polymorphic_ctx array_uctx) kn prim_array_decl.
Proof.
  pose proof (wfs := prim_array_sort_wf Σ).
  set (na := {| binder_name := nAnon; binder_relevance := rel_of_Type |}).
  assert (dom : lift_typing typing (Σ, Polymorphic_ctx array_uctx) []
    (j_vass_s na (tSort prim_array_sort) (Sort.super prim_array_sort))).
  { split; [exact tt|]. exists (Sort.super prim_array_sort).
    split; [apply type_Sort; [constructor|exact wfs]|constructor; split; [reflexivity|apply relevance_super]]. }
  unfold on_constant_decl. split; [|exact (box I)]. cbn. split; [exact tt|].
  eexists. split; [|constructor; split; [exact I|]].
  - unfold tImpl. cbn [lift]. eapply type_Prod; [exact dom|].
    apply type_Sort; [|exact wfs]. apply wf_local_c_of_wf_local. constructor; [constructor|exact dom].
  - reflexivity.
Qed.

(** Extending the environment by an inductive declaration keeps the retroknowledge
    well formed: the registered constants stay declared as before. *)
#[global] Instance retroknowledge_wellformed_arities_env (Σ : global_env_ext) kn mdecl
  {h : RetroknowledgeWellformed Σ} : RetroknowledgeWellformed (arities_env Σ kn mdecl).
Proof.
  intros tag c cdecl hc hd. destruct hd as [here|there].
  - injection here as _ e. discriminate e.
  - exact (h tag c cdecl hc there).
Qed.
