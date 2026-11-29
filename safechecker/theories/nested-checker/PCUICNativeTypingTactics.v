From MetaRocq.SafeChecker Require Import PCUICNativeTypingCompact.
(* Distributed under the terms of the MIT license. *)

(** * PCUICNativeTypingPositivityTactics *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICPositivityReduction PCUICPositivitySpecification.
From MetaRocq.Template Require Import TemplateMonad.Common.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData PCUICNestedPositivityTransport.

(** The container's instance is the one captured from the occurrence; the
    instance in the substituted constructor conclusion is the same universe
    list up to the opaque well-formedness proofs inside [Universe.t], so the
    conclusion rule is applied up to the decidable instance equality. *)
Lemma npc_conclusion_instance Σ kn md heads Γ marker u u' args :
  u = u' ->
  All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
  nested_positive_container Σ kn md heads Γ marker u (NP.tInd marker u' args).
Proof. intros <-. apply npc_conclusion. Qed.
Fixpoint recursive_prefix kn (ps : list NP.term) : nat :=
 match ps with [] => 0 | p :: ps =>
 match recursive_prefix kn ps with
 | 0 => if NP.no_ind_occ kn p then 0 else 1
 | S n => S (S n)
 end end.
Lemma reflexive_arguments env ctx xs : All2 (fun a p => ∑ r, up_reduct env ctx a r * up_of p r) xs xs.
Proof. induction xs; constructor; auto. exists a. split; [apply up_reduct_red; apply pos_red_refl|constructor]. Qed.

Ltac absent_compute := vm_compute; reflexivity.
(** Stop immediately on a computed negative result. Structural absence
    proofs are reserved for expressions containing symbolic fresh markers. *)
Ltac no_block_compute :=
 lazymatch goal with |- is_true (no_block_occ ?kn ?ctx ?t) =>
 let b := eval vm_compute in (no_block_occ kn ctx t) in
 lazymatch b with
 | true => vm_compute; reflexivity
 | false => fail 0
 | _ => unfold no_block_occ; apply andb_and; split; [absent_compute|absent_compute]
 end end.
Ltac all_absent :=
 lazymatch goal with |- All ?p ?xs => let ys := eval vm_compute in xs in change (All p ys) end;
 lazymatch goal with
 | |- All _ [] => apply All_nil
 | |- All _ (_ :: _) => apply All_cons; [lazymatch goal with |- Box _ => constructor; absent_compute | _ => absent_compute end|all_absent]
 end.
Ltac all_blocks :=
 lazymatch goal with |- All ?p ?xs => let ys := eval vm_compute in xs in change (All p ys) end;
 lazymatch goal with
 | |- All _ [] => apply All_nil
 | |- All _ (_ :: _) => apply All_cons; [lazymatch goal with |- Box _ => constructor; no_block_compute | _ => no_block_compute end|all_blocks]
 end.
Ltac marker_inequality :=
 first [assumption |
   lazymatch goal with |- ?a <> ?b =>
     let e := fresh "names_equal" in intro e;
     lazymatch goal with h : b <> a |- False => apply h; symmetry; exact e end
   end | vm_compute; discriminate].
(** Computation handles closed names; symbolic fresh markers use their explicit
    inequalities. No marker is assumed globally absent without a proof. *)
(** The [rc_notin] premise. The recursive binders of the context are those
    whose type (or body) mentions an undeclared name (the block or a fresh
    marker) or a free variable pointing to an earlier recursive binder.
    Fresh markers are symbolic, so a binder is first probed with an opaque
    predicate [probe]: evaluating [all_ind_occ probe ty] only reads back the
    inductive names of [ty], never the environment. A binder that mentions
    a non-literal name is declared recursive outright; the others are closed
    and their flag is evaluated cheaply against the real environment and the
    literal flags already computed for the outer binders. Over-approximating
    is sound by [capture_flags_cons] and [nested_capture_free_flags_impl]. *)
Lemma capture_flags_cons (env : global_env) flags Γ d (b : bool) :
 Forall2 (fun b b' : bool => b' -> b) flags (nested_rec_flags env Γ) ->
 (nested_rec_flag env flags d -> b) ->
 Forall2 (fun b b' : bool => b' -> b) (b :: flags) (nested_rec_flags env (d :: Γ)).
Proof.
 intros weaker here. constructor; [|exact weaker]. intro flag. apply here.
 unfold nested_rec_flag in *. destruct (nested_recursive_decl env d); [reflexivity|]. cbn in *.
 pose proof (fun t => nested_capture_free_flags_antitone flags (nested_rec_flags env Γ) 0 t weaker) as mono.
 destruct (nested_capture_free_flags flags 0 (decl_type d)) eqn:ty; cbn in *.
 2: reflexivity.
 rewrite (mono _ ty) in flag. cbn in flag.
 destruct (decl_body d) as [body|]; [|exact flag].
 destruct (all_ind_occ (nested_declared env) body); [|reflexivity]. cbn in *.
 destruct (nested_capture_free_flags flags 0 body) eqn:bd; [|reflexivity].
 rewrite (mono _ bd) in flag. exact flag.
Qed.
Ltac capture_flags env ctx probe :=
 lazymatch ctx with
 | ?d :: ?rest =>
   let rest' := capture_flags env rest probe in
   let shape := eval vm_compute in
     (all_ind_occ probe (decl_type d) &&
      match decl_body d with Some b => all_ind_occ probe b | None => true end) in
   let here := match shape with
     | context [probe ?n] => lazymatch n with (_, _) => fail | _ => constr:(true) end
     | _ => let b := eval vm_compute in (nested_rec_flag env rest' d) in
            lazymatch b with false => constr:(false) | _ => constr:(true) end
     end in
   constr:(here :: rest')
 | nil => constr:(@nil bool)
 | _ => let ctx' := eval hnf in ctx in
   lazymatch ctx' with
   | _ :: _ => capture_flags env ctx' probe
   | nil => constr:(@nil bool)
   end
 end.
Ltac capture_flags_relate :=
 lazymatch goal with
 | |- Forall2 ?P (?b :: ?bs) (nested_rec_flags ?env ?ctx) =>
   let ctx' := eval hnf in ctx in
   lazymatch ctx' with
   | ?d :: ?rest =>
     change (Forall2 P (b :: bs) (nested_rec_flags env (d :: rest)));
     apply capture_flags_cons;
     [capture_flags_relate|first [intros _; reflexivity | let h := fresh in intro h; vm_compute in h; exact h]]
   end
 | |- Forall2 ?P nil (nested_rec_flags ?env ?ctx) =>
   let ctx' := eval hnf in ctx in change (Forall2 P nil (nested_rec_flags env ctx')); constructor
 end.
Ltac capture_compute :=
 lazymatch goal with |- is_true (nested_capture_free ?env ?ctx ?t) =>
   let probe := fresh "probe" in
   assert (probe : kername -> bool) by exact (fun _ => true);
   let flags := capture_flags env ctx probe in
   clear probe;
   unfold nested_capture_free;
   apply (nested_capture_free_flags_impl flags (nested_rec_flags env ctx) 0 t);
   [capture_flags_relate | vm_compute; reflexivity]
 end.
Ltac absent_compute ::=
 first [solve [vm_compute; reflexivity] |
 lazymatch goal with |- is_true (?test ?kn ?t) =>
 let t0 := eval vm_compute in t in
 change (is_true (NP.no_ind_occ kn t0));
 lazymatch t0 with
 | NP.tInd ?i ?u ?xs =>
   change (is_true (negb (eqb kn i.(inductive_mind)) && forallb (NP.no_ind_occ kn) xs));
   apply andb_and; split;
   [apply ReflectEq.neqb; marker_inequality|apply All_box_forallb;all_absent]
 | NP.tConstruct ?i ?c ?u ?xs =>
   change (is_true (negb (eqb kn i.(inductive_mind)) && forallb (NP.no_ind_occ kn) xs));
   apply andb_and; split;
   [apply ReflectEq.neqb; marker_inequality|apply All_box_forallb;all_absent]
 | NP.tProd _ _ _ ?a ?b =>
   change (is_true (NP.no_ind_occ kn a && NP.no_ind_occ kn b));
   apply andb_and; split; absent_compute
 | NP.tLambda _ _ _ ?a _ ?b =>
   change (is_true (NP.no_ind_occ kn a && NP.no_ind_occ kn b));
   apply andb_and; split; absent_compute
 | NP.tApp _ _ _ _ _ ?a ?b =>
   change (is_true (NP.no_ind_occ kn a && NP.no_ind_occ kn b));
   apply andb_and; split; absent_compute
 | NP.tLetIn _ _ ?a ?b ?c _ =>
   change (is_true ((NP.no_ind_occ kn a && NP.no_ind_occ kn b) && NP.no_ind_occ kn c));
   apply andb_and; split; [apply andb_and;split;absent_compute|absent_compute]
 | NP.tProj ?p _ _ _ ?c =>
   change (is_true (negb (eqb kn p.(proj_ind).(inductive_mind)) && NP.no_ind_occ kn c));
   apply andb_and; split;
   [apply ReflectEq.neqb;marker_inequality|absent_compute]
 end end].
Ltac witness_step := fail.
Ltac witness_abstract := fail.
Ltac witness_abstract_slow :=
 lazymatch goal with |- abstract_nested_constructor ?env ?owner ?marker ?u ?n ?ps ?ctx ?src ?dst =>
 let src0 := eval vm_compute in src in
 let ps0 := eval vm_compute in ps in
 change (abstract_nested_constructor env owner marker u n ps0 ctx src0 dst)
 end;
 first [solve [apply anc_closed; vm_compute; reflexivity]
 | solve [apply anc_recursive; [apply reflexive_arguments|all_absent]]
 | eapply anc_product; [witness_abstract|witness_abstract]
 | eapply anc_lambda; [witness_abstract|witness_abstract]
 | eapply anc_inductive; [vm_compute; discriminate|
   let rec children unused :=
    lazymatch goal with
    | |- All2 _ [] _ => apply All2_nil
    | |- All2 _ (_ :: _) _ => eapply All2_cons; [witness_abstract|children tt]
    end in children tt]
 | eapply anc_reduction;
   [lazymatch goal with |- positivity_red ?e ?c ?a ?b => change (positivity_reduction e c a b) end;
    eapply pos_red_step; [witness_step|apply pos_red_refl]
   |witness_abstract]
 | fail 1 "abstraction shape unsupported" ].
(** The structural checker proves original uniformity and every transformed
    field by its soundness theorem. Aliases use explicit reduction witnesses. *)
Ltac witness_abstract ::=
 first [solve [eapply checked_native_compact_abstraction_sound; lazy; reflexivity]
       |witness_abstract_slow].
Ltac witness_lookup := first
 [apply native_cached_lookup; vm_compute; reflexivity
 |eapply native_cached_inductive; vm_compute; reflexivity
 |lazy; reflexivity].
Ltac witness_positive := fail.
Ltac witness_abs_fields :=
 lazymatch goal with
 | |- All _ [] => constructor
 | |- All _ (_ :: _) => constructor;
   [lazymatch goal with |- {a : _ & (abstract_nested_constructor ?e ?o ?m ?u ?n ?ps ?ctx ?src a * _)%type} =>
      let output := eval lazy in (checked_native_compact_abstraction o m u n src ps) in
      lazymatch output with Some ?t => exists t | None => eexists end
    end;
    split; [witness_abstract|witness_positive]
   |witness_abs_fields]
 end.
Ltac witness_local_model :=
 lazymatch goal with |- nested_positive_argument ?env ?owner ?md ?heads ?ctx (NP.tInd ?ind ?inst ?args) =>
 let found := eval lazy in (PCUICAst.lookup_inductive env ind) in
 lazymatch found with Some (?container, ?body) =>
 (* Keep the looked-up records shared across the premises and subsequent
    nested openings instead of embedding their full syntax at each use. *)
 let c := fresh "source_container" in pose (c := container);
 let b := fresh "source_body" in pose (b := body);
 let container := constr:(c) in let body := constr:(b) in
 let count := eval vm_compute in (recursive_prefix owner (firstn container.(NEP.ind_npars) args)) in
 eapply (npa_nested env owner md heads ctx ind inst args container body count);
 [ apply PCUICTyping.declared_inductive_from_gen; apply NP.lookup_inductive_declared_gen; witness_lookup
 | reflexivity
 | absent_compute
 | reflexivity
 | vm_compute; discriminate
 | reflexivity
 | cbv; repeat constructor
 | reflexivity
 | all_blocks
 | absent_compute
 | capture_compute
 | let marker := fresh "marker" in let missing := fresh "marker_missing" in
   let different := fresh "marker_owner" in let index := fresh "marker_index" in
   let heads_fresh := fresh "marker_heads" in let args_fresh := fresh "marker_args" in
   let sources_fresh := fresh "marker_sources" in
   intros marker missing different index heads_fresh args_fresh sources_fresh;
   let cstrs := eval vm_compute in (body.(NEP.ind_ctors)) in
   lazymatch goal with |- All ?p _ => change (All p cstrs) end;
   witness_abs_fields
 ]
 end end.

Ltac witness_shape t :=
 lazymatch t with
 | NP.tApp _ _ _ _ _ ?f _ => witness_shape f
 | NP.tConst ?c _ => idtac "constant" c
 | NP.tCase ?ci _ ?c _ => idtac "case" ci; witness_shape c
 | NP.tProj ?p _ _ _ ?c => idtac "projection" p; witness_shape c
 | NP.tInd ?i _ _ => idtac "inductive" i
 | NP.tRel ?n => idtac "variable" n
 | _ => idtac "other head"
 end.
Ltac witness_step ::=
 lazymatch goal with |- positivity_step ?env ?ctx ?src ?dst =>
 first [apply pos_beta | apply pos_zeta
 | lazymatch src with NP.tConst ?c ?u =>
   let found := eval lazy in (NEP.lookup_env env c) in
   lazymatch found with Some (NEP.ConstantDecl ?cb) =>
   let body := eval lazy in (cb.(NEP.cst_body)) in
   lazymatch body with Some ?b =>
   eapply (pos_delta env ctx c cb b u); [witness_lookup|reflexivity|vm_compute; reflexivity]
   end end
   end
 | lazymatch src with NP.tCase ?ci ?p (NP.tConstruct _ ?k ?u ?args) ?bs =>
   let found := eval lazy in (NP.lookup_inductive env ci.(ci_ind)) in
   lazymatch found with Some (?md, ?body) =>
   let cd0 := eval lazy in (nth_error body.(NEP.ind_ctors) k) in
   let br0 := eval lazy in (nth_error bs k) in
   lazymatch cd0 with Some ?cd => lazymatch br0 with Some ?br =>
   eapply (pos_iota env ctx ci k u args p bs br md body cd);
     [witness_lookup|reflexivity|reflexivity|reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]
   end end end end
 | lazymatch src with NP.tCase ?ci ?p ?c ?bs =>
   let found := eval lazy in (NP.lookup_inductive env ci.(ci_ind)) in
   lazymatch found with Some (?md, ?body) =>
   eapply (pos_step_case env ctx ci p c _ bs md body); [witness_lookup|reflexivity|witness_step]
   end end
 | eapply pos_step_app; [vm_compute;reflexivity|witness_step]
 | eapply pos_proj; vm_compute; reflexivity
 | eapply pos_step_proj; witness_step
 ] end.
Ltac witness_normalize :=
 lazymatch goal with
 | |- nested_positive_argument ?env ?owner ?md ?heads ?ctx ?t =>
    let t0 := eval vm_compute in t in change (nested_positive_argument env owner md heads ctx t0)
 | |- nested_positive_container ?env ?owner ?md ?heads ?ctx ?marker ?u ?t =>
    let t0 := eval vm_compute in t in change (nested_positive_container env owner md heads ctx marker u t0)
 end.
(** Prepare the context lazily at each nested opening, before traversing the
    universe invariant-proof histories being discarded. The equality transports
    retain the original certificate statement.

    Keep the prepared context behind a local definition. Ordinary binder steps
    add declarations from the already compacted term; retain their shared tail
    instead of expanding and compacting it again. A new [nested_open_context]
    expression does not match this cache and is prepared afresh.

    [native_shared_context] is a transparent identity used only as a tactic
    marker. Skipping preparation changes neither the goal nor its premises;
    an unrecognized context simply falls back to equality-proved compaction. *)
Definition native_shared_context (ctx : PCUICEnvironment.context) := ctx.
Ltac native_context_cached ctx :=
 first [match goal with h := native_shared_context _ : _ |- _ => constr_eq h ctx end
 | lazymatch ctx with
   | native_shared_context _ => idtac
   | _ :: ?tail => native_context_cached tail
   end].
Ltac witness_open_context :=
 lazymatch goal with
 | |- nested_positive_argument ?env ?owner ?md ?heads ?ctx ?t =>
   first [native_context_cached ctx |
    let c0 := eval lazy in (native_compact_context ctx) in
    first [change (nested_positive_argument env owner md heads c0 t)
    | eapply (native_compact_context_goal (fun c => nested_positive_argument env owner md heads c t) ctx);
      change (nested_positive_argument env owner md heads c0 t)];
    let g := fresh "shared_context" in pose (g := native_shared_context c0);
    change (nested_positive_argument env owner md heads g t)]
 | |- nested_positive_container ?env ?owner ?md ?heads ?ctx ?marker ?u ?t =>
   first [native_context_cached ctx |
    let c0 := eval lazy in (native_compact_context ctx) in
    first [change (nested_positive_container env owner md heads c0 marker u t)
    | eapply (native_compact_context_goal (fun c => nested_positive_container env owner md heads c marker u t) ctx);
      change (nested_positive_container env owner md heads c0 marker u t)];
    let g := fresh "shared_context" in pose (g := native_shared_context c0);
    change (nested_positive_container env owner md heads g marker u t)]
 end.
Ltac witness_normalize ::= witness_open_context;
 lazymatch goal with
 | |- nested_positive_argument ?env ?owner ?md ?heads ?ctx ?t =>
    let t0 := eval lazy in (native_compact_term t) in
    first [change (nested_positive_argument env owner md heads ctx t0)
    | eapply (native_compact_goal (fun x => nested_positive_argument env owner md heads ctx x) t);
      change (nested_positive_argument env owner md heads ctx t0)]
 | |- nested_positive_container ?env ?owner ?md ?heads ?ctx ?marker ?u ?t =>
    let t0 := eval lazy in (native_compact_term t) in
    first [change (nested_positive_container env owner md heads ctx marker u t0)
    | eapply (native_compact_goal (fun x => nested_positive_container env owner md heads ctx marker u x) t);
      change (nested_positive_container env owner md heads ctx marker u t0)]
 end.
Ltac witness_positive ::= witness_normalize; first [solve [apply npa_closed; no_block_compute]
 | apply npc_product; [witness_positive|witness_positive]
 | eapply npc_conclusion_instance; [apply ReflectEq.eqb_eq; vm_compute; reflexivity | all_blocks]
 | apply npc_let; witness_positive
 | apply npa_product; [no_block_compute|witness_positive]
 | apply npa_let; witness_positive
 | solve [eapply npa_head; [simpl;auto|all_blocks]]
 | solve [eapply npa_recursive with (body := List.hd (NEP.Build_one_inductive_body "" [] witness_sort witness_type witness_sort None [] [] Relevant) (NEP.ind_bodies typing_block));
     [vm_compute;reflexivity|all_blocks|split;vm_compute;reflexivity]]
 | witness_local_model
 | eapply npa_reduction; [lazymatch goal with |- positivity_red ?e ?c ?a ?b => change (positivity_reduction e c a b) end; eapply pos_red_step; [witness_step|apply pos_red_refl]|witness_positive]
 | eapply npc_reduction; [lazymatch goal with |- positivity_red ?e ?c ?a ?b => change (positivity_reduction e c a b) end; eapply pos_red_step; [witness_step|apply pos_red_refl]|witness_positive]
 | lazymatch goal with |- nested_positive_argument _ _ _ _ _ ?t => witness_shape t | |- nested_positive_container _ _ _ _ _ _ _ ?t => witness_shape t end; fail 1 "positive shape unsupported"
 ].
Ltac typing_constructor_witness :=
 lazymatch goal with |- nested_positive_constructor ?e ?kn ?md ?i ?ctx ?t =>
 let t0 := eval vm_compute in t in change (nested_positive_constructor e kn md i ctx t0)
 end;
 first [apply npc_outer_product; [witness_positive|typing_constructor_witness]
 | apply npc_outer_let; typing_constructor_witness
 | apply npc_outer_conclusion; all_blocks].

(** * PCUICNativeTypingConversionFields *)

Import utils.
Import BasicAst Universes.
Import PCUICNestedPositivity.
Import PCUICNativeTypingData.
Local Open Scope type_scope.

(** Extract the conversion premise from the actual reified [type_Conv]
    telescope, retaining its complete local context. *)
Fixpoint native_constructor_fields (ctx : PCUICEnvironment.context) (t : NP.term) :=
 match t with
 | NP.tProd na sA _ A B =>
   (ctx, A) :: native_constructor_fields (BasicAst.mkdecl na None A sA :: ctx) B
 | _ => []
 end.
Definition native_conversion_field := Eval vm_compute in
 List.find (fun p => match snd p with
 | NP.tInd i _ _ => eqb (snd i.(inductive_mind)) "convSpec0"
 | _ => false end) (native_constructor_fields [] (typing_ctype 14)).
Definition native_conversion_context :=
 match native_conversion_field with Some p => fst p | None => [] end.
Definition native_conversion_term :=
 match native_conversion_field with Some p => snd p | None => witness_type end.
Definition native_conversion_head :=
 match native_conversion_term with NP.tInd i _ _ => i | _ => native_owner end.
Definition native_conversion_instance :=
 match native_conversion_term with NP.tInd _ u _ => u | _ => [] end.
Definition native_conversion_arguments :=
 match native_conversion_term with NP.tInd _ _ args => args | _ => [] end.
Definition native_conversion_block := Eval vm_compute in
 match cached_declaration annotated_declaration_cache native_conversion_head.(inductive_mind) with
 | Some (NEP.InductiveDecl md) => md | _ => typing_block end.
Definition native_conversion_body := Eval vm_compute in
 List.hd (List.hd (NEP.Build_one_inductive_body "" [] witness_sort witness_type witness_sort None [] [] Relevant)
    typing_block.(NEP.ind_bodies)) native_conversion_block.(NEP.ind_bodies).
Definition native_conversion_prefix := Eval vm_compute in
 recursive_prefix native_owner.(inductive_mind)
   (firstn native_conversion_block.(NEP.ind_npars) native_conversion_arguments).

(** Opening the container keeps its nonuniform parameters abstract: the
    constructor fields live in the conversion context extended by those
    parameters, and only the recursive prefix is instantiated. *)
Definition native_conversion_open_context := Eval vm_compute in
 native_conversion_context ,,, nested_open_context native_conversion_instance
   native_conversion_block native_conversion_prefix native_conversion_arguments.
Definition native_conversion_open_arguments := Eval vm_compute in
 nested_open_arguments native_conversion_block native_conversion_prefix native_conversion_arguments.

(** The complete obligation for one constructor of the nested conversion
    container. Only marker/owner distinction is needed by its proof; the
    surrounding nesting rule still checks all marker freshness conditions. *)
Definition native_conversion_constructor_certificate marker cd :=
 ∑ abstracted,
 abstract_nested_constructor typing_sigma native_conversion_head marker
   (abstract_ind_instance native_conversion_block) native_conversion_prefix
   (firstn native_conversion_prefix
     (to_extended_list (smash_context [] native_conversion_block.(NEP.ind_params))))
   (smash_context [] native_conversion_block.(NEP.ind_params))
   (nested_constructor_source native_conversion_head.(inductive_mind)
     native_conversion_block native_conversion_body cd) abstracted *
 nested_positive_container typing_sigma native_owner.(inductive_mind) typing_block
   [(marker, native_conversion_instance)] native_conversion_open_context marker
   native_conversion_instance
   (nested_constructor_instance native_conversion_instance
     native_conversion_open_arguments abstracted).

Definition native_conversion_constructor n :=
 List.nth n native_conversion_body.(NEP.ind_ctors)
 {| NEP.cstr_name := ""; NEP.cstr_args := []; NEP.cstr_indices := [];
    NEP.cstr_type := witness_type; NEP.cstr_arity := 0 |}.

Ltac native_conversion_constructor_witness :=
 intros marker marker_owner;
 unfold native_conversion_constructor_certificate;
 let a := fresh "abstracted" in
 lazymatch goal with |- sigT (fun a => abstract_nested_constructor ?env ?owner ?mark ?u ?n ?ps ?ctx ?src a * _) =>
 let output := eval lazy in (checked_native_compact_abstraction owner mark u n src ps) in
 lazymatch output with
 | Some ?dst => exists dst
 | None => eexists
 end end;
 split; [witness_abstract|witness_positive].
