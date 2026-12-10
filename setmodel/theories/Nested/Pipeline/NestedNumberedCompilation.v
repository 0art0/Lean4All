(* Distributed under the terms of the MIT license. *)
(** Emit constructor candidates from numbered expansions. Explicit openings use
    their own capture mask and retain the nonuniform parameter suffix. Residual
    symbolic heads use lexical bindings, including in closed fields. This is a
    syntax pass: positivity and typing of its output are separate obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICOnFreeVars PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedExpansionNumbering NestedCapturePruning NestedGenericHeadCaptures
 NestedGenericCopyCaptures NestedGenericLexicalCaptures.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.Pipeline.NestedGenericHeadCaptures.NestedLexicalHeadBindings.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Record nested_copy_call := {
 ncall_uniform : nat;
 ncall_mask : list bool
}.
Definition nested_call_table := list (nat * nested_copy_call).
Fixpoint nested_call_lookup (id : nat) (table : nested_call_table) :=
 match table with
 | [] => None
 | (key,call)::rest => if Nat.eqb id key then Some call else nested_call_lookup id rest
 end.
Definition nested_compile_term bindings :=
 nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0.

Fixpoint nested_compile_numbered_field target u originals table bindings f : option term :=
 match f with
 | nnf_closed t => Some (nested_compile_term bindings t)
 | nnf_recursive i args => Some (tInd (mkInd target i) u (map (nested_compile_term bindings) args))
 | nnf_active ind v args _ => Some (nested_compile_term bindings (tInd ind v args))
 | nnf_product na sA sB A B =>
   match nested_compile_numbered_field target u originals table (nested_lift_head_bindings 1 bindings) B with
   | Some body => Some (tProd na sA sB (nested_compile_term bindings A) body)
   | None => None
   end
 | nnf_open _ _ args _ id _ =>
   match nested_call_lookup id table with
   | Some call => Some (tInd (mkInd target (originals+id)) u
       (nested_capture_arguments call.(ncall_mask) ++
        map (nested_compile_term bindings) (skipn call.(ncall_uniform) args)))
   | None => None
   end
 | nnf_up s s' B =>
   match nested_compile_numbered_field target u originals table bindings B with
   | Some body => Some (tUp s s' body)
   | None => None
   end
 | nnf_upA T s' B =>
   match nested_compile_numbered_field target u originals table bindings B with
   | Some body => Some (tUpA (nested_compile_term bindings T) s' body)
   | None => None
   end
 end.
Fixpoint nested_compile_numbered_constructor target u originals table bindings result result_instance c : option term :=
 match c with
 | nnc_result args => Some (nested_compile_term bindings (tInd result result_instance args))
 | nnc_field na sA sB A B =>
   match nested_compile_numbered_field target u originals table bindings A,
     nested_compile_numbered_constructor target u originals table (nested_lift_head_bindings 1 bindings) result result_instance B with
   | Some field, Some rest => Some (tProd na sA sB field rest)
   | _, _ => None
   end
 end.

Definition nested_calls_cover table entries :=
 All (fun entry : nat * nested_numbered_copy => isSome (nested_call_lookup entry.1 table)) entries.
Lemma nested_compile_field_total target u originals table f :
 nested_calls_cover table (nested_numbered_field_copies f) ->
 forall bindings, isSome (nested_compile_numbered_field target u originals table bindings f).
Proof.
 induction f using nested_numbered_field_ind; intros covered bindings; cbn; try reflexivity.
 - specialize (IHf covered (nested_lift_head_bindings 1 bindings)).
   destruct (nested_compile_numbered_field target u originals table (nested_lift_head_bindings 1 bindings) f); exact IHf.
 - inversion covered as [|entry rest found tail]; subst. cbn in found.
   destruct (nested_call_lookup copy table); exact found.
 - specialize (IHf covered bindings).
   destruct (nested_compile_numbered_field target u originals table bindings f); exact IHf.
 - specialize (IHf covered bindings).
   destruct (nested_compile_numbered_field target u originals table bindings f); exact IHf.
Qed.
Lemma nested_compile_constructor_total target u originals table c :
 nested_calls_cover table (nested_numbered_constructor_copies c) ->
 forall bindings result result_instance,
 isSome (nested_compile_numbered_constructor target u originals table bindings result result_instance c).
Proof.
 induction c as [args|na sA sB A B IH]; intros covered bindings result result_instance; cbn; [reflexivity|].
 apply All_app in covered. destruct covered as [field rest].
 pose proof (nested_compile_field_total target u originals table A field bindings) as field_ok.
 pose proof (IH rest (nested_lift_head_bindings 1 bindings) result result_instance) as rest_ok.
 destruct (nested_compile_numbered_field target u originals table bindings A);
 destruct (nested_compile_numbered_constructor target u originals table (nested_lift_head_bindings 1 bindings) result result_instance B);
 cbn in *; assumption || reflexivity.
Qed.

Section Plans.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Fixpoint nested_calls_of_plans entries
 (plans : All (generic_lexical_copy_plan Σ owner target md u protected) entries) : nested_call_table :=
 match plans with
 | All_nil => []
 | All_cons entry rest plan tail =>
   (entry.1, {| ncall_uniform := gco_uniform _ _ _ _ plan.π1;
               ncall_mask := ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2 |}) :: nested_calls_of_plans rest tail
 end.
Lemma nested_calls_of_plans_keys entries plans :
 map fst (nested_calls_of_plans entries plans) = map fst entries.
Proof. induction plans; cbn; [reflexivity|]. now rw IHplans. Qed.
End Plans.

Lemma nested_call_lookup_present id table : In id (map fst table) -> isSome (nested_call_lookup id table).
Proof.
 induction table as [|[key call] rest IH]; cbn; [contradiction|].
 destruct (Nat.eqb_spec id key); [reflexivity|]. intros [same|inside]; [congruence|now apply IH].
Qed.
Lemma nested_calls_keys_cover table entries : map fst table = map fst entries -> nested_calls_cover table entries.
Proof.
 intro keys. unfold nested_calls_cover. apply forallb_All, forallb_forall. intros entry inside.
 apply nested_call_lookup_present. rw keys. apply in_map. exact inside.
Qed.

Lemma nested_call_lookup_member table id call :
 NoDup (map fst table) -> In (id,call) table -> nested_call_lookup id table = Some call.
Proof.
 induction table as [|[key value] rest IH]; cbn; [contradiction|].
 intros unique present. inversion unique; subst. destruct present as [equal|inside].
 - inversion equal; subst. now rw Nat.eqb_refl.
 - destruct (Nat.eqb_spec id key) as [same|different].
   + subst. exfalso. match goal with absent : ~ In _ (map fst _) |- _ => apply absent end.
     apply in_map_iff. exists (key,call). now split.
   + now apply IH.
Qed.

Fixpoint nested_compile_numbered_constructors target u originals table bindings result result_instance cs : option (list term) :=
 match cs with
 | [] => Some []
 | c::rest =>
   match nested_compile_numbered_constructor target u originals table bindings result result_instance c,
     nested_compile_numbered_constructors target u originals table bindings result result_instance rest with
   | Some first, Some others => Some (first::others)
   | _, _ => None
   end
 end.
Lemma nested_compile_constructors_total target u originals table cs :
 nested_calls_cover table (nested_numbered_constructors_copies cs) ->
 forall bindings result result_instance,
 isSome (nested_compile_numbered_constructors target u originals table bindings result result_instance cs).
Proof.
 induction cs as [|c cs IH]; intros covered bindings result result_instance; cbn; [reflexivity|].
 apply All_app in covered. destruct covered as [first rest].
 pose proof (nested_compile_constructor_total target u originals table c first bindings result result_instance) as first_ok.
 pose proof (IH rest bindings result result_instance) as rest_ok.
 destruct (nested_compile_numbered_constructor target u originals table bindings result result_instance c);
 destruct (nested_compile_numbered_constructors target u originals table bindings result result_instance cs);
 cbn in *; assumption || reflexivity.
Qed.

(** Constructor bodies are under the emitted capture context. They still carry
    residual-parameter products. Their positivity, scope after compression, and
    typing must be established before assembling an on_inductive certificate. *)
Record nested_compiled_copy := {
 ncompiled_id : nat;
 ncompiled_erased_prefix : nat;
 ncompiled_captures : context;
 ncompiled_constructors : list term;
 ncompiled_capture_supported : bool
}.
Section Emit.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Definition nested_emit_copy table entry
 (plan : generic_lexical_copy_plan Σ owner target md u protected entry) : option nested_compiled_copy :=
 let origin := plan.π1 in
 let external := plan.π2.π1 in
 let mask := ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2 in
 let bindings := generic_copy_head_bindings entry.2 (mkInd target (#|md.(ind_bodies)|+entry.1)) u mask external in
 match nested_compile_numbered_constructors target u #|md.(ind_bodies)| table bindings
   entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors) with
 | Some ctors => Some {| ncompiled_id := entry.1;
   ncompiled_erased_prefix := capture_count mask +
     ((gco_block _ _ _ _ origin).(ind_npars) - gco_uniform _ _ _ _ origin);
   ncompiled_captures := capture_context mask (gco_context _ _ _ _ origin);
   ncompiled_constructors := map (capture_term mask) ctors;
   ncompiled_capture_supported := forallb (on_free_vars (capture_selected mask)) ctors |}
 | None => None
 end.
Fixpoint nested_emit_copies table entries
 (plans : All (generic_lexical_copy_plan Σ owner target md u protected) entries) : option (list nested_compiled_copy) :=
 match plans with
 | All_nil => Some []
 | All_cons entry rest first tail =>
   match nested_emit_copy table entry first, nested_emit_copies table rest tail with
   | Some copy, Some copies => Some (copy::copies)
   | _, _ => None
   end
 end.
Definition nested_emit_planned_copies entries plans :=
 nested_emit_copies (nested_calls_of_plans Σ owner target md u protected entries plans) entries plans.
End Emit.

Section Descendants.
Context (table : nested_call_table).
Definition nested_descendant_calls (entry : nat * nested_numbered_copy) :=
 nested_calls_cover table (nested_numbered_constructors_copies entry.2.(nncopy_constructors)).
Fixpoint nested_field_descendant_calls f :
 nested_calls_cover table (nested_numbered_field_copies f) ->
 All nested_descendant_calls (nested_numbered_field_copies f)
with nested_constructor_descendant_calls c :
 nested_calls_cover table (nested_numbered_constructor_copies c) ->
 All nested_descendant_calls (nested_numbered_constructor_copies c).
Proof.
 - destruct f as [t|i args|ind u args id|na sA sB A B|ind u args marker id children|s s' A|T s' A];
     cbn; intro covered; try constructor.
   + now apply nested_field_descendant_calls.
   + inversion covered; subst. assumption.
   + inversion covered; subst.
     assert (walk : forall cs, nested_calls_cover table (nested_numbered_constructors_copies cs) ->
       All nested_descendant_calls (nested_numbered_constructors_copies cs)).
     { fix walk 1. intros cs scopes. destruct cs as [|c cs]; [constructor|].
       cbn in *. apply All_app in scopes. destruct scopes as [first rest].
       apply All_app_inv; [now apply nested_constructor_descendant_calls|now apply walk]. }
     now apply walk.
   + now apply nested_field_descendant_calls.
   + now apply nested_field_descendant_calls.
 - destruct c as [args|na sA sB A B]; cbn; intro covered; [constructor|].
   apply All_app in covered. destruct covered as [field rest].
   apply All_app_inv; [now apply nested_field_descendant_calls|now apply nested_constructor_descendant_calls].
Defined.
Lemma nested_forest_descendant_calls cs :
 nested_calls_cover table (nested_numbered_constructors_copies cs) ->
 All nested_descendant_calls (nested_numbered_constructors_copies cs).
Proof.
 induction cs as [|c cs IH]; cbn; intro covered; [constructor|].
 apply All_app in covered. destruct covered as [first rest].
 apply All_app_inv; [now apply nested_constructor_descendant_calls|now apply IH].
Qed.
End Descendants.

Section TotalEmit.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Lemma nested_emit_copy_total table entry plan : nested_descendant_calls table entry ->
 isSome (nested_emit_copy Σ owner target md u protected table entry plan).
Proof.
 intro covered. destruct plan as [origin [external [mask computed certified representatives]]].
 unfold nested_emit_copy. cbn.
 pose proof (nested_compile_constructors_total target u #|md.(ind_bodies)| table _ covered
   (generic_copy_head_bindings entry.2 (mkInd target (#|md.(ind_bodies)|+entry.1)) u mask external)
   entry.2.(nncopy_marker) entry.2.(nncopy_instance)) as ready.
 destruct (nested_compile_numbered_constructors target u #|md.(ind_bodies)| table
   (generic_copy_head_bindings entry.2 (mkInd target (#|md.(ind_bodies)|+entry.1)) u mask external)
   entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)); exact ready.
Qed.
Lemma nested_emit_copies_total table entries plans : All (nested_descendant_calls table) entries ->
 isSome (nested_emit_copies Σ owner target md u protected table entries plans).
Proof.
 induction plans as [|entry rest plan tail IH]; intro covered; cbn; [reflexivity|].
 inversion covered; subst.
 pose proof (nested_emit_copy_total table entry plan ltac:(assumption)) as first.
 specialize (IH ltac:(assumption)).
 destruct (nested_emit_copy Σ owner target md u protected table entry plan);
 destruct (nested_emit_copies Σ owner target md u protected table rest tail); cbn in *; assumption || reflexivity.
Qed.
Theorem nested_emit_planned_forest_total cs plans :
 isSome (nested_emit_planned_copies Σ owner target md u protected (nested_numbered_constructors_copies cs) plans).
Proof.
 unfold nested_emit_planned_copies. apply nested_emit_copies_total, nested_forest_descendant_calls,
 nested_calls_keys_cover, nested_calls_of_plans_keys.
Qed.
End TotalEmit.

Fixpoint nested_compile_roots owner source_instance target u originals table bindings
 (sources : list (nat * constructor_body)) cs : option (list (nat * term)) :=
 match sources,cs with
 | [],[] => Some []
 | source::sources,c::cs =>
   match nested_compile_numbered_constructor target u originals table bindings (mkInd owner source.1) source_instance c,
     nested_compile_roots owner source_instance target u originals table bindings sources cs with
   | Some first, Some rest => Some ((source.1,first)::rest)
   | _, _ => None
   end
 | _, _ => None
 end.
Lemma nested_compile_roots_total owner source_instance target u originals table sources cs :
 #|sources| = #|cs| -> nested_calls_cover table (nested_numbered_constructors_copies cs) ->
 forall bindings, isSome (nested_compile_roots owner source_instance target u originals table bindings sources cs).
Proof.
 revert cs. induction sources as [|source sources IH]; intros [|c cs] same covered bindings; cbn in *;
   try discriminate; [reflexivity|].
 apply All_app in covered. destruct covered as [first rest].
 pose proof (nested_compile_constructor_total target u originals table c first bindings (mkInd owner source.1) source_instance) as first_ok.
 pose proof (IH cs ltac:(congruence) rest bindings) as rest_ok.
 destruct (nested_compile_numbered_constructor target u originals table bindings (mkInd owner source.1) source_instance c);
 destruct (nested_compile_roots owner source_instance target u originals table bindings sources cs); cbn in *; assumption || reflexivity.
Qed.
Lemma nested_compile_roots_families owner source_instance target u originals table bindings sources cs output :
 nested_compile_roots owner source_instance target u originals table bindings sources cs = Some output ->
 map fst output = map fst sources.
Proof.
 revert cs output. induction sources as [|source sources IH]; intros [|c cs] output; cbn; try discriminate.
 - intro same. inversion same. reflexivity.
 - destruct (nested_compile_numbered_constructor target u originals table bindings (mkInd owner source.1) source_instance c);
   destruct (nested_compile_roots owner source_instance target u originals table bindings sources cs) eqn:tail; try discriminate.
   intro same. inversion same; subst. cbn. f_equal. now apply (IH cs).
Qed.

Lemma nested_numbered_forest_length bindings next source numbered :
 nested_constructors_numbering bindings next source numbered -> #|source| = #|numbered|.
Proof. induction 1; cbn; congruence. Qed.

Section EmittedNames.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Lemma nested_emit_copy_id table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 output.(ncompiled_id) = entry.1.
Proof.
 unfold nested_emit_copy. destruct (nested_compile_numbered_constructors _ _ _ _ _ _ _ _); [|discriminate].
 intro same. inversion same. reflexivity.
Qed.
Lemma nested_emit_copy_erased_prefix table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 output.(ncompiled_erased_prefix) = capture_count (ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2) +
   ((gco_block _ _ _ _ plan.π1).(ind_npars) - gco_uniform _ _ _ _ plan.π1).
Proof.
 unfold nested_emit_copy. destruct (nested_compile_numbered_constructors _ _ _ _ _ _ _ _); [|discriminate].
 intro same. inversion same. reflexivity.
Qed.
Lemma nested_emit_copies_ids table entries plans output :
 nested_emit_copies Σ owner target md u protected table entries plans = Some output ->
 map ncompiled_id output = map fst entries.
Proof.
 revert output. induction plans as [|entry rest plan tail IH]; intros output; cbn.
 - intro same. inversion same. reflexivity.
 - destruct (nested_emit_copy Σ owner target md u protected table entry plan) eqn:first;
   destruct (nested_emit_copies Σ owner target md u protected table rest tail) eqn:remaining; try discriminate.
   intro same. inversion same; subst. cbn. f_equal.
   + now apply (nested_emit_copy_id table entry plan).
   + now apply IH.
Qed.
End EmittedNames.

Section SupportedEmission.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Theorem nested_emit_copy_restores table entry plan raw output :
 nested_compile_numbered_constructors target u #|md.(ind_bodies)| table
   (generic_copy_head_bindings entry.2 (mkInd target (#|md.(ind_bodies)|+entry.1)) u
     (ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2) plan.π2.π1)
   entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors) = Some raw ->
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 output.(ncompiled_capture_supported) ->
 All2 (fun before after => rename (capture_up (ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2)) after = before)
   raw output.(ncompiled_constructors).
Proof.
 intros compiled emitted supported. unfold nested_emit_copy in emitted. rw compiled in emitted.
 inversion emitted; subst. cbn in *.
 clear compiled emitted. apply forallb_All in supported.
 induction supported; cbn.
 - constructor.
 - constructor; [now apply capture_term_restore|assumption].
Qed.
End SupportedEmission.

Section ScopedEmission.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Theorem nested_emit_copy_scoped table entry plan output :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 output.(ncompiled_capture_supported) ->
 closedn_ctx 0 output.(ncompiled_captures) *
 All (closedn #|output.(ncompiled_captures)|) output.(ncompiled_constructors).
Proof.
 destruct plan as [origin [external [mask computed certified representatives]]].
 unfold nested_emit_copy. cbn.
 destruct (nested_compile_numbered_constructors _ _ _ _ _ _ _ _) as [raw|]; [|discriminate].
 intros emitted supported. inversion emitted; subst. cbn in *.
 pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies roots] protection]. split.
 - now apply capture_context_scoped.
 - rw (capture_context_length _ _ (capture_dependencies_length _ _ dependencies)). apply forallb_All in supported.
   clear computed certified emitted. induction supported; cbn; constructor; [now apply capture_term_scoped|assumption].
Qed.
End ScopedEmission.
