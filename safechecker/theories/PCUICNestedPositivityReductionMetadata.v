From Equations.Prop Require Import DepElim.
(* Distributed under the terms of the MIT license. *)
(** Computational metadata for symbolic nested fields: constructor applications
    have their declared arity and cases have consistent elimination metadata.
    Typing establishes the invariant. Reduction, abstraction, universe and
    parameter instantiation preserve it without typing the symbolic outputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
 PCUICInduction PCUICLiftSubst PCUICCases PCUICWeakeningEnvTyp PCUICCompletion
 PCUICPositivityReduction PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation
 TemplateNestedPositivityAbstractionReflection.
From Stdlib Require Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_case_head_metadata (Σ:global_env) ci (p:predicate term) : bool :=
 match lookup_inductive Σ ci.(ci_ind) with
 | Some(md,body) => match body.(ind_kelim) with None=>false | Some _=>
   Nat.eqb ci.(ci_npar) md.(ind_npars) &&
   eqb(subst_instance p.(puinst)(abstract_ind_instance md)) p.(puinst) &&
   Nat.eqb #|p.(pparams)| md.(ind_npars) end
 | None=>false end.
Fixpoint nested_reduction_metadata (Σ:global_env) (t:term) : bool :=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ => true
 | tUp _ _ A => nested_reduction_metadata Σ A
 | tEvar _ args => forallb (nested_reduction_metadata Σ) args
 | tProd _ _ _ A B => nested_reduction_metadata Σ A && nested_reduction_metadata Σ B
 | tLambda _ _ _ A _ body => nested_reduction_metadata Σ A && nested_reduction_metadata Σ body
 | tLetIn _ _ value A body _ => nested_reduction_metadata Σ value && nested_reduction_metadata Σ A && nested_reduction_metadata Σ body
 | tApp _ _ _ _ _ f a => nested_reduction_metadata Σ f && nested_reduction_metadata Σ a
 | tInd ind _ args => forallb (nested_reduction_metadata Σ) args
 | tConstruct ind c _ args => nested_head_count(nested_declared_signature Σ) ind (Some c) #|args| && forallb (nested_reduction_metadata Σ) args
 | tCase ci p c branches => nested_case_head_metadata Σ ci p && ( forallb (nested_reduction_metadata Σ) p.(pparams) && nested_reduction_metadata Σ p.(preturn) && nested_reduction_metadata Σ c && forallb (fun b=>nested_reduction_metadata Σ b.(bbody)) branches)
 | tProj _ _ _ _ c => nested_reduction_metadata Σ c
 | tFix defs _ | tCoFix defs _ => forallb (test_def (nested_reduction_metadata Σ) (nested_reduction_metadata Σ)) defs
 | tPrim p => test_prim (nested_reduction_metadata Σ) p
 end.

Definition nested_constructor_signature (Σ:global_env) (signature:nested_head_signature) :=
 forall ind c, signature ind(Some c)=nested_declared_signature Σ ind(Some c).
Lemma nested_constructor_signature_add Σ signature marker arity
 (valid:nested_constructor_signature Σ signature) :
 nested_constructor_signature Σ (nested_signature_add signature marker arity).
Proof. intros ind c. unfold nested_signature_add. cbn. rw andb_false_r. exact(valid ind c). Qed.

Lemma nested_reduction_metadata_lift Σ t n k :
 nested_reduction_metadata Σ(lift n k t)=nested_reduction_metadata Σ t.
Proof.
 revert k; induction t using term_forall_list_ind; intro k; cbn in *;
 autorewrite with map; try rw ?length_map; unfold shiftf,map_def,test_def in *; cbn in *;
 try solve [solve_all; try easy; repeat progress(f_equal; solve_all)].
 unfold nested_case_head_metadata. cbn. rw length_map.
 repeat progress(f_equal; solve_all).
Qed.
Lemma nested_reduction_metadata_subst Σ t values k :
 nested_reduction_metadata Σ t -> forallb(nested_reduction_metadata Σ) values ->
 nested_reduction_metadata Σ(subst values k t).
Proof.
 intros original replacements. induction t in k,original |- * using term_forall_list_ind;
 cbn in *; autorewrite with map; try rw ?length_map;
 unfold shiftf,map_def,test_def in *;
 repeat(rtoProp; cbn in *; solve_all); try easy.
 - destruct(Nat.leb k n); [|reflexivity]. destruct(nth_error values(n-k)) eqn:selected; [|reflexivity].
   rw nested_reduction_metadata_lift. exact(nth_error_all selected replacements).
 - unfold nested_case_head_metadata in *. cbn. rw length_map. assumption.
Qed.

Lemma nested_reduction_metadata_spine Σ head args :
 nested_reduction_metadata Σ(mkApps head args)=nested_reduction_metadata Σ head &&
 forallb(fun a=>nested_reduction_metadata Σ a.(aa_arg)) args.
Proof.
 induction args in head |- *; cbn; [now rw andb_true_r|]. rw IHargs. cbn. now rw andb_assoc.
Qed.



Lemma nested_arities_constructor_signature (Σ:global_env_ext) kn md (fresh:lookup_env Σ kn=None) :
 nested_constructor_signature Σ.1 (nested_declared_signature(arities_env Σ kn md).1).
Proof.
 intros ind c. unfold nested_declared_signature,lookup_constructor,lookup_constructor_gen,
  lookup_inductive_gen,lookup_minductive_gen.
 change(lookup_env(arities_env Σ kn md).1 ind.(inductive_mind)) with
  (if eqb ind.(inductive_mind) kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ ind.(inductive_mind)).
 destruct(eqb_spec ind.(inductive_mind) kn) as [same|other]; [|reflexivity].
 rw same fresh. cbn[arities_decl ind_bodies]. rw nth_error_map.
 destruct(nth_error md.(ind_bodies) ind.(inductive_ind)); cbn[option_map arities_body ind_ctors]; [|reflexivity].
 destruct c; reflexivity.
Qed.

Lemma nested_reduction_metadata_instance Σ t u :
 nested_reduction_metadata Σ t -> nested_reduction_metadata Σ(subst_instance u t).
Proof.
 induction t using term_forall_list_ind; intro valid; cbn in *;
 autorewrite with map; try rw ?length_map; unfold map_def,test_def in *;
 try solve[repeat(rtoProp; cbn in *; solve_all); try easy].
 apply andb_and in valid as [head_valid children]. apply andb_and; split.
 - unfold nested_case_head_metadata in *. cbn.
   match goal with |- context[lookup_inductive Σ ?ind] =>
    destruct(lookup_inductive Σ ind) as [[md body]|]
   end; [|discriminate].
   destruct body.(ind_kelim) in head_valid |- *; [|discriminate].
   apply andb_and in head_valid as [main count]. apply andb_and in main as [npars instance].
   apply eqb_eq in instance. rw length_map npars count andb_true_r andb_true_l.
   rw -subst_instance_two_instance instance. apply eqb_refl.
 - repeat(rtoProp; cbn in *; solve_all); try easy.
Qed.

Lemma nested_case_head_metadata_valid {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ:global_env_ext}(wfΣ:wf Σ) ci p md body
 (declared:declared_inductive Σ ci.(ci_ind) md body)
 (npars:md.(ind_npars)=ci.(ci_npar))(shape:wf_predicate md body p)
 (instance:consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (eliminable:body.(ind_kelim)<>None) :
 nested_case_head_metadata Σ.1 ci p.
Proof.
 unfold nested_case_head_metadata.
 pose proof(declared_inductive_lookup_gen(declared_inductive_to_gen(wfΣ:=wfΣ) declared)) as lookup.
 change(lookup_inductive Σ.1 ci.(ci_ind)=Some(md,body)) in lookup.
 rw lookup. destruct body.(ind_kelim); [|contradiction]. rw npars. destruct shape as [parameters names].
 rw parameters npars Nat.eqb_refl andb_true_l andb_true_r.
 rw (subst_instance_id_mdecl _ _ _ instance). apply eqb_refl.
Qed.

Lemma nested_ctx_inst_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{Σ:global_env_ext} Γ args Δ
 (inputs:ctx_inst (Prop_conj typing (fun Σ Γ t T=>nested_reduction_metadata Σ.1 t) Σ) Γ args Δ) :
 forallb(nested_reduction_metadata Σ.1) args.
Proof.
 induction inputs as [|na s A a args Δ [typed valid] inputs ih|na s b A args Δ inputs ih];
 cbn; [reflexivity| |exact ih]. now rw valid ih.
Qed.
Lemma nested_local_env_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{Σ:global_env_ext} Γ
 (local:All_local_env(fun Γ j=>lift_wfb_term(nested_reduction_metadata Σ.1) j) Γ) :
 test_context(nested_reduction_metadata Σ.1) Γ.
Proof.
 induction local as [|Γ na s A local ih data|Γ na s b A local ih data];
 cbn; [reflexivity| |]; rw ih; exact data.
Qed.
Lemma typing_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} :
 env_prop (fun Σ Γ t T=>nested_reduction_metadata Σ.1 t)
  (fun Σ Γ j=>lift_wfb_term(nested_reduction_metadata Σ.1) j)
  (fun Σ Γ=>test_context(nested_reduction_metadata Σ.1) Γ).
Proof.
 apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros;
 unfold lift_wfb_term in *; cbn in *;
 try solve[repeat(rtoProp; cbn in *; solve_all); intuition auto].
 - destruct X as (term_conj & s & [typed_ty valid_ty] & conditions).
   apply andb_and; split; [|exact valid_ty].
   destruct j_term as [tm|]; cbn in term_conj |- *; [exact term_conj.2|reflexivity].
 - eapply nested_local_env_reduction_metadata; eassumption.
 - eapply nested_ctx_inst_reduction_metadata; eassumption.
 - apply andb_and; split.
   + unfold nested_head_count.
     pose proof(nested_declared_signature_models wfΣ) as models.
     rw (models.2 _ _ _ _ _ u isdecl). apply Nat.eqb_eq. exact(ctx_inst_length X0).
   + eapply nested_ctx_inst_reduction_metadata; eassumption.
 - pose proof(arguments:=nested_ctx_inst_reduction_metadata Γ _ _ X2).
   rw forallb_app in arguments. apply andb_and in arguments as [parameters indices_valid].
   assert(branches:forallb(fun br=>nested_reduction_metadata Σ.1 br.(bbody)) brs).
   { apply All_forallb. eapply All2i_All_right; [exact X4|].
     intros idx cd br [alpha [context [[typed_body valid_body] typed_result]]]. exact valid_body. }
   assert(eliminable:idecl.(ind_kelim)<>None).
   { intro empty. rw empty in H5. discriminate. }
   pose proof(nested_case_head_metadata_valid wfΣ _ _ _ _ isdecl H0 H1 H2 eliminable) as head_valid.
   now rw head_valid parameters branches H7 H3.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b; cbn in a0,b.
   apply andb_and in b as [body ty]. unfold test_def. apply andb_and; split; assumption.
 - solve_all. unfold on_def_type in a0; unfold on_def_body in b; cbn in a0,b.
   apply andb_and in b as [body ty]. unfold test_def. apply andb_and; split; assumption.
 - destruct p as [tag []]; cbn in *; try reflexivity.
   depelim X0. rw hty hdef !andb_true_r. now apply All_forallb.
Qed.
Lemma nested_typed_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ:global_env_ext}{Γ t T}(wfΣ:wf Σ)(typed:typing Σ Γ t T) : nested_reduction_metadata Σ.1 t.
Proof. exact(env_prop_typing typing_reduction_metadata Σ wfΣ Γ t T typed). Qed.

Lemma nested_telescope_reduction_metadata environment Γ s t :
 nested_reduction_metadata environment (it_mkProd_or_LetIn Γ s t) =
 (test_context (nested_reduction_metadata environment) Γ && nested_reduction_metadata environment t).
Proof.
 induction Γ as [|d Γ ih] in s,t |- *; [reflexivity|].
 change (nested_reduction_metadata environment (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s)
   (mkProd_or_LetIn d s t)) = (test_context (nested_reduction_metadata environment) (d::Γ) && nested_reduction_metadata environment t)).
 rw ih. destruct d as [na [b|] A u]; cbn; unfold test_decl; cbn;
 destruct (test_context (nested_reduction_metadata environment) Γ), (nested_reduction_metadata environment A), (nested_reduction_metadata environment t);
 try destruct (nested_reduction_metadata environment b); reflexivity.
Qed.
Lemma nested_extended_subst_reduction_metadata environment Γ k :
 test_context (nested_reduction_metadata environment) Γ -> All (nested_reduction_metadata environment) (extended_subst Γ k).
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; intro absent; [constructor| |];
 apply andb_and in absent as [tail head];
 unfold test_decl in head; cbn in head.
 - apply andb_and in head as [body domain]. constructor; [|now apply ih].
   apply nested_reduction_metadata_subst; [now rw nested_reduction_metadata_lift|]. apply All_forallb. now apply ih.
 - constructor; [reflexivity|now apply ih].
Qed.

Lemma nested_fold_context_reduction_metadata environment (F : nat -> term -> term) (Γ : context) :
 (forall k t, nested_reduction_metadata environment t -> nested_reduction_metadata environment (F k t)) ->
 test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (fold_context_k F Γ).
Proof.
 intros preserves. induction Γ as [|[na [b|] A s] Γ ih]; intro absent;
 [reflexivity| |]; rw fold_context_k_snoc0; cbn in *;
 apply andb_and in absent as [tail head]; apply andb_and; split; try now apply ih;
 unfold test_decl, map_decl in *; cbn in *.
 - apply andb_and in head as [body typ]. apply andb_and; split; now apply preserves.
 - now apply preserves.
Qed.
Lemma nested_expand_context_reduction_metadata environment params Γ :
 test_context (nested_reduction_metadata environment) params -> test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (expand_lets_ctx params Γ).
Proof.
 intros parameters source. unfold expand_lets_ctx, expand_lets_k_ctx, subst_context.
 apply nested_fold_context_reduction_metadata.
 - intros k t absent. apply nested_reduction_metadata_subst; [exact absent|].
   apply All_forallb. now apply nested_extended_subst_reduction_metadata.
 - unfold lift_context. apply nested_fold_context_reduction_metadata; [|exact source].
   intros k t absent. now rw nested_reduction_metadata_lift.
Qed.
Lemma nested_instance_context_reduction_metadata environment u (Γ : context) :
 test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (subst_instance u Γ).
Proof.
 induction Γ as [|d Γ ih]; intro absent; [reflexivity|].
 change (is_true (test_context (nested_reduction_metadata environment) Γ@[u] &&
   test_decl (nested_reduction_metadata environment) (map_decl_su (subst_instance u) (subst_instance u) d))).
 apply andb_and in absent as [tail head]. apply andb_and; split; [exact (ih tail)|].
 destruct d as [na [b|] A s]; unfold test_decl, map_decl_su in *; cbn in *;
 try now apply nested_reduction_metadata_instance.
 apply andb_and in head as [body domain]. apply andb_and; split; now apply nested_reduction_metadata_instance.
Qed.


Section CheckedMetadata.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
Lemma nested_reduction_metadata_declared_constant c d b :
 declared_constant Σ c d -> d.(cst_body)=Some b -> nested_reduction_metadata Σ.1 b.
Proof.
 intros declared body. pose proof(on_declared_constant wfΣ declared) as checked.
 unfold on_constant_decl in checked. rw body in checked. cbn in checked.
 exact(env_prop_typing typing_reduction_metadata (Σ.1,d.(cst_universes)) wfΣ [] b _ checked.1.1).
Qed.
Lemma nested_reduction_metadata_declared_constructor_contexts ind md body cd c :
 declared_constructor Σ (ind,c) md body cd ->
 test_context(nested_reduction_metadata Σ.1) md.(ind_params) *
 test_context(nested_reduction_metadata Σ.1) cd.(cstr_args).
Proof.
 intro declared.
 destruct(on_declared_constructor(wfΣ:=wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 assert(nonempty:md.(ind_bodies)<>[]).
 { intro empty. pose proof at_body as found. rw empty in found; cbn in found;
   destruct(inductive_ind ind) in found; discriminate. }
 destruct checked.(on_ctype) as [_ [u [typed _]]].
 pose proof(typing_complete (Σ:=(Σ.1,md.(ind_universes))) wfΣ mind nonempty typed) as completed.
 pose proof(env_prop_typing typing_reduction_metadata (Σ.1,md.(ind_universes)) wfΣ [] _ _ completed) as valid.
 change(is_true(nested_reduction_metadata Σ.1 cd.(cstr_type))) in valid.
 rw checked.(cstr_eq) !nested_telescope_reduction_metadata in valid.
 apply andb_and in valid as [parameters valid]. apply andb_and in valid as [arguments _]. now split.
Qed.
End CheckedMetadata.

Lemma nested_reduction_metadata_expand_lets environment Γ t :
 test_context (nested_reduction_metadata environment) Γ -> nested_reduction_metadata environment t ->
 nested_reduction_metadata environment (expand_lets Γ t).
Proof.
 intros context source. unfold expand_lets,expand_lets_k. apply nested_reduction_metadata_subst.
 - now rw nested_reduction_metadata_lift.
 - apply All_forallb. now apply nested_extended_subst_reduction_metadata.
Qed.
Lemma nested_reduction_metadata_subst_context environment values k Γ :
 forallb (nested_reduction_metadata environment) values -> test_context (nested_reduction_metadata environment) Γ ->
 test_context (nested_reduction_metadata environment) (subst_context values k Γ).
Proof.
 intros replacements source. unfold subst_context. apply nested_fold_context_reduction_metadata; [|exact source].
 intros depth t typed. now apply nested_reduction_metadata_subst.
Qed.
Lemma nested_reduction_metadata_fix_subst environment defs :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 forallb (nested_reduction_metadata environment) (fix_subst defs).
Proof. intro valid. unfold fix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rw valid IHn. Qed.
Lemma nested_reduction_metadata_cofix_subst environment defs :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 forallb (nested_reduction_metadata environment) (cofix_subst defs).
Proof. intro valid. unfold cofix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rw valid IHn. Qed.
Lemma nested_reduction_metadata_unfold_fix environment defs idx n body :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 unfold_fix defs idx=Some(n,body) -> nested_reduction_metadata environment body.
Proof.
 intros valid unfolds. unfold unfold_fix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_reduction_metadata_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_reduction_metadata_fix_subst.
Qed.
Lemma nested_reduction_metadata_unfold_cofix environment defs idx n body :
 forallb (test_def (nested_reduction_metadata environment) (nested_reduction_metadata environment)) defs ->
 unfold_cofix defs idx=Some(n,body) -> nested_reduction_metadata environment body.
Proof.
 intros valid unfolds. unfold unfold_cofix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_reduction_metadata_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_reduction_metadata_cofix_subst.
Qed.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ).
Lemma nested_reduction_metadata_iota ind md idecl cd c p args br npar :
 lookup_inductive Σ ind=Some(md,idecl) -> nth_error idecl.(ind_ctors) c=Some cd ->
 forallb (nested_reduction_metadata Σ.1) p.(pparams) ->
 forallb (nested_reduction_metadata Σ.1) args -> nested_reduction_metadata Σ.1 br.(bbody) ->
 nested_reduction_metadata Σ.1 (positivity_iota_red ind md cd npar p args br).
Proof.
 intros lookup constructor params arguments body.
 assert (declared:declared_constructor Σ (ind,c) md idecl cd).
 { apply declared_constructor_from_gen. split; [now apply lookup_inductive_declared_gen|exact constructor]. }
 destruct (nested_reduction_metadata_declared_constructor_contexts wfΣ _ _ _ _ _ declared) as [parameter_types field_types].
 unfold positivity_iota_red. apply nested_reduction_metadata_subst.
 - apply nested_reduction_metadata_expand_lets; [|exact body].
   unfold pre_case_branch_context_gen,inst_case_context,cstr_branch_context.
   apply nested_reduction_metadata_subst_context; [now rw forallb_rev|].
   apply nested_instance_context_reduction_metadata. now apply nested_expand_context_reduction_metadata.
 - rw forallb_rev. now apply forallb_skipn.
Qed.
Theorem nested_reduction_metadata_step Γ t result :
 positivity_step Σ Γ t result -> nested_reduction_metadata Σ.1 t -> nested_reduction_metadata Σ.1 result.
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md idecl cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B s s' f a
 |ci p s s' c brs md idecl lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md idecl lookup relevant step ih
 |p u pars s c c' step ih]; intro valid.
 - cbn in valid |- *. apply andb_and in valid as [lambda argument]. apply andb_and in lambda as [domain body].
   apply nested_reduction_metadata_subst; [exact body|]. cbn. now rw argument.
 - cbn in valid |- *. apply andb_and in valid as [definition body]. apply andb_and in definition as [value typ].
   apply nested_reduction_metadata_subst; [exact body|]. cbn. now rw value.
 - apply nested_reduction_metadata_instance. eapply nested_reduction_metadata_declared_constant; [exact wfΣ| |exact has_body].
   apply declared_constant_from_gen. exact lookup.
 - cbn in valid. apply andb_and in valid as [head_metadata valid]. apply andb_and in valid as [main branches].
   apply andb_and in main as [predicate scrutinee]. apply andb_and in predicate as [parameters return_type].
   apply andb_and in scrutinee as [constructor_count arguments].
   eapply nested_reduction_metadata_iota; try eassumption. exact (nth_error_all branch (forallb_All _ _ branches)).
 - cbn in valid |- *. rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine.
   apply andb_and in valid as [definitions arguments]. cbn in definitions.
   apply andb_and; split; [eapply nested_reduction_metadata_unfold_cofix; eassumption|exact arguments].
 - cbn in valid. apply andb_and in valid as [constructor_count arguments].
   exact (nth_error_all found (forallb_All _ _ arguments)).
 - rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [eapply nested_reduction_metadata_unfold_fix; eassumption|exact arguments].
 - rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rw forallb_app in arguments. rw forallb_app. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; auto.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - rw nested_reduction_metadata_spine in valid. rw nested_reduction_metadata_spine. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rw forallb_app in arguments. rw forallb_app. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rw harg in argument. exact argument.
 - cbn in valid |- *. apply andb_and in valid as [head_valid arg_valid]. apply andb_and; split; auto.
 - cbn in valid |- *. repeat (rtoProp; cbn in *; solve_all); intuition auto.
 - cbn in valid |- *. now apply ih.
Qed.
Lemma nested_reduction_metadata_reduction Γ t result :
 positivity_reduction Σ Γ t result -> nested_reduction_metadata Σ.1 t -> nested_reduction_metadata Σ.1 result.
Proof. induction 1; intro valid; [exact valid|]. apply IHX. eapply nested_reduction_metadata_step; eassumption. Qed.
End Checked.

Lemma nested_case_head_metadata_arities (Σ:global_env_ext) kn md ci p
 (fresh:lookup_env Σ kn=None) :
 nested_case_head_metadata(arities_env Σ kn md).1 ci p=nested_case_head_metadata Σ.1 ci p.
Proof.
 unfold nested_case_head_metadata,lookup_inductive,lookup_inductive_gen,lookup_minductive_gen.
 change(lookup_env(arities_env Σ kn md).1 ci.(ci_ind).(inductive_mind)) with
  (if eqb ci.(ci_ind).(inductive_mind) kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ ci.(ci_ind).(inductive_mind)).
 destruct(eqb_spec ci.(ci_ind).(inductive_mind) kn) as [same|other]; [|reflexivity].
 rw same fresh. cbn[arities_decl ind_bodies]. rw nth_error_map.
 destruct(nth_error md.(ind_bodies) ci.(ci_ind).(inductive_ind)); reflexivity.
Qed.
Lemma nested_reduction_metadata_arities (Σ:global_env_ext) kn md t
 (fresh:lookup_env Σ kn=None) :
 nested_reduction_metadata(arities_env Σ kn md).1 t=nested_reduction_metadata Σ.1 t.
Proof.
 induction t using term_forall_list_ind; cbn in *; unfold test_def in *;
 try solve[solve_all; repeat progress(f_equal; solve_all)].
 - unfold nested_head_count.
   rw (nested_arities_constructor_signature Σ kn md fresh i n). repeat progress(f_equal; solve_all).
 - rw(nested_case_head_metadata_arities _ _ _ _ _ fresh).
 repeat progress(f_equal; solve_all).
Qed.
Lemma nested_typed_arities_reduction_metadata {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {Σ:global_env_ext} kn md Γ t T (wfAr:wf(arities_env Σ kn md))
 (fresh:lookup_env Σ kn=None)(typed:typing(arities_env Σ kn md) Γ t T) :
 nested_reduction_metadata Σ.1 t.
Proof.
 rw -(nested_reduction_metadata_arities Σ kn md t fresh).
 exact(nested_typed_reduction_metadata wfAr typed).
Qed.

Section AbstractMetadata.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ).
Fixpoint nested_abstraction_reduction_metadata owner marker u nrec parameters Γ source output
 (abstracted:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output){struct abstracted} :
 nested_reduction_metadata Σ.1 source -> nested_reduction_metadata Σ.1 output.
Proof.
 destruct abstracted as
 [parameters0 Γ0 source absent
 |parameters0 Γ0 args uniform absent
 |parameters0 Γ0 ind v args outputs other fields
 |parameters0 Γ0 na sa sb A B A' B' domain body
 |parameters0 Γ0 na sa sb A B b A' b' domain body
 |parameters0 Γ0 source next output reduces field
 |parameters0 Γ0 s s' A A' field]; intro valid.
 - exact valid.
 - cbn in valid |- *. now apply forallb_skipn.
 - cbn in valid |- *. apply All_forallb. apply forallb_All in valid.
   revert args outputs fields valid. fix traverse 3.
   intros args outputs fields valid. destruct fields as [|a b args outputs field rest].
   + constructor.
   + destruct(nested_all_uncons valid) as [valid_a valid_args]. constructor.
     * exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field valid_a).
     * exact(traverse _ _ rest valid_args).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_B]. apply andb_and; split.
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_B).
 - cbn in valid |- *. apply andb_and in valid as [valid_A valid_b]. apply andb_and; split.
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ domain valid_A).
   + exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ body valid_b).
 - apply(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field).
   eapply nested_reduction_metadata_reduction; eassumption.
 - cbn in valid |- *. exact(nested_abstraction_reduction_metadata _ _ _ _ _ _ _ _ field valid).
Defined.
Lemma nested_constructor_instance_reduction_metadata u actual abstracted :
 nested_reduction_metadata Σ.1 abstracted -> forallb(nested_reduction_metadata Σ.1) actual ->
 nested_reduction_metadata Σ.1(nested_constructor_instance u actual abstracted).
Proof.
 intros source parameters. apply nested_reduction_metadata_subst.
 - now apply nested_reduction_metadata_instance.
 - now rw forallb_rev.
Qed.
End AbstractMetadata.

Lemma nested_reduction_metadata_let environment na sort b A B T :
 nested_reduction_metadata environment(tLetIn na sort b A B T) ->
 nested_reduction_metadata environment(subst0 [b] B).
Proof.
 cbn. intro valid. apply andb_and in valid as [definition body].
 apply andb_and in definition as [value typ]. apply nested_reduction_metadata_subst; [exact body|].
 cbn. now rw value.
Qed.
