(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.micromega.Lia MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICUnivSubst MetaRocq.PCUIC.PCUICContextSubst.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.SetModel.SetLogic.
Require MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Require MetaRocq.SetModel.Nested.NestedGenericCopyCaptures.
Require MetaRocq.SetModel.Nested.NestedGenericMaterialCaptures MetaRocq.SetModel.NestedUnaryObservations.
(** Relate monotonicity of a source constructor's dependent telescope and
    result-index guard to monotonicity of its material observation. *)
From Stdlib Require Import ssreflect Lia.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWeakeningEnvTyp PCUICLiftSubst PCUICContextSubst PCUICCtxInst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedPositivity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservations
 NestedExpansionNumbering NestedGenericCopyCaptures NestedGenericPositivity NestedGenericExpansion
 NestedGenericMaterialReduction SupportedSpec.
Module ModelNestedObservationMonotonicity (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservations.ModelNestedConstructorObservations Z C.
Import L.
Set Default Goal Selector "!".
(** A generic certificate already supplies the model positivity needed by
    ordinary product-shaped fields. Nested openings remain a separate case. *)
Lemma mpos_of_generic {cf : checker_flags} {gc : GuardChecker}
 abstracts {Σ kn md Γ t} :
 generic_positive_argument_using abstracts Σ kn md [] Γ t ->
 no_ind_occ kn t || prod_ind_shape kn t -> mpos_arg kn md Γ t.
Proof.
 revert Γ t. fix IH 3. intros Γ t positive hpre.
 destruct (no_ind_occ kn t) eqn:absent; [exact (mpos_closed _ _ _ _ absent)|].
 cbn in hpre. depelim positive.
 - apply mpos_closed. unfold no_block_occ in i. now rtoProp.
 - eapply mpos_concl; [eassumption| |eassumption].
   eapply All_impl; [eassumption|]. intros x hx. unfold no_block_occ in hx. now rtoProp.
 - apply mpos_ass; [unfold no_block_occ in i; now rtoProp|].
   apply (IH _ _ positive). cbn in hpre. now rw hpre orb_true_r.
 - (* Upstream [prod_ind_shape] admits lets: zeta into the body. *)
   apply mpos_let. apply (IH _ _ positive).
   rw (prod_ind_shape_zeta _ _ _ _ _ _ _ hpre) orb_true_r. reflexivity.
 - change (positivity_reduction Σ Γ t reduct) in p.
   destruct (positivity_reduction_shape kn md _ _ _ _ p hpre) as [shape back].
   apply back. apply (IH _ _ positive). now rw shape orb_true_r.
 - contradiction.
 - cbn in hpre. apply eqb_eq in hpre. contradiction.
 - (* [gpa_up]: [prod_ind_shape] excludes lifts. *)
   cbn in hpre, absent |- *. rw ?absent in hpre. cbn in hpre. discriminate hpre.
 - (* [gpa_upA]: [prod_ind_shape] excludes lifts. *)
   cbn in hpre, absent |- *. rw ?absent in hpre. cbn in hpre. discriminate hpre.
Qed.

(** Ordinary constructor telescopes can consume generic certificates
    directly; nested fields are treated by the coupled construction. *)
Lemma postel_of_generic {cf : checker_flags} {gc : GuardChecker} abstracts
 Σ kn md i n : forall Γ Δ s t, #|Δ| = n -> plain_tel kn Δ ->
 generic_positive_constructor_using abstracts Σ kn md i Γ (it_mkProd_or_LetIn Δ s t) ->
 postel kn md i (List.rev Δ) t.
Proof.
 induction n as [n IH] using (well_founded_induction_type Wf_nat.lt_wf).
 intros Γ Δ s t hn hpl h.
 destruct Δ as [|d Δ'] using rev_ind; [|].
 - apply (pt_nil _ _ _ Σ Γ t). intros ind u args ->. inversion h; subst. eapply All_impl; [eassumption|intros; constructor; assumption].
 - rw List.rev_app_distr. cbn [List.rev app].
   rw it_mkProd_or_LetIn_app in h. cbn in h. unfold mkProd_or_LetIn in h.
   rw length_app in hn. cbn in hn.
   pose proof (proj1 (Forall_app _ _ _ hpl)) as hpl'.
   pose proof (Forall_inv (proj2 (Forall_app _ _ _ hpl))) as hpd.
   pose proof (proj1 hpd) as hd1. pose proof (proj2 hpd) as hd2. cbv beta in hd1, hd2.
   destruct (decl_body d) as [b|] eqn:hb.
   + inversion h as [| | ? ? ? ? ? ? h']; subst.
     rw subst_it_mkProd_or_LetIn in h'. cbn in h'.
     apply (pt_def _ _ _ d b); [exact hb|exact hd1|].
     rw subst_telescope_subst_context List.length_rev. rw Nat.add_0_r in h'.
     exact (IH #|Δ'| ltac:(lia) Γ _ _ _ (subst_context_length _ _ _) (plain_tel_subst _ _ _ _ hd1 hpl') h').
   + inversion h as [| ? ? ? ? ? ha h' |]; subst.
     exact (pt_ass _ _ _ _ _ _ _ hb (mpos_of_generic abstracts ha (hd2 eq_refl))
       (IH #|Δ'| ltac:(lia) _ Δ' _ t eq_refl hpl' h')).
Qed.

(** Simultaneously substituting a captured parameter prefix in a telescope
    has the same semantics as interpreting the original telescope in the
    corresponding substituted environment. *)
Lemma tsat_substituted_prefix g v (prefix : list term) T E bs :
 tsat g v (subst_telescope prefix 0 T) E bs ↔
 tsat g v T (subst_env g v prefix 0 E) bs.
Proof.
 have shape : subst_telescope prefix 0 T =
   map_tel (fun j => subst prefix (j + 0)) T by reflexivity.
 rw shape.
 exact (fstS (map_tel_sem g v _ T _ _ bs (sem_shift_subst g v prefix 0 E))).
Qed.

Lemma interp_substituted_prefix_conclusion g v (prefix : list term) T E bs t :
 interp g v (tenv g v (subst_telescope prefix 0 T) E bs) (subst prefix #|T| t) ≡
 interp g v (tenv g v T (subst_env g v prefix 0 E) bs) t.
Proof.
 have shape : subst_telescope prefix 0 T =
   map_tel (fun j => subst prefix (j + 0)) T by reflexivity.
 have length_subst : #|subst_telescope prefix 0 T| = #|T|.
 { rw shape. unfold map_tel. now rw mapi_length. }
 refine (trans (interp_subst g v _ _ _ _) _). apply interp_ext. intro m.
 unfold subst_env at 1. destruct (Nat.ltb_spec m #|T|) as [small|large].
 - rw shape. exact (sndS (map_tel_sem g v _ T _ _ bs
     (sem_shift_subst g v prefix 0 E)) m small).
 - set (i := m - #|T|). replace m with (#|T| + i) by (unfold i; lia).
   replace (#|T| + i - #|T|) with i by lia.
   refine (trans _ (sym (tenv_shift g v T _ bs i))).
   unfold subst_env. rw (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l i)) Nat.sub_0_r.
   destruct (Nat.ltb_spec i #|prefix|) as [inside|outside].
   + apply interp_ext. intro n. rw -length_subst. exact (tenv_shift g v _ E bs n).
   + replace (#|T| + i - #|prefix|) with (#|T| + (i - #|prefix|)) by lia.
     rw -{1}length_subst. exact (tenv_shift g v _ E bs _).
Qed.

Lemma map_interp_substituted_prefix_conclusion g v (prefix : list term) T E bs indices :
 map (interp g v (tenv g v (subst_telescope prefix 0 T) E bs))
   (map (subst prefix #|T|) indices) ≡
 map (interp g v (tenv g v T (subst_env g v prefix 0 E) bs)) indices.
Proof.
 induction indices as [|t indices IH]; cbn; [reflexivity|].
 exact (fequal2 (fun x y => x :: y)
   (interp_substituted_prefix_conclusion g v prefix T E bs t) IH).
Qed.

(** A checked context substitution includes the values of local definitions,
    so it also reconstructs the original parameter environment. *)
Lemma substituted_prefix_context_environment g v Δ args prefix E :
 context_subst Δ args prefix ->
 forall i, subst_env g v prefix 0 E i ≡
   tenv g v (List.rev Δ) E (map (interp g v E) args) i.
Proof.
 intros instantiated i.
 refine (trans _ (context_subst_env g v Δ args prefix instantiated E i)).
 unfold subst_env, ctx_env.
 rw (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l i)) Nat.sub_0_r.
 destruct (Nat.ltb_spec i #|prefix|) as [inside|outside].
 - rw (nth_indep _ _ (interp g v E (tRel 0)));
     [rw length_map; exact inside|].
   rw map_nth. apply interp_ext. intros j. reflexivity.
 - reflexivity.
Qed.

(** A local source context is permitted: only parameter variables can occur
    in the checked constructor telescope and its indices. *)
Lemma substituted_prefix_parameter_agreement g v container args prefix E :
 context_subst container.(ind_params) args prefix ->
 tclosed (fun _ => true) 0 (ptel container) ->
 forall i, i < #|container.(ind_params)| ->
 subst_env g v prefix 0 E i ≡ penv g v container (map (interp g v E) args) i.
Proof.
 intros instantiated scoped i bound.
 refine (trans (substituted_prefix_context_environment g v _ _ _ _ instantiated i) _).
 unfold penv, ptel.
 apply (sndS (tclosed_sem g v (fun _ => true) 0 (List.rev (ind_params container))
   E junk (map (interp g v E) args) scoped (fun j bad => match Nat.nlt_0_r j bad with end))).
 now rw List.length_rev Nat.add_0_r.
Qed.

Lemma substituted_prefix_constructor_fits g v container body k cd args prefix E iv bs :
 context_subst container.(ind_params) args prefix ->
 tclosed (fun _ => true) 0 (ptel container) ->
 nth_error body.(ind_ctors) k = Some cd ->
 tclosed (fun _ => true) #|container.(ind_params)| (ctel cd) ->
 All (wfm (fun _ => true) (#|ctel cd| + #|container.(ind_params)|)) cd.(cstr_indices) ->
 (ctor_fits g v container body (map (interp g v E) args) iv k bs ↔
  (#|bs| ≡ context_assumptions cd.(cstr_args) ∧
   tsat g v (ctel cd) (subst_env g v prefix 0 E) bs ∧
   map (interp g v (tenv g v (ctel cd) (subst_env g v prefix 0 E) bs)) cd.(cstr_indices) ≡ iv)).
Proof.
 intros instantiated params found fields indices.
 assert (agree : forall i, i < #|container.(ind_params)| ->
   subst_env g v prefix 0 E i ≡ penv g v container (map (interp g v E) args) i).
 { exact (substituted_prefix_parameter_agreement g v container args prefix E instantiated params). }
 pose proof (tclosed_sem g v (fun _ => true) #|container.(ind_params)| (ctel cd)
   (subst_env g v prefix 0 E) (penv g v container (map (interp g v E) args)) bs fields agree) as [sat env].
 assert (values : map (interp g v (tenv g v (ctel cd) (subst_env g v prefix 0 E) bs)) cd.(cstr_indices) ≡
   map (interp g v (tenv g v (ctel cd) (penv g v container (map (interp g v E) args)) bs)) cd.(cstr_indices)).
 { induction indices as [|t ts ready rest IH]; cbn; [reflexivity|].
   apply fequal2; [|exact IH]. apply (interp_closed g v (#|ctel cd| + #|container.(ind_params)|) t _ _ (fun _ => true) ready).
   intros i bound. exact (env i bound). }
 unfold ctor_fits, cindices. rw found. split.
 - intros [count [typed result]]. split; [exact count|].
   split; [exact (sndS sat typed)|exact (trans values result)].
 - intros [count [typed result]]. split; [exact count|].
   split; [exact (fstS sat typed)|exact (trans (sym values) result)].
Qed.

(** A positive instantiated telescope transports the original source fields
    when its actual parameter values change with the recursive candidate. *)
Theorem positive_instantiated_telescope_mono g0 owner bound md result result_ind result_u
 prefix T indices R R' v E bs :
 postel owner md result (subst_telescope prefix 0 T)
   (tInd result_ind result_u (map (subst prefix #|T|) indices)) ->
 fam_le R R' ->
 tsat (gfam g0 owner bound R) v T (subst_env (gfam g0 owner bound R) v prefix 0 E) bs ->
 (tsat (gfam g0 owner bound R') v T (subst_env (gfam g0 owner bound R') v prefix 0 E) bs) ∧
 (map (interp (gfam g0 owner bound R) v
       (tenv (gfam g0 owner bound R) v T (subst_env (gfam g0 owner bound R) v prefix 0 E) bs)) indices ≡
  map (interp (gfam g0 owner bound R') v
       (tenv (gfam g0 owner bound R') v T (subst_env (gfam g0 owner bound R') v prefix 0 E) bs)) indices).
Proof.
 intros positive growth typed.
 pose proof (postel_mono g0 owner bound md result (subst_telescope prefix 0 T)
   (tInd result_ind result_u (map (subst prefix #|T|) indices)) positive result_ind result_u _ eq_refl
   R R' growth v E bs) as [step same].
 split.
 - apply (fstS (tsat_substituted_prefix _ _ _ _ _ _)).
   apply step. exact (sndS (tsat_substituted_prefix _ _ _ _ _ _) typed).
 - exact (trans (sym (map_interp_substituted_prefix_conclusion _ _ _ _ _ _ _))
     (trans same (map_interp_substituted_prefix_conclusion _ _ _ _ _ _ _))).
Qed.

(** Constructor fitting remains valid when a recursive parameter changes.
    [context_subst] also accounts for definitions in the parameter context. *)
Theorem positive_instantiated_constructor_fits_mono g owner bound owner_md result
  result_ind result_u container body k cd args prefix R R' v iv bs :
 context_subst container.(ind_params) args prefix ->
 nth_error body.(ind_ctors) k = Some cd ->
 postel owner owner_md result (subst_telescope prefix 0 (ctel cd))
   (tInd result_ind result_u (map (subst prefix #|ctel cd|) cd.(cstr_indices))) ->
 fam_le R R' ->
 ctor_fits (gfam g owner bound R) v container body
   (map (interp (gfam g owner bound R) v junk) args) iv k bs ->
 ctor_fits (gfam g owner bound R') v container body
   (map (interp (gfam g owner bound R') v junk) args) iv k bs.
Proof.
 intros instantiated found positive growth fits.
 unfold ctor_fits in fits |- *. rw found in fits |- *.
 destruct fits as [length [typed indices]]. split; [exact length|].
 set (left := gfam g owner bound R).
 set (right := gfam g owner bound R').
 assert (leftenv : forall i, subst_env left v prefix 0 junk i ≡
   penv left v container (map (interp left v junk) args) i).
 { intro i. exact (substituted_prefix_context_environment left v _ _ _ _ instantiated i). }
 assert (rightenv : forall i, subst_env right v prefix 0 junk i ≡
   penv right v container (map (interp right v junk) args) i).
 { intro i. exact (substituted_prefix_context_environment right v _ _ _ _ instantiated i). }
 assert (input : tsat left v (ctel cd) (subst_env left v prefix 0 junk) bs).
 { eapply tsat_ext; [intro i; apply sym, leftenv|exact typed]. }
 pose proof (positive_instantiated_telescope_mono g owner bound owner_md result result_ind result_u
   prefix (ctel cd) cd.(cstr_indices) R R' v junk bs positive growth input) as [output same].
 split.
 - eapply tsat_ext; [exact rightenv|exact output].
 - unfold cindices in indices |- *.
   pose proof (map_interp_ext right v
     (tenv right v (ctel cd) (subst_env right v prefix 0 junk) bs)
     (tenv right v (ctel cd) (penv right v container (map (interp right v junk) args)) bs)
     cd.(cstr_indices) (tenv_ext _ _ _ _ _ _ rightenv)) as environments.
   pose proof (map_interp_ext left v
     (tenv left v (ctel cd) (subst_env left v prefix 0 junk) bs)
     (tenv left v (ctel cd) (penv left v container (map (interp left v junk) args)) bs)
     cd.(cstr_indices) (tenv_ext _ _ _ _ _ _ leftenv)) as old_environments.
   exact (trans (sym (trans same environments)) (trans old_environments indices)).
Qed.

(** The same transport works inside an enclosing constructor context. *)
Theorem positive_instantiated_constructor_fits_in_context g owner bound owner_md result
  result_ind result_u container body k cd args prefix R R' v E iv bs :
 context_subst container.(ind_params) args prefix ->
 tclosed (fun _ => true) 0 (ptel container) ->
 nth_error body.(ind_ctors) k = Some cd ->
 tclosed (fun _ => true) #|container.(ind_params)| (ctel cd) ->
 All (wfm (fun _ => true) (#|ctel cd| + #|container.(ind_params)|)) cd.(cstr_indices) ->
 postel owner owner_md result (subst_telescope prefix 0 (ctel cd))
   (tInd result_ind result_u (map (subst prefix #|ctel cd|) cd.(cstr_indices))) ->
 fam_le R R' ->
 ctor_fits (gfam g owner bound R) v container body
   (map (interp (gfam g owner bound R) v E) args) iv k bs ->
 ctor_fits (gfam g owner bound R') v container body
   (map (interp (gfam g owner bound R') v E) args) iv k bs.
Proof.
 intros instantiated params found fields indices positive growth fits.
 pose proof (substituted_prefix_constructor_fits (gfam g owner bound R) v container body k cd
   args prefix E iv bs instantiated params found fields indices) as [left _].
 pose proof (substituted_prefix_constructor_fits (gfam g owner bound R') v container body k cd
   args prefix E iv bs instantiated params found fields indices) as [_ right].
 destruct (left fits) as [count [typed indices_match]].
 pose proof (positive_instantiated_telescope_mono g owner bound owner_md result result_ind result_u
   prefix (ctel cd) cd.(cstr_indices) R R' v E bs positive growth typed) as [output same].
 apply right. split; [exact count|]. split; [exact output|].
 exact (trans (sym same) indices_match).
Qed.

(** Lifting the constructor result gives monotonicity of the source family
    even when its actual parameters interpret differently in each candidate. *)
Theorem positive_instantiated_source_mono g owner bound owner_md result result_ind result_u
  container body u args prefix R R' v iv :
 context_subst container.(ind_params) args prefix ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   postel owner owner_md result (subst_telescope prefix 0 (ctel cd))
     (tInd result_ind result_u (map (subst prefix #|ctel cd|) cd.(cstr_indices)))) ->
 fam_le R R' ->
 ind_sem (gfam g owner bound R) container body u v
   (map (interp (gfam g owner bound R) (subst_instance_valuation u v) junk) args ++ iv) ⊂
 ind_sem (gfam g owner bound R') container body u v
   (map (interp (gfam g owner bound R') (subst_instance_valuation u v) junk) args ++ iv).
Proof.
 intros instantiated parameters positive growth x member.
 have count : #|map (interp (gfam g owner bound R) (subst_instance_valuation u v) junk) args| = container.(ind_npars).
 { rw length_map parameters. exact (context_subst_length2 instantiated). }
 have count' : #|map (interp (gfam g owner bound R') (subst_instance_valuation u v) junk) args| = container.(ind_npars).
 { rw length_map parameters. exact (context_subst_length2 instantiated). }
 pose proof (ind_sem_elim (gfam g owner bound R) container body u v _ iv x count member) as value.
 destruct value as [k [bs [same fits]]].
 destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|unfold ctor_fits in fits; rw found in fits; destruct fits].
 pose proof (positive_instantiated_constructor_fits_mono g owner bound owner_md result result_ind result_u
   container body k cd args prefix R R' (subst_instance_valuation u v) iv bs instantiated found
   (positive k cd found) growth fits) as transported.
 pose proof (ind_sem_intro (gfam g owner bound R') container body k u v _ iv bs count' transported) as present.
 unfold ctor_sem in present. rw skipn_all_app_eq // in present.
 exact (transpS (fun y => y ∈ ind_sem (gfam g owner bound R') container body u v
   (map (interp (gfam g owner bound R') (subst_instance_valuation u v) junk) args ++ iv)) (sym same) present).
Qed.

Theorem positive_instantiated_source_in_context g owner bound owner_md result result_ind result_u
  container body u args prefix R R' v E iv :
 context_subst container.(ind_params) args prefix ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 tclosed (fun _ => true) 0 (ptel container) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   (tclosed (fun _ => true) #|container.(ind_params)| (ctel cd) *
    All (wfm (fun _ => true) (#|ctel cd| + #|container.(ind_params)|)) cd.(cstr_indices) *
    postel owner owner_md result (subst_telescope prefix 0 (ctel cd))
      (tInd result_ind result_u (map (subst prefix #|ctel cd|) cd.(cstr_indices))))%type) ->
 fam_le R R' ->
 ind_sem (gfam g owner bound R) container body u v
   (map (interp (gfam g owner bound R) (subst_instance_valuation u v) E) args ++ iv) ⊂
 ind_sem (gfam g owner bound R') container body u v
   (map (interp (gfam g owner bound R') (subst_instance_valuation u v) E) args ++ iv).
Proof.
 intros instantiated parameters params constructors growth x member.
 have count : #|map (interp (gfam g owner bound R) (subst_instance_valuation u v) E) args| = container.(ind_npars).
 { rw length_map parameters. exact (context_subst_length2 instantiated). }
 have count' : #|map (interp (gfam g owner bound R') (subst_instance_valuation u v) E) args| = container.(ind_npars).
 { rw length_map parameters. exact (context_subst_length2 instantiated). }
 pose proof (ind_sem_elim (gfam g owner bound R) container body u v _ iv x count member) as value.
 destruct value as [k [bs [same fits]]].
 destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|unfold ctor_fits in fits; rw found in fits; destruct fits].
 destruct (constructors k cd found) as [[fields indices] positive].
 pose proof (positive_instantiated_constructor_fits_in_context g owner bound owner_md result result_ind result_u
   container body k cd args prefix R R' (subst_instance_valuation u v) E iv bs instantiated params found
   fields indices positive growth fits) as transported.
 pose proof (ind_sem_intro (gfam g owner bound R') container body k u v _ iv bs count' transported) as present.
 unfold ctor_sem in present. rw skipn_all_app_eq // in present.
 exact (transpS (fun y => y ∈ ind_sem (gfam g owner bound R') container body u v
   (map (interp (gfam g owner bound R') (subst_instance_valuation u v) E) args ++ iv)) (sym same) present).
Qed.

(** Source checking supplies all scoping premises for the constructor
    monotonicity transport; only positivity of the instantiated telescopes
    remains to be established by the generic expansion. *)
Theorem checked_positive_instantiated_source_in_context {cf : checker_flags}
 univs retro kn container rest
 (wfbase : wf (mk_global_env univs rest retro))
 (fresh : fresh_global kn rest) (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs container.(ind_universes))
 (checked : on_inductive (lift_typing typing)
   (mk_global_env univs rest retro,container.(ind_universes)) kn container)
 j body (found : nth_error container.(ind_bodies) j = Some body)
 g owner bound owner_md result result_ind result_u u args prefix R R' v E iv :
 context_subst container.(ind_params) args prefix ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   postel owner owner_md result (subst_telescope prefix 0 (ctel cd))
      (tInd result_ind result_u (map (subst prefix #|ctel cd|) cd.(cstr_indices)))) ->
 fam_le R R' ->
 ind_sem (gfam g owner bound R) container body u v
   (map (interp (gfam g owner bound R) (subst_instance_valuation u v) E) args ++ iv) ⊂
 ind_sem (gfam g owner bound R') container body u v
   (map (interp (gfam g owner bound R') (subst_instance_valuation u v) E) args ++ iv).
Proof.
 intros instantiated parameters positive growth.
 pose proof (nested_checked_constructor_scoped univs retro kn container rest
   wfbase fresh modeled legal checked j body) as scoped.
 apply (positive_instantiated_source_in_context g owner bound owner_md result result_ind result_u
   container body u args prefix R R' v E iv instantiated parameters).
 - exact (nested_checked_parameter_scoped univs retro kn container rest
     wfbase modeled checked).
 - intros k cd present. destruct (scoped k cd found present) as [params [fields indices]].
   exact (fields, (forallb_All _ _ indices), positive k cd present).
 - exact growth.
Qed.

(** The materialized outer constructor supplies the positivity certificate
    required by the ordinary model telescope when its fields have that shape. *)
Lemma material_outer_plain_telescope {cf : checker_flags} {gc : GuardChecker}
 abstracts Σ owner md result Γ source expansion Δ s conclusion :
 generic_container_expansion_using abstracts Σ owner md [] Γ (mkInd owner result)
   (abstract_ind_instance md) source expansion ->
 material_constructor_term owner (abstract_ind_instance md) (mkInd owner result)
   (abstract_ind_instance md) expansion = it_mkProd_or_LetIn Δ s conclusion ->
 plain_tel owner Δ -> postel owner md result (List.rev Δ) conclusion.
Proof.
 intros expanded shape plain.
 eapply (postel_of_generic abstracts Σ owner md result #|Δ| Γ Δ s conclusion eq_refl plain).
 rw -shape. eapply generic_material_outer_positive; [exact expanded|reflexivity|reflexivity|reflexivity].
Qed.

(** A generic certificate closes the positivity premise for every
    instantiated constructor whose telescope has the ordinary model shape. *)
Theorem checked_generic_plain_source_in_context {cf : checker_flags}
 abstracts univs retro kn container rest
 (wfbase : wf (mk_global_env univs rest retro))
 (fresh : fresh_global kn rest) (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs container.(ind_universes))
 (checked : on_inductive (lift_typing typing)
   (mk_global_env univs rest retro,container.(ind_universes)) kn container)
 j body (found : nth_error container.(ind_bodies) j = Some body)
 g owner bound owner_md result Γ u args prefix R R' v E iv :
 context_subst container.(ind_params) args prefix ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   let fields := subst_telescope prefix 0 (ctel cd) in
   let indices := map (subst prefix #|ctel cd|) cd.(cstr_indices) in
   plain_tel owner (List.rev fields) *
   generic_positive_constructor_using abstracts (mk_global_env univs rest retro,container.(ind_universes))
     owner owner_md result Γ
     (it_mkProd_or_LetIn (List.rev fields) Sort.type0
       (tInd (mkInd owner result) (abstract_ind_instance owner_md) indices)))%type ->
 fam_le R R' ->
 ind_sem (gfam g owner bound R) container body u v
   (map (interp (gfam g owner bound R) (subst_instance_valuation u v) E) args ++ iv) ⊂
 ind_sem (gfam g owner bound R') container body u v
   (map (interp (gfam g owner bound R') (subst_instance_valuation u v) E) args ++ iv).
Proof.
 intros instantiated parameters positive growth.
 eapply (checked_positive_instantiated_source_in_context univs retro kn container rest wfbase fresh modeled legal checked
   j body found g owner bound owner_md result (mkInd owner result) (abstract_ind_instance owner_md)
   u args prefix R R' v E iv); try eassumption.
 intros k cd present. destruct (positive k cd present) as [plain cert].
 pose proof (postel_of_generic abstracts _ owner owner_md result _ Γ
   (List.rev (subst_telescope prefix 0 (ctel cd))) Sort.type0
   (tInd (mkInd owner result) (abstract_ind_instance owner_md)
     (map (subst prefix #|ctel cd|) cd.(cstr_indices))) eq_refl plain cert) as telescope.
 now rw List.rev_involutive in telescope.
Qed.

Lemma constructor_observation_mono g g' md body u v v' args args' k :
 (forall bs,
  ctor_fits g (subst_instance_valuation u v) md body
    (firstn md.(ind_npars) args) (skipn md.(ind_npars) args) k bs ->
  ctor_fits g' (subst_instance_valuation u v') md body
    (firstn md.(ind_npars) args') (skipn md.(ind_npars) args') k bs) ->
 constructor_observation g md body u v args k ⊂ constructor_observation g' md body u v' args' k.
Proof.
 intros fit encoded present.
 apply (fstS (constructor_observation_values g md body u v args k encoded)) in present.
 apply (sndS (constructor_observation_values g' md body u v' args' k encoded)).
 destruct present as [bs [same valid]]. exists bs. split; [exact same|now apply fit].
Qed.
(** Assumption-only parameter telescopes do not inspect the recursive
    interpretation when they construct the parameter environment. *)
Lemma assumption_telescope_environment_agree g1 g2 v T :
 All (fun d : context_decl => d.(decl_body) = None) T ->
 forall γ bs i, tenv g1 v T γ bs i ≡ tenv g2 v T γ bs i.
Proof.
 intro assumptions. induction assumptions as [|d T hd ht IH]; intros γ bs i; cbn.
 - reflexivity.
 - cbn. rw hd. apply IH.
Qed.

(** A positive constructor telescope transports its actual field assignment
    and result indices as the candidate family grows.  Agreement of the
    parameter environments isolates the remaining parameter-dependence proof. *)
Lemma positive_constructor_fits_mono g0 owner bound owner_md result T result_ind result_u
  container body k cd R R' v pv iv bs :
 nth_error body.(ind_ctors) k = Some cd ->
 T = ctel cd ->
 postel owner owner_md result T (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 (forall i, penv (gfam g0 owner bound R) v container pv i ≡
            penv (gfam g0 owner bound R') v container pv i) ->
 ctor_fits (gfam g0 owner bound R) v container body pv iv k bs ->
 ctor_fits (gfam g0 owner bound R') v container body pv iv k bs.
Proof.
 intros found -> positive growth parameters fits.
 unfold ctor_fits in fits |- *. rw found in fits |- *.
 destruct fits as [length [typed indices]]. split; [exact length|].
 pose proof (postel_mono g0 owner bound owner_md result (ctel cd)
   (tInd result_ind result_u cd.(cstr_indices)) positive result_ind result_u
   cd.(cstr_indices) eq_refl R R' growth v (penv (gfam g0 owner bound R) v container pv) bs)
   as [typing_mono index_agree].
 split.
 - eapply tsat_ext; [exact parameters|now apply typing_mono].
 - unfold cindices in indices |- *.
   pose proof (map_interp_ext (gfam g0 owner bound R') v
     (tenv (gfam g0 owner bound R') v (ctel cd) (penv (gfam g0 owner bound R) v container pv) bs)
     (tenv (gfam g0 owner bound R') v (ctel cd) (penv (gfam g0 owner bound R') v container pv) bs)
     cd.(cstr_indices) (tenv_ext _ _ _ _ _ _ parameters)) as environments.
   exact (trans (sym (trans index_agree environments)) indices).
Qed.

Lemma positive_constructor_observation_mono g0 owner bound owner_md result result_ind result_u
  container body k cd R R' u v args :
 nth_error body.(ind_ctors) k = Some cd ->
 postel owner owner_md result (ctel cd) (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 (forall i, penv (gfam g0 owner bound R) (subst_instance_valuation u v) container
    (firstn container.(ind_npars) args) i ≡
  penv (gfam g0 owner bound R') (subst_instance_valuation u v) container
    (firstn container.(ind_npars) args) i) ->
 constructor_observation (gfam g0 owner bound R) container body u v args k ⊂
 constructor_observation (gfam g0 owner bound R') container body u v args k.
Proof.
 intros found positive growth parameters. apply constructor_observation_mono.
 intros bs fits. eapply positive_constructor_fits_mono; eauto.
Qed.

Corollary positive_constructor_observation_mono_assumptions
  g0 owner bound owner_md result result_ind result_u container body k cd R R' u v args :
 nth_error body.(ind_ctors) k = Some cd ->
 All (fun d : context_decl => d.(decl_body) = None) (ptel container) ->
 postel owner owner_md result (ctel cd) (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 constructor_observation (gfam g0 owner bound R) container body u v args k ⊂
 constructor_observation (gfam g0 owner bound R') container body u v args k.
Proof.
 intros found assumptions positive growth.
 eapply positive_constructor_observation_mono; [exact found|exact positive|exact growth|].
 intros i. unfold penv. apply assumption_telescope_environment_agree. exact assumptions.
Qed.

(** Parameters from an older block can also contain definitions: when their
    syntax omits the new owner, both candidate interpretations agree on them. *)
Corollary positive_constructor_observation_mono_noocc
  g0 owner bound owner_md result result_ind result_u container body k cd R R' u v args :
 nth_error body.(ind_ctors) k = Some cd ->
 Forall (fun d : context_decl => no_ind_occ owner d.(decl_type) /\
   option_default (no_ind_occ owner) d.(decl_body) true) (ptel container) ->
 postel owner owner_md result (ctel cd) (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 constructor_observation (gfam g0 owner bound R) container body u v args k ⊂
 constructor_observation (gfam g0 owner bound R') container body u v args k.
Proof.
 intros found absent positive growth.
 eapply positive_constructor_observation_mono; [exact found|exact positive|exact growth|].
 apply penv_agree. eapply tagree_noocc; [intros; reflexivity|apply gfam_agree|exact absent].
Qed.

Lemma context_absence_to_forall owner (Γ : context) :
 test_context (no_ind_occ owner) Γ ->
 Forall (fun d : context_decl => no_ind_occ owner d.(decl_type) /\
   option_default (no_ind_occ owner) d.(decl_body) true) Γ.
Proof.
 induction Γ as [|d Γ IH]; cbn; [constructor|].
 intros valid. apply andb_true_iff in valid as [tail head].
 apply andb_true_iff in head as [body ty].
 constructor; [now split|now apply IH].
Qed.

(** A declared container's parameter context is owner-free when the owner is
    fresh for its checked prefix. This includes local definitions. *)
Lemma declared_parameters_omit_fresh_owner {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect} Σ owner ind block body :
 wf Σ -> fresh_global owner Σ.(declarations) ->
 declared_inductive Σ ind block body ->
 Forall (fun d : context_decl => no_ind_occ owner d.(decl_type) /\
   option_default (no_ind_occ owner) d.(decl_body) true) (ptel block).
Proof.
 intros valid fresh declared. unfold ptel. apply Forall_rev.
 pose proof (on_declared_inductive (wfΣ := valid) declared) as checked.
 apply context_absence_to_forall.
 exact (typing_context_fresh_absent (Σ := (Σ, ind_universes block)) owner (ind_params block) valid fresh (onParams checked.1)).
Qed.

Theorem declared_positive_constructor_observation_mono
 {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 Σ owner ind container body g0 bound owner_md result result_ind result_u k cd R R' u v args :
 wf Σ -> fresh_global owner Σ.(declarations) ->
 declared_inductive Σ ind container body ->
 nth_error body.(ind_ctors) k = Some cd ->
 postel owner owner_md result (ctel cd) (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 constructor_observation (gfam g0 owner bound R) container body u v args k ⊂
 constructor_observation (gfam g0 owner bound R') container body u v args k.
Proof.
 intros valid fresh declared found positive growth.
 eapply positive_constructor_observation_mono_noocc; [exact found| |exact positive|exact growth].
 exact (declared_parameters_omit_fresh_owner Σ owner ind container body valid fresh declared).
Qed.

Section Source.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (origin : generic_copy_origin Σ owner md copy).
Theorem generic_constructor_source_mono_from_fits g v E g' v' E' :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 (forall k bs, k < #|(gco_body _ _ _ _ origin).(ind_ctors)| ->
  ctor_fits g (subst_instance_valuation copy.(nncopy_instance) v)
    (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
    (firstn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g v E))
    (skipn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g v E)) k bs ->
  ctor_fits g' (subst_instance_valuation copy.(nncopy_instance) v')
    (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
    (firstn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g' v' E'))
    (skipn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g' v' E')) k bs) ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments copy g v E) ⊂
 ind_sem g' (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v' (generic_constructor_arguments copy g' v' E').
Proof.
 intros informative fit. apply generic_constructor_source_mono; [exact informative|].
 intros k bounded encoded present.
 unfold generic_constructor_index in present |- *.
 pose proof (constructor_observation_lookup g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) copy.(nncopy_instance) v (generic_constructor_arguments copy g v E) k bounded) as left.
 pose proof (constructor_observation_lookup g' (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) copy.(nncopy_instance) v' (generic_constructor_arguments copy g' v' E') k bounded) as right.
 apply (transpS (fun data => encoded ∈ data) (sym right)).
 eapply constructor_observation_mono; [intros bs valid; exact (fit k bs bounded valid)|].
 exact (transpS (fun data => encoded ∈ data) left present).
Qed.
(** The remaining syntactic premise is the positive telescope supplied for
    each opened constructor; checked-prefix freshness supplies the parameter
    agreement and the result-index guards are preserved by [postel_mono]. *)
Theorem generic_source_mono_from_positive_telescopes {gcc : GuardCheckerCorrect}
 g0 bound R R' v E E' :
 wf Σ.1 -> fresh_global owner Σ.1.(declarations) ->
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 fam_le R R' ->
 generic_constructor_arguments copy (gfam g0 owner bound R) v E ≡
 generic_constructor_arguments copy (gfam g0 owner bound R') v E' ->
 (forall k cd, nth_error (gco_body _ _ _ _ origin).(ind_ctors) k = Some cd ->
   ∑ result result_ind result_u,
     postel owner md result (ctel cd) (tInd result_ind result_u cd.(cstr_indices))) ->
 ind_sem (gfam g0 owner bound R) (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments copy (gfam g0 owner bound R) v E) ⊂
 ind_sem (gfam g0 owner bound R') (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments copy (gfam g0 owner bound R') v E').
Proof.
 intros valid fresh informative growth arguments positive.
 apply generic_constructor_source_mono_from_fits; [exact informative|].
 intros k bs bounded fits.
 destruct (nth_error (gco_body _ _ _ _ origin).(ind_ctors) k) as [cd|] eqn:found.
 2:{ apply nth_error_None in found. lia. }
 destruct (positive k cd found) as [result [result_ind [result_u telescope]]].
 apply (transpS (fun args => ctor_fits (gfam g0 owner bound R')
   (subst_instance_valuation copy.(nncopy_instance) v) (gco_block _ _ _ _ origin)
   (gco_body _ _ _ _ origin) (firstn (gco_block _ _ _ _ origin).(ind_npars) args)
   (skipn (gco_block _ _ _ _ origin).(ind_npars) args) k bs) arguments).
 eapply positive_constructor_fits_mono; [exact found|reflexivity|exact telescope|exact growth| |exact fits].
 apply penv_agree. eapply tagree_noocc; [intros; reflexivity|apply gfam_agree|].
 eapply declared_parameters_omit_fresh_owner; [exact valid|exact fresh|exact (gco_declared _ _ _ _ origin)].
Qed.

End Source.
End ModelNestedObservationMonotonicity.

(* ---- run 212: merged from ModelNestedProjectionParameterLets.v ---- *)
Module ModelNestedProjectionParameterLets.
(** Interpret projection observations through parameter substitutions, including
    definitions in the original source parameter telescope. *)
Import Stdlib.ssr.ssreflect Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICUnivSubst MetaRocq.PCUIC.PCUICContextSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedGenericCopyCaptures MetaRocq.SetModel.Nested.NestedGenericMaterialCaptures MetaRocq.SetModel.NestedUnaryObservations.
Module ModelNestedProjectionParameterLets (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedObservationMonotonicity.ModelNestedObservationMonotonicity Z C.
Import L.
Set Default Goal Selector "!".
Lemma projected_parameter_substitution g v E u container args prefix i :
 genv_ok g -> context_subst container.(ind_params)@[u] args prefix ->
 tclosed (fun _ => true) 0 (ptel container) -> i < #|container.(ind_params)| ->
 penv g (subst_instance_valuation u v) container (map (interp g v E) args) i ≡
 interp g v E (nth i prefix (tRel 0)).
Proof.
 intros good substituted scoped bound.
 set (values := map (interp g v E) args).
 set (w := subst_instance_valuation u v).
 assert (ambient : tenv g v (List.rev (subst_instance u container.(ind_params))) E values i ≡
   penv g w container values i).
 { refine (trans (sndS (tsat_subst_instance g v u
       container.(ind_params) E values good) i) _).
   unfold penv, ptel, w.
   apply (sndS (tclosed_sem g (subst_instance_valuation u v)
     (fun _ => true) 0 (List.rev container.(ind_params)) E junk values
     scoped (fun j bad => match Nat.nlt_0_r j bad with end))).
   now rw List.length_rev Nat.add_0_r. }
 refine (trans (sym ambient) _).
 refine (trans (sym (substituted_prefix_context_environment g v _ _ _ E substituted i)) _).
 unfold subst_env. rw (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l i)) Nat.sub_0_r.
 have length_prefix : #|prefix| = #|container.(ind_params)|.
 { symmetry. exact (eq_trans (eq_sym (subst_instance_length u container.(ind_params)))
     (context_subst_length substituted)). }
 have inside : i < #|prefix| by lia.
 rw (proj2 (Nat.ltb_lt _ _) inside).
 apply interp_ext. intro j. reflexivity.
Qed.
Section ProjectionParameters.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (origin : generic_copy_origin Σ owner md copy)
 (view : unary_observation_view (gco_body _ _ _ _ origin)).
Let block := gco_block _ _ _ _ origin.
Let actual := firstn block.(ind_npars) copy.(nncopy_arguments).
Theorem nested_generic_projection_index_substitution g v E p pu params sort i prefix :
 uov_type _ view = tProj p pu params sort (tRel i) ->
 Sort.is_propositional sort = false -> genv_ok g ->
 context_subst block.(ind_params)@[copy.(nncopy_instance)] actual prefix ->
 tclosed (fun _ => true) 0 (ptel block) -> i < #|block.(ind_params)| ->
 nested_generic_observation_index Σ owner md copy origin view g v E ≡
 dnth p.(proj_arg) (psnd (interp g v E (nth i prefix (tRel 0)))).
Proof.
 intros shape informative good substituted scoped bound.
 refine (trans (nested_generic_projection_index Σ owner md copy origin view g v E
   p pu params sort i shape informative) _).
 apply fequal. apply fequal.
 exact (projected_parameter_substitution g v E copy.(nncopy_instance)
   block actual prefix i good substituted scoped bound).
Qed.
(** Definitions in the parameter telescope are represented by the computed
    substitution; only the selected substituted term must omit the owner. *)
Theorem nested_generic_projection_substitution_candidates rest X Y v E p pu params sort i prefix :
 uov_type _ view = tProj p pu params sort (tRel i) ->
 Sort.is_propositional sort = false ->
 genv_ok (gAr rest owner md X) -> genv_ok (gAr rest owner md Y) ->
 context_subst block.(ind_params)@[copy.(nncopy_instance)] actual prefix ->
 tclosed (fun _ => true) 0 (ptel block) -> i < #|block.(ind_params)| ->
 no_ind_occ owner (nth i prefix (tRel 0)) ->
 nested_generic_observation_index Σ owner md copy origin view (gAr rest owner md X) v E ≡
 nested_generic_observation_index Σ owner md copy origin view (gAr rest owner md Y) v E.
Proof.
 intros shape informative goodX goodY substituted scoped bound absent.
 refine (trans (nested_generic_projection_index_substitution (gAr rest owner md X) v E
   p pu params sort i prefix shape informative goodX substituted scoped bound) _).
 refine (trans _ (sym (nested_generic_projection_index_substitution (gAr rest owner md Y) v E
   p pu params sort i prefix shape informative goodY substituted scoped bound))).
 apply fequal. apply fequal. eapply interp_genv_noocc; [| |exact absent].
 - intros. reflexivity.
 - apply gV_agree.
Qed.
Theorem nested_generic_projection_substitution_source rest X Y v E p pu params sort i prefix :
 generic_material_leaf_observation Σ owner md copy origin = Some view ->
 uov_type _ view = tProj p pu params sort (tRel i) ->
 Sort.is_propositional sort = false ->
 genv_ok (gAr rest owner md X) -> genv_ok (gAr rest owner md Y) ->
 context_subst block.(ind_params)@[copy.(nncopy_instance)] actual prefix ->
 tclosed (fun _ => true) 0 (ptel block) -> i < #|block.(ind_params)| ->
 no_ind_occ owner (nth i prefix (tRel 0)) ->
 ind_sem (gAr rest owner md X) block (gco_body _ _ _ _ origin) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy origin (gAr rest owner md X) v E) ≡
 ind_sem (gAr rest owner md Y) block (gco_body _ _ _ _ origin) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy origin (gAr rest owner md Y) v E).
Proof.
 intros computed shape informative goodX goodY substituted scoped bound absent.
 exact (nested_generic_leaf_source_factorization Σ owner md copy origin view
   (gAr rest owner md X) v E (gAr rest owner md Y) v E computed
   (nested_generic_projection_substitution_candidates rest X Y v E p pu params sort i prefix
      shape informative goodX goodY substituted scoped bound absent)).
Qed.
End ProjectionParameters.
End ModelNestedProjectionParameterLets.
End ModelNestedProjectionParameterLets.
