(* Distributed under the terms of the MIT license. *)
(** * M3/M5 interface: copy correspondence for MVP specializations

    A container occurrence [tInd C u args] of a [nested_supported] source is
    compiled into copies of the bodies of [C] whose constructor fields are
    the fields of [C] with the container parameters replaced by [args]
    ([subst (List.rev args) q], at field depth [q]): recursive references of
    [C] become references to the copies, functions into such references keep
    their (specialized) domain, and every other field is specialized
    verbatim.  This file proves that such a specialization satisfies the M5
    certificate [blocks_corr] (fixed fields by interpretation commuting with
    the parameter substitution, [interp_subst]/[interp_closed]) and derives
    the [block_realization] instances.

    Universes (G2): the occurrence instance [uc] of the container may differ
    from the target's instance [ut]; the certificate then specializes the
    container fields at [uc] ([subst_instance uc], [nested_field_certb]'s
    [ui]), and the correspondence holds when [uc] is universe-closed
    ([closedu_instance 0 uc]), so that reading it under [ut] does not change
    it ([interp_subst_instance]).
    The specialization is checked by a decidable certificate
    [nested_copy_certb]; the semantic premise is that the container
    parameter values [As] are the interpretations of [args] in the target's
    parameter environment ([nested_copy_parameters_of_args] builds them for
    assumption parameters). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICReflect PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMutualDeclarations
 ModelNestedBlockRealization.
Set Default Goal Selector "!".

Module ModelNestedSupportedCorr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBlockRealization.ModelNestedBlockRealization Z C.

(** ** The decidable specialization certificate *)

Section Certificate.
Context (kn : kername) (md : mutual_inductive_body) (selc : nat -> bool)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
 (copies : list nat) (args : list term) (ui : Instance.t).

Definition nested_field_certb q (tc tt : term) : bool :=
 match classify_field kn selc (abstract_instance md.(ind_universes)) md.(ind_npars) q tc,
       classify_field kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q tt with
 | fk_rec b, fk_rec j => nth_error copies b == Some j
 | fk_pi _ s1 s2 X b, fk_pi _ s1' s2' X' j =>
   (nth_error copies b == Some j) && (subst_instance ui s1 == s1') && (subst_instance ui s2 == s2') &&
   wfm (fun _ => true) (q + md.(ind_npars)) X && (X' == subst (List.rev args) q (subst_instance ui X))
 | fk_fixed, fk_fixed =>
   wfm (fun _ => true) (q + md.(ind_npars)) tc && (tt == subst (List.rev args) q (subst_instance ui tc))
 | _, _ => false
 end.
Fixpoint nested_fields_certb q (Tc Tt : context) : bool :=
 match Tc, Tt with
 | [], [] => true
 | c :: Tc, t :: Tt => nested_field_certb q c.(decl_type) t.(decl_type) && nested_fields_certb (S q) Tc Tt
 | _, _ => false
 end.
Fixpoint nested_ctors_certb (Cc Ct : list constructor_body) : bool :=
 match Cc, Ct with
 | [], [] => true
 | c :: Cc, t :: Ct =>
   nested_fields_certb 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) && nested_ctors_certb Cc Ct
 | _, _ => false
 end.
Definition nested_body_certb b j : bool :=
 selc b && selt j &&
 match nth_error md.(ind_bodies) b, nth_error mt.(ind_bodies) j with
 | Some bc, Some bt => nested_ctors_certb bc.(ind_ctors) bt.(ind_ctors)
 | _, _ => false
 end.
Fixpoint nested_copies_certb b (cs : list nat) : bool :=
 match cs with
 | [] => true
 | j :: cs => nested_body_certb b j && nested_copies_certb (S b) cs
 end.
(** The certificate: every container body [b] with copy [j = copies[b]]
    corresponds to its copy constructor by constructor, field by field. *)
Definition nested_copy_certb : bool := nested_copies_certb 0 copies.

Lemma nested_copies_certb_nth b0 cs : nested_copies_certb b0 cs = true ->
 forall k j, nth_error cs k = Some j -> nested_body_certb (b0 + k) j = true.
Proof.
 induction cs as [|j' cs IH] in b0 |- *; intros h [|k] j found; cbn in found; try discriminate.
 - injection found as <-. move: h => /= /andP [h _]. now rw Nat.add_0_r.
 - move: h => /= /andP [_ h]. rw -plus_n_Sm. exact (IH (S b0) h k j found).
Qed.
End Certificate.


Section Correspondence.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 kn md selc (shc : block_shape kn md selc) (declared_c : declared_minductive Σ kn md)
 kt mt selt (sht : block_shape kt mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) md.(ind_universes) uc)
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (closed_uc : closedu_instance 0 uc)
 (copies : list nat) (args : list term) (As Bs : list ZFSet).
Let g := genv_of Σ.(declarations).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.

(** A universe-closed instance reads the same under every outer instance. *)
Lemma closedu_instance_vagree : vagree (subst_instance_valuation uc wt) wc.
Proof.
 exact (vagree_closedu_instance uc ut v closed_uc).
Qed.

Lemma closedu_instance_lvl s : lvl wt (subst_instance uc s) = lvl wc s.
Proof.
 unfold lvl. rw (subst_instance_sort_val uc s wt (subst_instance_valuation uc wt)) //.
 now rw (to_csort_agree _ _ s closedu_instance_vagree).
Qed.

(** The container parameters are the occurrence arguments, read in the
    target's parameter environment. *)
Definition nested_copy_parameters : SProp :=
 forall i, i < md.(ind_npars) ->
   penv g wc md As i ≡ interp g wt (penv g wt mt Bs) (nth i (List.rev args) (tRel 0)).

Context (hlen : #|args| = md.(ind_npars)) (hpars : nested_copy_parameters).

(** Fixed fields: interpretation commutes with the parameter substitution. *)
Lemma nested_fixed_field_corr q tc : wfm (fun _ => true) (q + md.(ind_npars)) tc ->
 interp g wc (block_env Σ md uc v As q) tc ≡
 interp g wt (block_env Σ mt ut v Bs q) (subst (List.rev args) q (subst_instance uc tc)).
Proof.
 intros closed. apply sym. refine (trans (interp_subst g wt _ _ _ _) _).
 refine (trans (interp_subst_instance g wt uc tc _ (genv_of_ok _)) _).
 refine (trans (interp_agree g _ wc tc _ (genv_of_ok _) closedu_instance_vagree) _).
 apply (interp_closed g wc (q + md.(ind_npars)) tc _ _ (fun _ => true) closed).
 intros n0 hn. unfold subst_env, block_env.
 destruct (Nat.ltb_spec n0 q) as [lt|ge]; [reflexivity|].
 destruct (Nat.ltb_spec (n0 - q) #|List.rev args|) as [lt2|ge2];
   [|rw List.length_rev hlen in ge2; lia].
 apply sym. refine (trans (hpars (n0 - q) ltac:(lia)) _).
 apply interp_ext. intros m. cbn.
 destruct (Nat.ltb_spec (q + m) q) as [bad|_]; [lia|]. now replace (q + m - q) with m by lia.
Qed.

Lemma nested_field_corr_of_cert q tc tt :
 nested_field_certb kn md selc kt mt selt copies args uc q tc tt = true ->
 field_corr Σ kn md selc kt mt selt v uc ut copies As Bs q tc tt.
Proof.
 unfold nested_field_certb, field_corr.
 destruct (classify_field kn selc _ _ q tc) as [b|na s1 s2 X b|];
   destruct (classify_field kt selt _ _ q tt) as [j|na' s1' s2' X' j|]; try discriminate.
 - destruct (eqb_spec (nth_error copies b) (Some j)) as [e|]; [|discriminate]. intros _.
   unfold copy_rel. rw e. now rw Nat.eqb_refl.
 - destruct (eqb_spec (nth_error copies b) (Some j)) as [e|]; [|discriminate].
   destruct (eqb_spec (subst_instance uc s1) s1') as [e1|]; [|discriminate].
   destruct (eqb_spec (subst_instance uc s2) s2') as [e2|]; [|discriminate].
   destruct (eqb_spec X' (subst (List.rev args) q (subst_instance uc X))) as [eX|]; [|rw andb_false_r; discriminate].
   cbn. rw andb_true_r. intro closed.
   subst s1' s2' X'. split; [|split].
   + unfold copy_rel. rw e. now rw Nat.eqb_refl.
   + rw -PCUICUnivSubst.product_subst_instance closedu_instance_lvl. reflexivity.
   + exact (nested_fixed_field_corr q X closed).
 - destruct (eqb_spec tt (subst (List.rev args) q (subst_instance uc tc))) as [e|]; [|rw andb_false_r; discriminate].
   rw andb_true_r. intro closed. subst tt. exact (nested_fixed_field_corr q tc closed).
Qed.

Lemma nested_fields_corr_of_cert Tc Tt q :
 nested_fields_certb kn md selc kt mt selt copies args uc q Tc Tt = true ->
 fields_corr Σ kn md selc kt mt selt v uc ut copies As Bs q Tc Tt.
Proof.
 induction Tc as [|c Tc IH] in Tt, q |- *; destruct Tt as [|t Tt]; cbn; try discriminate; [intros; exact ttS|].
 destruct (nested_field_certb kn md selc kt mt selt copies args uc q _ _) eqn:hf; [|discriminate]. cbn. intro hr.
 split; [exact (nested_field_corr_of_cert _ _ _ hf)|exact (IH Tt (S q) hr)].
Qed.

Lemma nested_ctors_corr_of_cert Cc Ct :
 nested_ctors_certb kn md selc kt mt selt copies args uc Cc Ct = true ->
 ctors_corr Σ kn md selc kt mt selt v uc ut copies As Bs Cc Ct.
Proof.
 induction Cc as [|c Cc IH] in Ct |- *; destruct Ct as [|t Ct]; cbn; try discriminate; [intros; exact ttS|].
 destruct (nested_fields_certb kn md selc kt mt selt copies args uc 0 _ _) eqn:hf; [|discriminate]. cbn. intro hr.
 split; [exact (nested_fields_corr_of_cert _ _ _ hf)|exact (IH Ct hr)].
Qed.

(** The M5 certificate from the decidable specialization certificate. *)
Theorem nested_compiled_blocks_corr :
 nested_copy_certb kn md selc kt mt selt copies args uc = true ->
 blocks_corr Σ kn md selc kt mt selt v uc ut copies As Bs.
Proof.
 intros cert b j found.
 have hb := nested_copies_certb_nth kn md selc kt mt selt copies args uc 0 copies cert b j found.
 cbn in hb. unfold nested_body_certb in hb.
 destruct (selc b); [|discriminate]. destruct (selt j); [|discriminate]. cbn in hb |- *.
 destruct (nth_error md.(ind_bodies) b), (nth_error mt.(ind_bodies) j); try discriminate.
 exact (nested_ctors_corr_of_cert _ _ hb).
Qed.

(** Each copy of the compiled target denotes the original container read at
    the occurrence arguments. *)
Theorem nested_compiled_block_realization b j :
 nested_copy_certb kn md selc kt mt selt copies args uc = true ->
 #|As| = md.(ind_npars) -> pars_fit g md wc As ->
 #|Bs| = mt.(ind_npars) -> pars_fit g mt wt Bs ->
 nth_error copies b = Some j ->
 block_original Σ kt j ut v Bs ≡ block_original Σ kn b uc v As.
Proof.
 intros cert. exact (block_realization Σ modeled kn md selc shc declared_c kt mt selt sht declared_t
   φ v valid uc instc ut instt copies As Bs b j (nested_compiled_blocks_corr cert)).
Qed.
End Correspondence.

(** Assumption parameters: the parameter values read off the occurrence
    arguments satisfy [nested_copy_parameters]. *)
Lemma nested_copy_parameters_of_args {cf : checker_flags} (Σ : global_env) md mt uc u v
 (args : list term) (Bs : list ZFSet) :
 PCUICLiftSubst.assumption_context md.(ind_params) -> #|md.(ind_params)| = md.(ind_npars) -> #|args| = md.(ind_npars) ->
 nested_copy_parameters Σ md mt v uc u args
   (map (interp (genv_of Σ.(declarations)) (subst_instance_valuation u v)
     (penv (genv_of Σ.(declarations)) (subst_instance_valuation u v) mt Bs)) args) Bs.
Proof.
 intros ass count hlen i hi. unfold penv, ptel.
 have hl : #|map (interp (genv_of Σ.(declarations)) (subst_instance_valuation u v)
     (penv (genv_of Σ.(declarations)) (subst_instance_valuation u v) mt Bs)) args| = #|md.(ind_params)|
   by (rw length_map; lia).
 refine (trans (tenv_assumption_context _ _ _ _ _ ass hl i ltac:(lia)) _).
 rw -map_rev. rw (@nth_indep _ _ i ∅ (interp (genv_of Σ.(declarations)) (subst_instance_valuation u v)
     (penv (genv_of Σ.(declarations)) (subst_instance_valuation u v) mt Bs) (tRel 0)));
   [rw length_map List.length_rev; lia|].
 rw map_nth. reflexivity.
Qed.
End ModelNestedSupportedCorr.
