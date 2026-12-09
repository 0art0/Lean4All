(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope ModelInductive NestedUnaryObservations.

(** * Constructor and unary observations of inductive interpretations

    Run 220 (S4): the nesting observation API, moved here from
    [Core/ModelInductive.v] so that the core has no nesting-specific
    material.  [ModelObservations] is a mixin: it is a functor over any
    module containing [ModelInductive] (the module type [ModelInductiveT]),
    and [Include ModelObservations.ModelObservations Z.] inside a model
    functor applies it to that functor's current contents.  The Nested
    roots that sit on the core/mutual chain include it
    ([ModelNestedPaths], [ModelNestedTypedReduction],
    [ModelNestedChecking]); [ModelInductiveObservations] is the plain
    instance over [ModelInductive].  Inside [Section Obs] the moved text
    passes the section variable [g] explicitly to the definitions of
    [ModelInductive]'s section [Ind] (which take it as first argument
    outside that section); the elaborated statements are unchanged. *)

Module Type ModelInductiveT (Z : IZFU).
Include ModelInductive.ModelInductive Z.
End ModelInductiveT.

Module ModelObservations (Import Z : IZFU) (Import I : ModelInductiveT Z).
Import L.

Set Default Goal Selector "!".

Section Obs.
Context (g : genv).

(** A metadata-derived observation; no field projection or payload erasure is
    supplied by the caller. This equation alone does not establish independence
    from the recursive candidate. *)
(** Full constructor observations retain dependent telescopes and result-index
    guards. The source is not required to have a unary or unindexed shape. *)
Definition constructor_observation mdecl idecl u v args k : ZFSet :=
 let w := subst_instance_valuation u v in
 let pv := firstn mdecl.(ind_npars) args in
 let iv := skipn mdecl.(ind_npars) args in
 match nth_error idecl.(ind_ctors) k with
 | Some cd => ZFcomp (tset g w (ctel cd) (penv g w mdecl pv))
     (fun encoded => exS (list ZFSet) (fun bs => encoded ≡ enc bs ∧
       ctor_fits g w mdecl idecl pv iv k bs))
 | None => ∅
 end.
Lemma constructor_observation_values mdecl idecl u v args k encoded :
 encoded ∈ constructor_observation mdecl idecl u v args k ↔
 exS (list ZFSet) (fun bs => encoded ≡ enc bs ∧
   ctor_fits g (subst_instance_valuation u v) mdecl idecl
     (firstn mdecl.(ind_npars) args) (skipn mdecl.(ind_npars) args) k bs).
Proof.
 unfold constructor_observation.
 destruct (nth_error idecl.(ind_ctors) k) as [cd|] eqn:found.
 - split.
   + intro member. apply ZFincomp in member. exact (sndS member).
   + intros [bs [encoded_eq fits]]. apply ZFincomp. split.
     * apply in_tset. exists bs. split; [exact encoded_eq|].
       pose proof fits as checked. unfold ctor_fits in checked. rw found in checked.
       destruct checked as [count [typed indices]]. split; [|exact typed].
       refine (trans count _). unfold ctel. now rw context_assumptions_rev.
     * exists bs. split; assumption.
 - split.
   + intro impossible. destruct (ZFinempty _ impossible).
   + intros [bs [_ fits]]. unfold ctor_fits in fits. rw found in fits. destruct fits.
Qed.
Definition constructor_observation_index mdecl idecl u v args :=
 enc (mapi (fun k _ => constructor_observation mdecl idecl u v args k) idecl.(ind_ctors)).
Lemma constructor_observation_lookup mdecl idecl u v args k : k < #|idecl.(ind_ctors)| ->
 dnth k (constructor_observation_index mdecl idecl u v args) ≡
 constructor_observation mdecl idecl u v args k.
Proof.
 intro bounded. unfold constructor_observation_index.
 refine (trans (dnth_enc k _ _) _); [now rw mapi_length|].
 assert (found : nth_error (mapi (fun k _ => constructor_observation mdecl idecl u v args k)
   idecl.(ind_ctors)) k = Some (constructor_observation mdecl idecl u v args k)).
 { rw nth_error_mapi. destruct (nth_error idecl.(ind_ctors) k) eqn:entry; [reflexivity|].
   apply nth_error_None in entry. lia. }
 replace (nth k (mapi (fun k _ => constructor_observation mdecl idecl u v args k)
   idecl.(ind_ctors)) ∅) with (constructor_observation mdecl idecl u v args k).
 - reflexivity.
 - symmetry. eapply nth_error_nth; exact found.
Qed.
Definition constructor_observation_index_valid k n : SProp := if k <? n then TrueS else FalseS.
Lemma constructor_observations_source_values mdecl idecl u v args x :
 Sort.is_propositional idecl.(ind_sort) = false -> mdecl.(ind_npars) <= #|args| ->
 x ∈ ind_sem g mdecl idecl u v args ↔
 exS nat (fun k => constructor_observation_index_valid k #|idecl.(ind_ctors)| ∧
   (∃ encoded ∈ constructor_observation mdecl idecl u v args k,
     x ≡ ⟨tag k;encoded⟩)).
Proof.
 intros informative enough. split.
 - intro member. unfold ind_sem in member. apply ZFincomp in member.
   destruct member as [_ [k [bs [value fits]]]].
   assert (bounded : k < #|idecl.(ind_ctors)|).
   { pose proof fits as checked. unfold ctor_fits in checked.
     destruct (nth_error idecl.(ind_ctors) k) eqn:entry; [|destruct checked].
     apply nth_error_Some. rw entry. discriminate. }
   exists k. split.
   + unfold constructor_observation_index_valid. destruct (Nat.ltb_spec k #|idecl.(ind_ctors)|); [exact ttS|lia].
   + exists (enc bs). split.
     * apply (sndS (constructor_observation_values mdecl idecl u v args k _)).
       exists bs. split; [reflexivity|exact fits].
     * unfold ctor_val in value. now rw informative in value.
 - intros [k [bounded [encoded [present value]]]].
   apply (fstS (constructor_observation_values mdecl idecl u v args k _)) in present.
   destruct present as [bs [encoded_eq fits]].
   assert (count : #|firstn mdecl.(ind_npars) args| = mdecl.(ind_npars)).
   { now apply firstn_length_le. }
   pose proof (ind_sem_intro g mdecl idecl k u v
     (firstn mdecl.(ind_npars) args) (skipn mdecl.(ind_npars) args) bs count fits) as intro.
   rw firstn_skipn in intro. unfold ctor_sem in intro. rw skipn_all_app_eq // in intro.
   unfold ctor_val in intro. rw informative in intro.
   exact (transpS (fun x => x ∈ ind_sem g mdecl idecl u v args)
     (sym (trans value (fequal (setMkPair (tag k)) encoded_eq))) intro).
Qed.

Definition unary_observation mdecl idecl (view : unary_observation_view idecl) u v pv :=
 interp g (subst_instance_valuation u v)
   (penv g (subst_instance_valuation u v) mdecl pv) (uov_type _ view).
(** A primitive projection observation only depends on the selected
    parameter value; cached projection parameters do not affect interpretation. *)
Lemma unary_projection_observation mdecl idecl (view : unary_observation_view idecl)
 u v pv p pu parameters sort i :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 unary_observation mdecl idecl view u v pv ≡
 dnth p.(proj_arg) (psnd (penv g (subst_instance_valuation u v) mdecl pv i)).
Proof.
 intros shape informative. unfold unary_observation. rw shape. cbn.
 now rw informative.
Qed.
Lemma unary_observation_values mdecl idecl (view : unary_observation_view idecl) u v pv x :
 #|pv| = mdecl.(ind_npars) ->
 x ∈ ind_sem g mdecl idecl u v pv ↔
 (∃ a ∈ unary_observation mdecl idecl view u v pv, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 intro count. split.
 - intro member.
   assert (values : is_ctor_val g (subst_instance_valuation u v) mdecl idecl pv [] x).
   { apply (ind_sem_elim g mdecl idecl u v pv [] x count). now rw app_nil_r. }
   destruct values as [k [bs [value fits]]].
   unfold ctor_fits in fits. rw (uov_constructors _ view) in fits.
   destruct k as [|k]; cbn in fits; [|destruct k; destruct fits].
   unfold ctel in fits. rw (uov_arguments _ view) in fits. cbn in fits.
   unfold ctor_val in value. rw (uov_informative _ view) in value.
   destruct bs as [|a [|b rest]].
   + destruct (eqS_S_0 _ (sym (fstS fits))).
   + exists a. split; [exact (fstS (fstS (sndS fits)))|exact value].
   + pose proof (fequal Nat.pred (fstS fits)) as impossible.
     destruct (eqS_S_0 _ impossible).
 - intros [a [present value]].
   assert (fit : ctor_fits g (subst_instance_valuation u v) mdecl idecl pv [] 0 [a]).
   { unfold ctor_fits. rw (uov_constructors _ view). cbn.
     unfold ctel, cindices. rw (uov_arguments _ view) (uov_indices _ view).
     cbn. split; [reflexivity|]. split; [split; [exact present|exact ttS]|reflexivity]. }
   pose proof (ind_sem_intro g mdecl idecl 0 u v pv [] [a] count fit) as member.
   rw app_nil_r in member. unfold ctor_sem, ctor_val in member.
   rw skipn_all_app_eq // (uov_informative _ view) in member.
   exact (transpS (fun value => value ∈ ind_sem g mdecl idecl u v pv) (sym value) member).
Qed.

Lemma unary_observation_constructor mdecl idecl (view : unary_observation_view idecl) u v pv a :
 #|pv| = mdecl.(ind_npars) ->
 ctor_sem mdecl idecl 0 u v (pv ++ [a]) ≡ ⟨tag 0;enc [a]⟩.
Proof.
 intro count. unfold ctor_sem, ctor_val.
 rw skipn_all_app_eq // (uov_informative _ view). reflexivity.
Qed.
Lemma unary_observation_branch mdecl idecl (view : unary_observation_view idecl) u v pv value :
 branch_sem g mdecl idecl 0 u v pv value ≡ [dnth 0 (psnd value)].
Proof.
 unfold branch_sem. rw (uov_constructors _ view). cbn.
 unfold ctel, branch_bs. rw (uov_arguments _ view) (uov_informative _ view).
 reflexivity.
Qed.

(** The bound of an observed type is derived from source membership and
    metadata. Recursive payload fields may remain in [fsov_tail]. *)
Theorem first_sort_projection_bound mdecl idecl (view : first_sort_observation_view idecl) u v pv x :
 #|pv| = mdecl.(ind_npars) ->
 x ∈ ind_sem g mdecl idecl u v pv ->
 dnth 0 (psnd x) ∈ interp_sort (subst_instance_valuation u v) (fsov_sort _ view).
Proof.
 intros count member.
 assert (values : is_ctor_val g (subst_instance_valuation u v) mdecl idecl pv [] x).
 { apply (ind_sem_elim g mdecl idecl u v pv [] x count). now rw app_nil_r. }
 destruct values as [k [bs [value fits]]].
 unfold ctor_fits in fits. rw (fsov_constructors _ view) in fits.
 destruct k as [|k]; cbn in fits; [|destruct k; destruct fits].
 destruct bs as [|a rest].
 - pose proof (fsov_nonempty _ view) as positive.
   destruct (context_assumptions (cstr_args (fsov_constructor _ view))) as [|n] eqn:arity;
     [lia|destruct (eqS_S_0 _ (sym (fstS fits)))].
 - destruct fits as [length [satisfied indices]].
   unfold ctel in satisfied. rw (fsov_arguments _ view) in satisfied.
   cbn in satisfied. unfold ctor_val in value. rw (fsov_informative _ view) in value.
   assert (observation : dnth 0 (psnd x) ≡ a).
   { refine (trans (fequal (fun x => dnth 0 (psnd x)) value) _).
     refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
     exact (dnth_enc 0 (a::rest) ltac:(cbn; lia)). }
   exact (transpS (fun a => a ∈ interp_sort (subst_instance_valuation u v) (fsov_sort _ view))
     (sym observation) (fstS satisfied)).
Qed.

End Obs.

(** Agreement of constructor interpretations also preserves the computed
    observation index, including dependent result-index guards. *)
Lemma constructor_observation_agree g1 g2 mdecl idecl u1 v1 u2 v2 args k :
 ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
 constructor_observation g1 mdecl idecl u1 v1 args k ≡
 constructor_observation g2 mdecl idecl u2 v2 args k.
Proof.
 intro agreement. apply ZFext; intros encoded member.
 - apply (fstS (constructor_observation_values _ _ _ _ _ _ _ _)) in member.
   apply (sndS (constructor_observation_values _ _ _ _ _ _ _ _)).
   destruct member as [bs [encoded_eq fits]]. exists bs. split; [exact encoded_eq|].
   exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ agreement fits).
 - apply (fstS (constructor_observation_values _ _ _ _ _ _ _ _)) in member.
   apply (sndS (constructor_observation_values _ _ _ _ _ _ _ _)).
   destruct member as [bs [encoded_eq fits]]. exists bs. split; [exact encoded_eq|].
   exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ agreement) fits).
Qed.
Lemma constructor_observation_index_agree g1 g2 mdecl idecl u1 v1 u2 v2 args :
 ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
 constructor_observation_index g1 mdecl idecl u1 v1 args ≡
 constructor_observation_index g2 mdecl idecl u2 v2 args.
Proof.
 intro agreement. unfold constructor_observation_index. apply fequal.
 unfold mapi. apply mapi_rec_eqS_nth. intros k cd found.
 exact (constructor_observation_agree _ _ _ _ _ _ _ _ _ _ agreement).
Qed.

(** Canonical source elimination for a metadata-derived unary observation. *)
Definition unary_observation_case g md body (view : unary_observation_view body)
 u v params (branch : ZFSet -> ZFSet) value :=
 case_sel value [branch (nth 0 (branch_sem g md body 0 u v params value) ∅)].
Lemma unary_observation_case_correct g md body (view : unary_observation_view body)
 u v params branch value : #|params| = md.(ind_npars) ->
 value ∈ ind_sem g md body u v params ->
 unary_observation_case g md body view u v params branch value ≡ branch (dnth 0 (psnd value)).
Proof.
 intros count member. apply (fstS (unary_observation_values g md body view u v params value count)) in member.
 destruct member as [a [present value_eq]]. unfold unary_observation_case.
 refine (trans (fequal (fun args => case_sel value [branch (nth 0 args ∅)])
   (unary_observation_branch g md body view u v params value)) _).
 refine (transpS (fun value => case_sel value [branch (dnth 0 (psnd value))] ≡
   branch (dnth 0 (psnd value))) (sym value_eq) _).
 exact (case_sel_ctor 0 (enc [a]) [branch (dnth 0 (psnd ⟨tag 0;enc [a]⟩))] ltac:(cbn; lia)).
Qed.

Lemma unary_observation_elimination g md body (view : unary_observation_view body)
 u v params (B : ZFSet -> ZFSet) branch : #|params| = md.(ind_npars) ->
 (forall a, a ∈ unary_observation g md body view u v params -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ ind_sem g md body u v params ->
 unary_observation_case g md body view u v params branch value ∈ B value.
Proof.
 intros count step value member.
 pose proof (unary_observation_case_correct g md body view u v params branch value count member) as observed.
 apply (fstS (unary_observation_values g md body view u v params value count)) in member.
 destruct member as [a [present same]].
 refine (transpS (fun result => result ∈ B value) (sym observed) _).
 refine (transpS (fun value => branch (dnth 0 (psnd value)) ∈ B value) (sym same) _).
 assert (observation : dnth 0 (psnd ⟨tag 0;enc [a]⟩) ≡ a).
 { refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
   exact (dnth_enc 0 [a] ltac:(cbn; lia)). }
 exact (transpS (fun result => branch result ∈ B ⟨tag 0;enc [a]⟩)
   (sym observation) (step a present)).
Qed.

Theorem unary_observation_factorization
 g md body (view : unary_observation_view body) u v pv
 g' md' body' (view' : unary_observation_view body') u' v' pv' :
 #|pv| = md.(ind_npars) -> #|pv'| = md'.(ind_npars) ->
 unary_observation g md body view u v pv ≡
 unary_observation g' md' body' view' u' v' pv' ->
 ind_sem g md body u v pv ≡ ind_sem g' md' body' u' v' pv'.
Proof.
 intros count count' same. apply ZFext; intros x member.
 - apply (fstS (unary_observation_values _ _ _ view _ _ _ _ count)) in member.
   apply (sndS (unary_observation_values _ _ _ view' _ _ _ _ count')).
   destruct member as [a [present value]]. exists a. split; [|exact value].
   exact (transpS (fun code => a ∈ code) same present).
 - apply (fstS (unary_observation_values _ _ _ view' _ _ _ _ count')) in member.
   apply (sndS (unary_observation_values _ _ _ view _ _ _ _ count)).
   destruct member as [a [present value]]. exists a. split; [|exact value].
   exact (transpS (fun code => a ∈ code) (sym same) present).
Qed.

(** Two unary source families with projection fields factor through the
    observed component, independently of all other parameter values. *)
Theorem unary_projection_factorization
 g md body (view : unary_observation_view body) u v pv
 g' md' body' (view' : unary_observation_view body') u' v' pv'
 p pu parameters sort i pu' parameters' sort' i' :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 uov_type _ view' = tProj p pu' parameters' sort' (tRel i') ->
 Sort.is_propositional sort = false -> Sort.is_propositional sort' = false ->
 #|pv| = md.(ind_npars) -> #|pv'| = md'.(ind_npars) ->
 dnth p.(proj_arg) (psnd (penv g (subst_instance_valuation u v) md pv i)) ≡
 dnth p.(proj_arg) (psnd (penv g' (subst_instance_valuation u' v') md' pv' i')) ->
 ind_sem g md body u v pv ≡ ind_sem g' md' body' u' v' pv'.
Proof.
 intros shape shape' informative informative' count count' same.
 apply (unary_observation_factorization g md body view u v pv
   g' md' body' view' u' v' pv' count count').
 refine (trans (unary_projection_observation g md body view u v pv p pu parameters sort i shape informative) _).
 refine (trans same _).
 exact (sym (unary_projection_observation g' md' body' view' u' v' pv' p pu' parameters' sort' i' shape' informative')).
Qed.

End ModelObservations.

Module ModelInductiveObservations (Import Z : IZFU).
Include ModelInductive.ModelInductive Z.
Include ModelObservations Z.
End ModelInductiveObservations.
