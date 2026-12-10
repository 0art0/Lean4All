(* Distributed under the terms of the MIT license. *)
(** Split source constructor membership into an unindexed carrier and a
    metadata-computed result-index guard. The guard checks decoded fields, not
    their typing or recursive membership. Candidate independence of its
    interpreted index expressions is a separate source-positivity obligation. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInductive.
Module ModelNestedSourceIndexGuard (Import Z : IZFU).
Include ModelInductive.ModelInductive Z.
Import L.
Set Default Goal Selector "!".
Definition source_constructor_fields g v md body pv k bs : SProp :=
 match nth_error body.(ind_ctors) k with
 | Some cd => #|bs| ≡ context_assumptions cd.(cstr_args) ∧ tsat g v (ctel cd) (penv g v md pv) bs
 | None => FalseS
 end.
Definition source_unindexed_family g md body u v args :=
 let w := subst_instance_valuation u v in let pv := firstn md.(ind_npars) args in
 ZFcomp (ind_carrier g w md body pv) (fun x =>
 exS nat (fun k => exS (list ZFSet) (fun bs =>
   x ≡ ctor_val body k bs ∧ source_constructor_fields g w md body pv k bs))).
Definition source_result_guard g md body u v args x : SProp :=
 let w := subst_instance_valuation u v in let pv := firstn md.(ind_npars) args in
 forall k cd, nth_error body.(ind_ctors) k = Some cd -> pfst x ≡ tag k ->
 cindices g w md cd pv (dec (context_assumptions cd.(cstr_args)) (psnd x)) ≡ skipn md.(ind_npars) args.
Lemma source_constructor_decode body k cd bs x :
 Sort.is_propositional body.(ind_sort) = false ->
 #|bs| ≡ context_assumptions cd.(cstr_args) -> x ≡ ctor_val body k bs ->
 dec (context_assumptions cd.(cstr_args)) (psnd x) ≡ bs.
Proof.
 intros informative count value. unfold ctor_val in value. rw informative in value.
 refine (trans (fequal2 dec (sym count) (trans (fequal psnd value) (psnd_pair _ _))) _).
 exact (dec_enc bs).
Qed.
Lemma source_result_guard_fields g md body u v args k cd bs x :
 Sort.is_propositional body.(ind_sort) = false ->
 nth_error body.(ind_ctors) k = Some cd ->
 #|bs| ≡ context_assumptions cd.(cstr_args) -> x ≡ ctor_val body k bs ->
 source_result_guard g md body u v args x ↔
 cindices g (subst_instance_valuation u v) md cd (firstn md.(ind_npars) args) bs ≡ skipn md.(ind_npars) args.
Proof.
 intros informative found count value.
 pose proof (source_constructor_decode body k cd bs x informative count value) as decoded.
 assert (head : pfst x ≡ tag k).
 { unfold ctor_val in value. rw informative in value.
   exact (trans (fequal pfst value) (pfst_pair _ _)). }
 split.
 - intro guard. specialize (guard k cd found head).
   exact (trans (sym (fequal (cindices g (subst_instance_valuation u v) md cd (firstn md.(ind_npars) args)) decoded)) guard).
 - intros indices l other lookup other_head.
   have equal_tag : k ≡ l := tag_inj _ _ (trans (sym head) other_head).
   destruct equal_tag. rw found in lookup.
   injection lookup as equal_body. subst other.
   exact (trans (fequal (cindices g (subst_instance_valuation u v) md cd (firstn md.(ind_npars) args)) decoded) indices).
Qed.
Theorem source_index_guard_factorization g md body u v args x :
 Sort.is_propositional body.(ind_sort) = false ->
 x ∈ ind_sem g md body u v args ↔
 x ∈ source_unindexed_family g md body u v args ∧ source_result_guard g md body u v args x.
Proof.
 intro informative. split.
 - intro member. apply ZFincomp in member as [carrier [k [bs [value fits]]]].
   unfold ctor_fits in fits. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fits].
   destruct fits as [count [typed indices]]. split.
   + apply ZFincomp. split; [exact carrier|]. exists k,bs. split; [exact value|].
     unfold source_constructor_fields. rw found. split; assumption.
   + exact (sndS (source_result_guard_fields g md body u v args k cd bs x informative found count value) indices).
 - intros [member guard]. apply ZFincomp in member as [carrier [k [bs [value fields]]]].
   unfold source_constructor_fields in fields.
   destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fields].
   destruct fields as [count typed]. apply ZFincomp. split; [exact carrier|]. exists k,bs. split; [exact value|].
   unfold ctor_fits. rw found. split; [exact count|]. split; [exact typed|].
   exact (fstS (source_result_guard_fields g md body u v args k cd bs x informative found count value) guard).
Qed.
End ModelNestedSourceIndexGuard.
