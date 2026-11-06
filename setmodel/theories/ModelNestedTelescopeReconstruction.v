(* Distributed under the terms of the MIT license. *)
(** Reverse telescope decomposition. Product annotations are semantically
    significant: reconstruction retains their universe and proposition checks. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedTelescopeSignature
 NestedGenericPositivity SupportedSpec.
Module ModelNestedTelescopeReconstruction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTelescopeSignature.ModelNestedTelescopeSignature Z C.
Import L.
Set Default Goal Selector "!".
(** Product formation only needs values to stay within the annotated universe;
    its codomain fibre need not itself be an element of that universe. *)
Lemma recursive_lam_membership n A B h :
 (∀ a ∈ A, B a ⊂ 𝕍 n) -> (∀ a ∈ A, h a ∈ B a) -> lam A h ∈ setPi n A B.
Proof.
 intros bounded members.
 pose proof (lam_in_arr n A h (fun a ha => bounded a ha _ (members a ha))) as graph.
 apply ZFincomp. split; [exact graph|]. intros a ha.
 refine (transpS (fun x => x ∈ B a) _ (members a ha)).
 exact (trans (sym (app_lam A h a ha)) (app_graph _ _ _ _ graph ha)).
Qed.
Fixpoint recursive_rebuild_ready (g : genv) (v : valuation) (t : term) (E : nat -> ZFSet) : SProp :=
 match t with
 | tProd na sA sB A B =>
   if Sort.is_propositional sB then (∀ a ∈ interp g v E A, ∅ ∈ interp g v (scons a E) B)
   else (∀ a ∈ interp g v E A, interp g v (scons a E) B ⊂ 𝕍 (lvl v (Sort.sort_of_product sA sB))) ∧
     (∀ a ∈ interp g v E A, recursive_rebuild_ready g v B (scons a E))
 | tLetIn _ _ b _ B _ => recursive_rebuild_ready g v B (scons (interp g v E b) E)
 | _ => TrueS
 end.
Lemma recursive_cur_membership g v t E h : recursive_rebuild_ready g v t E ->
 (∀ e ∈ dset g v t E, h e ∈ interp g v (denv g v t E e) (dconcl t)) ->
 cur g v t E h ∈ interp g v E t.
Proof.
 induction t in E,h |- *;
 try (cbn [recursive_rebuild_ready cur dset denv dconcl]; intros _ children; exact (children ∅ empty_in_oneS)).
 2: { (* Upstream [cur]/[dset]/[denv] read a let body in the extended environment. *)
   cbn [recursive_rebuild_ready cur interp]. intros ready children.
   apply IHt3; [exact ready|exact children]. }
 cbn [recursive_rebuild_ready]. destruct (Sort.is_propositional sB) eqn:proposition.
 - intros ready _. cbn [cur interp]. rw proposition. apply empty_in_propPi. exact ready.
 - intros [small ready] children. cbn [cur]. rw proposition.
   rw (interp_prod_rel _ _ _ _ _ _ _ _ proposition). apply recursive_lam_membership; [exact small|].
   intros a ha. apply IHt2; [exact (ready a ha)|]. intros e he.
   pose proof (children ⟨a;e⟩ (pair_in_dset g v na sA sB t1 t2 E a e proposition ha he)) as child.
   cbn [denv dconcl] in child.
   exact (transp2S (fun x y => h ⟨a;e⟩ ∈ interp g v (denv g v t2 (scons x E) y) (dconcl t2))
     (pfst_pair a e) (psnd_pair a e) child).
Qed.
Fixpoint recursive_relevant_spine (t : term) : bool :=
 match t with
 | tProd _ _ sB _ B => negb (Sort.is_propositional sB) && recursive_relevant_spine B
 | tInd _ _ _ => true
 | _ => false
 end.
Section Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv)
 (hsnd : forall Γ t A, typing Σ Γ t A -> Pty Σ g Γ t A)
 (hconv : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A).
Lemma recursive_rebuild_typed t Γ A : recursive_relevant_spine t -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ -> recursive_rebuild_ready g v t E.
Proof.
 induction t in Γ,A |- *; cbn [recursive_relevant_spine]; try discriminate; [|intros; exact ttS].
 intros shape typed v E hv hE. apply andb_prop in shape as [relevant spine].
 apply negb_true_iff in relevant.
 destruct (prod_inv Σ g hsnd hconv _ _ _ _ _ _ _ typed) as [domain [codomain _]].
 destruct (hsnd _ _ _ codomain) as [_ [body_sort]].
 cbn [recursive_rebuild_ready]. rw relevant. split.
 - intros a ha x hx.
   refine (ZFuniv_trans _ _ _ hx _). apply (lvl_product_cod v sA sB); [exact relevant|].
   exact (body_sort v (scons a E) hv ltac:(cbn; split; [exact hE|split; [exact ha|exact ttS]])).
 - intros a ha. exact (IHt2 _ _ spine codomain v (scons a E) hv
     ltac:(cbn; split; [exact hE|split; [exact ha|exact ttS]])).
Qed.
End Typed.

Section Reconstruction.
Context (kn : kername) (md : mutual_inductive_body) (g0 gT : genv) (w : valuation) (R : vfam)
 (constants : forall c u v, g_const g0 c u v ≡ g_const gT c u v)
 (agreement : genv_agree (fun c => negb (kn == c)) (gV g0 kn md R) gT).
Definition rebuilt_child j args x := x ∈ fib (bbnd md (wabs md w)) (R (wabs md w)) j args.
Lemma recursive_conclusion_interpretation t E e : rec_concl_strong kn md t ->
 interp (gV g0 kn md R) w (denv (gV g0 kn md R) w t E e) (dconcl t) =
 fib (bbnd md (wabs md w)) (R (wabs md w)) (concl_ind t)
   (map (interp (gV g0 kn md R) w (denv (gV g0 kn md R) w t E e)) (dargs t)).
Proof.
 induction t in E,e |- *; cbn [rec_concl_strong]; try discriminate.
 - move/andP=> [_ shape]. exact (IHt2 _ _ shape).
 - move/andP=> [_ shape]. exact (IHt3 _ _ shape).
 - move/andP=> [/andP [/andP [owner _] instance] _].
   apply eqb_eq in instance. subst ui. cbn [interp gV g_ind denv dconcl dargs concl_ind].
   rw owner. reflexivity.
Qed.
Lemma recursive_rebuild t E h : rec_concl_strong kn md t ->
 recursive_rebuild_ready (gV g0 kn md R) w t E ->
 (∀ e ∈ dset (gV g0 kn md R) w t E,
   rebuilt_child (concl_ind t) (map (interp (gV g0 kn md R) w (denv (gV g0 kn md R) w t E e)) (dargs t)) (h e)) ->
 cur (gV g0 kn md R) w t E h ∈ interp (gV g0 kn md R) w E t.
Proof.
 intros shape ready children. apply recursive_cur_membership; [exact ready|].
 intros e he. rw (recursive_conclusion_interpretation _ _ _ shape). exact (children e he).
Qed.
Theorem telescope_recompose T : forall recs q Ea Es bs h,
 rec_args_strong kn md recs T ->
 Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) T ->
 (forall i, precs recs i = false -> Ea i ≡ Es i) ->
 tsat gT w T Es bs -> #|bs| = context_assumptions T ->
 tallD (gV g0 kn md R) w
   (fun ty E => no_ind_occ kn ty = false -> recursive_rebuild_ready (gV g0 kn md R) w ty E) T Ea ->
 (forall p e, e ∈ domw kn gT w T Es bs q p ->
   rebuilt_child (cbw T q p) (cargw kn gT w T Es bs q p e) (h p e)) ->
 tsat (gV g0 kn md R) w T Ea (merge kn gT w T Es bs h q).
Proof.
 assert (away : forall t E, no_ind_occ kn t -> interp (gV g0 kn md R) w E t ≡ interp gT w E t).
 { intros t E absent. exact (interp_genv_noocc (gV g0 kn md R) gT w t E kn constants agreement absent). }
 induction T as [|d T IH]; intros recs q Ea Es bs h independent lets equal typed length ready children.
 - exact ttS.
 - destruct (rec_args_cons _ _ _ _ _ independent) as [type_free [body_free [recursive tail]]].
   inversion lets as [|? ? let_free tail_lets]; subst.
   destruct d as [na [b|] ty sd]; cbn in type_free,body_free,recursive,tail,let_free,typed,length,ready |- *.
   + assert (body_equal : interp (gV g0 kn md R) w Ea b ≡ interp gT w Es b).
     { refine (trans (away _ _ let_free) _). apply (interp_noccur _ _ _ (precs recs)); assumption. }
     apply (IH (map S recs) (S q)); try assumption.
     * exact (agree_scons_same _ _ _ _ _ body_equal equal).
     * intros p e he. pose proof (domw_range kn gT w T _ bs (S q) p e he) as range.
       specialize (children p e). cbn [domw cargw cbw] in children.
       destruct (Nat.eqb_spec p q); [lia|exact (children he)].
   + destruct bs as [|a bs]; [discriminate|]. cbn in typed,length |- *.
     destruct typed as [ha rest]. destruct ready as [head_ready rest_ready].
     destruct (no_ind_occ kn ty) eqn:absent.
     * assert (type_equal : interp (gV g0 kn md R) w Ea ty ≡ interp gT w Es ty).
       { refine (trans (away _ _ absent) _). apply (interp_noccur _ _ _ (precs recs)); assumption. }
       assert (actual : a ∈ interp (gV g0 kn md R) w Ea ty)
         by exact (transpS (fun X => a ∈ X) (sym type_equal) ha).
       split; [exact actual|]. apply (IH (map S recs) (S q)); try assumption; try lia.
       -- exact (agree_scons_same _ _ _ _ _ (eqS_refl a) equal).
       -- exact (rest_ready a actual).
       -- intros p e he. pose proof (domw_range kn gT w T _ bs (S q) p e he) as range.
          specialize (children p e). cbn [domw cargw cbw] in children.
          destruct (Nat.eqb_spec p q); [lia|exact (children he)].
     * pose proof (recursive eq_refl) as shape.
       assert (domains : dagree gT (gV g0 kn md R) w ty Es Ea).
       { apply (dagree_of _ _ _ kn _ (precs recs)).
         - intros c u v. exact (sym (constants c u v)).
         - exact (genv_agree_sym _ _ _ agreement).
         - exact (rtype_dom_noocc _ _ _ (rec_concl_rtype _ _ _ shape)).
         - exact type_free.
         - intros i hi. exact (sym (equal i hi)). }
       assert (actual : cur gT w ty Es (h q) ∈ interp (gV g0 kn md R) w Ea ty).
       { refine (transpS (fun x => x ∈ _) (sym (dagree_cur _ _ _ _ _ _ _ domains)) _).
         apply recursive_rebuild; [exact shape|exact (head_ready eq_refl)|].
         intros e he.
         assert (base_domain : e ∈ dset gT w ty Es)
           by exact (transpS (fun X => e ∈ X) (sym (dagree_dset _ _ _ _ _ _ domains)) he).
         pose proof (children q e) as child. cbn [domw cargw cbw] in child. rw Nat.eqb_refl absent in child.
         refine (transpS (fun args => rebuilt_child (concl_ind ty) args (h q e))
           (sym (dargs_agree (gV g0 kn md R) gT w kn _ _ ty (precs recs) Ea Es e constants agreement
             (rec_concl_pos_shape _ _ _ shape) type_free equal)) _).
         exact (child base_domain). }
       split; [exact actual|]. apply (IH (0 :: map S recs) (S q)); try assumption; try lia.
       -- exact (agree_scons_rec _ _ _ _ _ equal).
       -- exact (rest_ready _ actual).
       -- intros p e he. pose proof (domw_range kn gT w T _ bs (S q) p e he) as range.
          specialize (children p e). cbn [domw cargw cbw] in children.
          destruct (Nat.eqb_spec p q); [lia|exact (children he)].
Qed.
End Reconstruction.
(** Encode both the family number and the length of its argument list, so
    equality of administrative indices recovers the source child exactly. *)
Definition telescope_child_index j (args : list ZFSet) :=
  ⟨tag j; ⟨tag #|args|; enc args⟩⟩.

Lemma telescope_child_index_inj j k args args' :
 telescope_child_index j args ≡ telescope_child_index k args' ->
 j ≡ k ∧ args ≡ args'.
Proof.
 intro same. unfold telescope_child_index in same.
 destruct (pair_inj _ _ _ _ same) as [heads tail].
 destruct (pair_inj _ _ _ _ tail) as [sizes data].
 split; [exact (tag_inj _ _ heads)|].
 refine (trans (sym (dec_enc args)) _).
 exact (trans (fequal2 dec (tag_inj _ _ sizes) data) (dec_enc args')).
Qed.

(** Bounded candidates are extensionally unchanged by the bounding used in
    recursive interpretations. *)
Definition telescope_bounded_candidate (md : mutual_inductive_body) (R : vfam) : vfam :=
 fun v j args a => a ∈ fib (bbnd md v) (R v) j args.

Lemma telescope_bounded_fib md R v j args :
 fib (bbnd md v) (telescope_bounded_candidate md R v) j args ≡
 fib (bbnd md v) (R v) j args.
Proof.
 apply ZFext; intros x member.
 - apply ZFincomp in member as [_ member]. exact member.
 - apply ZFincomp in member as [bound original]. apply ZFincomp. split; [exact bound|].
   apply ZFincomp. split; assumption.
Qed.

Lemma telescope_bounded_interpretation md R g0 kn ind u v args :
 g_ind (gV g0 kn md (telescope_bounded_candidate md R)) ind u v args ≡
 g_ind (gV g0 kn md R) ind u v args.
Proof.
 unfold gV. cbn. destruct (ind.(inductive_mind) == kn); [apply telescope_bounded_fib|reflexivity].
Qed.

Lemma telescope_bounded_child md w R j args a :
 telescope_bounded_candidate md R (wabs md w) j args a ->
 rebuilt_child md w (telescope_bounded_candidate md R) j args a.
Proof.
 intro member. unfold telescope_bounded_candidate, rebuilt_child in *.
 apply ZFincomp in member as [bound original]. apply ZFincomp. split; [exact bound|].
 apply ZFincomp. split; assumption.
Qed.

Definition telescope_encoded_children md w R : nested_pred (ZFSet * ZFSet) :=
 fun ix => exS nat (fun j => exS (list ZFSet) (fun args =>
   ix.1 ≡ telescope_child_index j args ∧ telescope_bounded_candidate md R (wabs md w) j args ix.2)).

Lemma telescope_encoded_children_forward md w R j args a :
 telescope_bounded_candidate md R (wabs md w) j args a ->
 telescope_encoded_children md w R (telescope_child_index j args,a).
Proof. intro member. exists j. exists args. split; [reflexivity|exact member]. Qed.

Lemma telescope_encoded_children_backward md w R j args a :
 telescope_encoded_children md w R (telescope_child_index j args,a) ->
 rebuilt_child md w (telescope_bounded_candidate md R) j args a.
Proof.
 intros [k [args' [index member]]].
 destruct (telescope_child_index_inj _ _ _ _ index) as [same_index same_args].
 destruct same_index, same_args. now apply telescope_bounded_child.
Qed.

Section Operators.
Context (kn : kername) (nb kinds : nat) (T : nat -> list context_decl)
 (base : ZFSet -> genv) (w : ZFSet -> valuation) (env : ZFSet -> nat -> ZFSet)
 (u : Instance.t) (encode : nat -> list ZFSet -> ZFSet)
 (Matches : ZFSet -> nat -> SProp) (ctor_tag : nat -> nat)
 (result_ok : ZFSet -> nat -> list ZFSet -> SProp)
 (md : mutual_inductive_body) (g0 : genv) (R : vfam).
Definition telescope_source_operator : nested_pred (ZFSet * ZFSet) :=
 fun ix => exS nat (fun c => ltS c kinds ∧ Matches ix.1 c ∧
 exS (list ZFSet) (fun bs => #|bs| ≡ context_assumptions (T c) ∧
 tsat (gV g0 kn md R) (w ix.1) (T c) (env ix.1) bs ∧
 result_ok ix.1 c bs ∧ ix.2 ≡ ⟨tag (ctor_tag c);enc bs⟩)).
Theorem telescope_selected_source_step Q i x :
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (base i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md R) (base i) ->
 (forall c, c < kinds -> Matches i c -> rec_args_strong kn md [] (T c)) ->
 (forall c, c < kinds -> Matches i c -> Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c)) ->
 (forall c, c < kinds -> Matches i c -> tallD (gV g0 kn md R) (w i)
   (fun ty E => no_ind_occ kn ty = false -> recursive_rebuild_ready (gV g0 kn md R) (w i) ty E) (T c) (env i)) ->
 (forall j args a, Q (encode j args,a) -> rebuilt_child md (w i) R j args a) ->
 telescope_selected_operator kn kinds T base w env encode Matches ctor_tag result_ok Q (i,x) ->
 telescope_source_operator (i,x).
Proof.
 intros constants agreement independent lets ready recur [c [hc [nr [data [h [children [result value]]]]]]].
 pose proof (ltS_lt _ _ hc) as bound.
 destruct (telescope_data_decoded T base w env Matches i c nr data) as [matches [_ typed]].
 exists c. split; [exact hc|]. split; [exact matches|].
 exists (merge kn (base i) (w i) (T c) (env i) (telescope_fields T c nr) h 0).
 split; [rw merge_length; reflexivity|]. split; [|split; assumption].
 apply (telescope_recompose kn md g0 (base i) (w i) R constants agreement (T c) [] 0);
   [exact (independent c bound matches)|exact (lets c bound matches)|intros; reflexivity|exact typed|
    apply dec_length|exact (ready c bound matches)|].
 intros p e he. apply recur, children; [|exact he].
 pose proof (domw_bound kn (base i) (w i) (T c) (env i) (telescope_fields T c nr) 0 p e he).
 pose proof (telescope_position_bound kinds T env encode Matches ctor_tag c bound). lia.
Qed.
Context (Valid : nat -> ZFSet -> SProp)
 (local_typing : forall n i c, Valid n i -> c < kinds -> Matches i c ->
   tallD (base i) (w i) (QTf kn (base i) (w i) n nb u (fun j args => Valid n (encode j args))) (T c) (env i)).
Theorem telescope_source_selected_equation Q n i : nb = #|md.(ind_bodies)| -> Valid n i ->
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (base i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md R) (base i) ->
 (forall c, c < kinds -> Matches i c -> rec_args_strong kn md [] (T c)) ->
 (forall c, c < kinds -> Matches i c -> Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c)) ->
 (forall c, c < kinds -> Matches i c -> tallD (gV g0 kn md R) (w i)
   (fun ty E => no_ind_occ kn ty = false -> recursive_rebuild_ready (gV g0 kn md R) (w i) ty E) (T c) (env i)) ->
 (forall j args a, R (wabs md (w i)) j args a -> Q (encode j args,a)) ->
 (forall j args a, Q (encode j args,a) -> rebuilt_child md (w i) R j args a) ->
 forall x, telescope_source_operator (i,x) ↔
   telescope_selected_operator kn kinds T base w env encode Matches ctor_tag result_ok Q (i,x).
Proof.
 intros count valid constants agreement independent lets ready forward backward x. split.
 - intros [c [hc [matches [bs [length [typed [result value]]]]]]].
   apply (eqS_nat_elim _ _ _ length). intro length'.
   refine (transpS (fun a => telescope_selected_operator kn kinds T base w env encode Matches ctor_tag result_ok Q (i,a))
     (sym value) _).
   exact (telescope_source_constructor_step kn nb kinds T base w env u encode Matches ctor_tag Valid local_typing
     result_ok Q n i c bs md g0 R count valid (ltS_lt _ _ hc) matches constants agreement
     (independent c (ltS_lt _ _ hc) matches) (lets c (ltS_lt _ _ hc) matches) typed length' result forward).
 - exact (telescope_selected_source_step Q i x constants agreement independent lets ready backward).
Qed.
(** Generic positivity supplies the strong reconstruction shape for every
    recursive field that has the model's plain product form. *)
Theorem telescope_generic_source_selected_equation {cf : checker_flags} {gc : GuardChecker}
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 (Σ : global_env_ext) (contexts : nat -> nat -> context) Q n i :
 nb = #|md.(ind_bodies)| -> Valid n i ->
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (base i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md R) (base i) ->
 (forall c, c < kinds -> Matches i c -> rec_args_ok kn [] (T c)) ->
 (forall c, c < kinds -> Matches i c -> forall q d,
   nth_error (T c) q = Some d -> d.(decl_body) = None ->
   no_ind_occ kn d.(decl_type) = false ->
   (prod_ind_shape kn d.(decl_type) *
    generic_positive_argument_using abstracts Σ kn md [] (contexts c q) d.(decl_type))%type) ->
 (forall c, c < kinds -> Matches i c -> Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c)) ->
 (forall c, c < kinds -> Matches i c -> tallD (gV g0 kn md R) (w i)
   (fun ty E => no_ind_occ kn ty = false -> recursive_rebuild_ready (gV g0 kn md R) (w i) ty E) (T c) (env i)) ->
 (forall j args a, R (wabs md (w i)) j args a -> Q (encode j args,a)) ->
 (forall j args a, Q (encode j args,a) -> rebuilt_child md (w i) R j args a) ->
 forall x, telescope_source_operator (i,x) ↔
   telescope_selected_operator kn kinds T base w env encode Matches ctor_tag result_ok Q (i,x).
Proof.
 intros count valid constants agreement independent positive lets ready forward backward x.
 eapply telescope_source_selected_equation; try eassumption.
 intros c bound matches.
 eapply generic_plain_rec_args_strong; [exact (independent c bound matches)|].
 exact (positive c bound matches).
Qed.
End Operators.
End ModelNestedTelescopeReconstruction.
