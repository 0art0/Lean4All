(* Distributed under the terms of the MIT license. *)
(** Interpret a symbolic arity as a target family applied to captured values.
    This proves semantic substitution of arity heads, including occurrences in
    annotations and under binders. Relating these aliases to source declarations
    remains a separate fixed-point and typing obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelHeadCaptureSupport
 NestedHeadTranslation NestedHeadCaptureSupport NestedCapturePruning.
From Stdlib Require Import Logic.StrictProp Lia ssreflect ssrbool.
Module ModelHeadTranslation (Import Z : IZFU).
Include ModelHeadCaptureSupport.ModelHeadCaptureSupport Z.
Import M.

Definition nested_head_aliases g root (ρ : inductive -> Instance.t -> option nested_head_target) : genv :=
 {| g_const := g.(g_const);
    g_ind := fun ind u v args => match ρ ind u with
      | None => g.(g_ind) ind u v args
      | Some target => g.(g_ind) target.(nht_inductive) target.(nht_instance) v
         (map (interp g v root) target.(nht_prefix) ++ args)
      end;
    g_ctor := g.(g_ctor); g_branch := g.(g_branch) |}.
Definition nested_outer_assignment k (γ root : nat -> ZFSet) : SProp := forall i, γ (k+i) ≡ root i.
Lemma nested_outer_assignment_cons k γ root a :
 nested_outer_assignment k γ root -> nested_outer_assignment (S k) (scons a γ) root.
Proof. exact (fun h => h). Qed.
Lemma nested_outer_assignment_context k γ root n vals :
 nested_outer_assignment k γ root -> nested_outer_assignment (n+k) (ctx_env n vals γ) root.
Proof.
 intros agrees i. unfold ctx_env. destruct (Nat.ltb_spec (n+k+i) n); [lia|].
 replace (n+k+i-n) with (k+i) by lia. apply agrees.
Qed.

Lemma nested_head_alias_interpretation_box g root ρ v t :
 Box (forall k γ, nested_outer_assignment k γ root ->
 interp (nested_head_aliases g root ρ) v γ t ≡
 interp g v γ (nested_translate_heads (nested_lift_head_translation ρ) k t)).
Proof.
 induction t using term_forall_list_ind; constructor; intros k γ outer;
   cbn [interp nested_translate_heads]; try reflexivity.
 - destruct IHt1 as [domain], IHt2 as [codomain].
   destruct Sort.is_propositional.
   + apply propPi_ext; [now apply domain|]. intros a _. apply codomain. now apply nested_outer_assignment_cons.
   + apply setPi_ext; [now apply domain|]. intros a _. apply codomain. now apply nested_outer_assignment_cons.
 - destruct IHt1 as [domain], IHt3 as [body].
   destruct Sort.is_propositional; [reflexivity|]. apply lam_ext; [now apply domain|].
   intros a _. apply body. now apply nested_outer_assignment_cons.
 - destruct IHt1 as [value], IHt3 as [body].
   refine (trans (body (S k) _ (nested_outer_assignment_cons _ _ _ _ outer)) _).
   apply interp_ext. intros [|i]; [now apply value|reflexivity].
 - destruct IHt3 as [fn], IHt4 as [arg]. destruct Sort.is_propositional; [reflexivity|].
   exact (fequal2 app (fn k γ outer) (arg k γ outer)).
 - assert (arguments : map (interp (nested_head_aliases g root ρ) v γ) args ≡
     map (interp g v γ) (map (nested_translate_heads (nested_lift_head_translation ρ) k) args)).
   { rw map_map. apply map_eqS. eapply All_impl; [exact X|]. intros a [h]. constructor. now apply h. }
   cbn [g_ind nested_head_aliases]. unfold nested_lift_head_translation.
   destruct (ρ i u) as [target|]; cbn [option_map nested_lift_head_target interp nht_inductive nht_instance nht_prefix].
   + rw map_app map_map. apply fequal. apply fequal2; [|exact arguments].
     apply map_eqS. eapply All_impl; [apply All_True|]. intros a _. constructor.
     refine (sym (trans (interp_lift0 g v k a γ) _)). apply interp_ext. exact outer.
   + apply fequal. exact arguments.
 - apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
   intros a [h]. constructor. now apply h.
 - destruct X as [params _]. destruct IHt as [scrutinee].
   destruct Sort.is_propositional; [reflexivity|].
   change (case_val (nested_head_aliases g root ρ) v γ ind p l
     (map (interp (nested_head_aliases g root ρ) v γ) (pparams p))
     (interp (nested_head_aliases g root ρ) v γ t) ≡
     case_val g v γ ind p (map_branches_k (nested_translate_heads (nested_lift_head_translation ρ)) id k l)
       (map (interp g v γ) (map (nested_translate_heads (nested_lift_head_translation ρ) k) (pparams p)))
       (interp g v γ (nested_translate_heads (nested_lift_head_translation ρ) k t))).
   refine (trans (case_val_args _ _ _ _ _ _ _
     (map (interp g v γ) (map (nested_translate_heads (nested_lift_head_translation ρ) k) (pparams p))) _
     (interp g v γ (nested_translate_heads (nested_lift_head_translation ρ) k t)) _ _) _).
   + rw map_map. apply map_eqS. eapply All_impl; [exact params|]. intros a [h]. constructor. now apply h.
   + now apply scrutinee.
   + unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS.
     eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros index. cbn.
     apply h. now apply nested_outer_assignment_context.
 - destruct IHt as [value]. destruct Sort.is_propositional; [reflexivity|].
   exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (value k γ outer)).
 - rw length_map !map_map. apply fix_val_ext.
   + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. cbn. now apply h.
   + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. cbn.
     apply h. now apply nested_outer_assignment_context.
 - destruct IHt as [h]. exact (h k γ outer).
 - destruct IHt2 as [h]. exact (h k γ outer).
 - destruct IHt as [h]. exact (h k γ outer).
Qed.

Theorem nested_head_alias_interpretation g root ρ v t :
 interp (nested_head_aliases g root ρ) v root t ≡
 interp g v root (nested_translate_heads (nested_lift_head_translation ρ) 0 t).
Proof.
 destruct (nested_head_alias_interpretation_box g root ρ v t) as [h].
 apply h. intros i. reflexivity.
Qed.
Theorem nested_head_alias_certificate_interpretation Γ bindings t mask g v root :
 nested_head_capture_certificate mask Γ bindings t ->
 interp (nested_head_aliases g root (nested_head_lookup bindings)) v root t ≡
 interp g v (capture_environment mask root) (nested_captured_head_translation mask bindings t).
Proof.
 intros [[context_scope term_scope] restored].
 refine (trans (nested_head_alias_interpretation g root _ v t) _).
 refine (match restored in _ = original return
   interp g v root original ≡ interp g v (capture_environment mask root)
     (nested_captured_head_translation mask bindings t) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (nested_captured_head_translation mask bindings t) root).
Qed.
Theorem nested_head_alias_capture_interpretation Γ bindings t protected mask g v root :
 capture_prune Γ (t::nested_head_capture_roots bindings) protected = Some mask ->
 interp (nested_head_aliases g root (nested_head_lookup bindings)) v root t ≡
 interp g v (capture_environment mask root) (nested_captured_head_translation mask bindings t).
Proof.
 intro computed. exact (trans (nested_head_alias_interpretation g root _ v t)
   (nested_head_capture_interpretation Γ bindings t protected mask g v root computed)).
Qed.
End ModelHeadTranslation.
