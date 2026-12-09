(* Distributed under the terms of the MIT license. *)
(** * Milestone M3: the compiled MVP target is well formed and supported

    The compiled target of a nested block is a [nested_declaration_block]:
    the main bodies ([originals]) followed by the container copies
    ([copies]), all sharing the block parameters.  This file proves, for every
    such block in the MVP shape ([nested_mvp_targetb]: no captures, no
    indices, informative sorts, constructor results exactly the uniform
    parameters, non-dependent field telescopes):

    - [nested_compiled_target_supported]: the target is in the plain supported
      fragment ([supported_decl /\ plain_decl]) as soon as its parameters and
      constructor views are valid; validity is part of the production check,
      so [nested_compiled_target_checked_supported] needs no further premise;
    - [nested_compiled_target_block_shape]: the target is a [block_shape] for
      every selection, in particular the copy selection used by M5;
    - [nested_compiled_target_on_inductive] / [_environment]: the checked
      target is [on_inductive] and installs into a well-formed environment.

    In the MVP fragment captures are empty or closed, so they are
    specialized away and the copies carry no capture indices; M2's open
    problem (restriction R: annotation junk and dependency taint in child
    openings) does not arise.  The typing obligations of the production check
    ([nested_body_check]) remain caller premises: transporting them from the
    source derivation is not done here. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedSpec SupportedDec SupportedNestedSpec
 NestedMutualSyntax NestedMutualDeclarations NestedMutualChecking
 ModelNestedBlockRealization SetTheory ModelNestedMutualRealization NestedStagedTyping.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.ModelNestedMutualRealization.ModelNestedChecking.
Set Default Goal Selector "!".

(** ** The MVP shape of a compiled target *)

Definition nested_mvp_constructorb target u originals (params : list nested_binder) view : bool :=
 nondep_fields 0 (nested_constructor_fields target u originals view) &&
 is_nil (skipn #|params| (nested_constructor_result view)).
(** G3: the constructors of the compiled originals may have dependent fields
    (a field may mention earlier non-recursive fields), as in the plain
    supported fragment ([rec_args_ok]); only the copies stay non-dependent. *)
(** G4: the results of the originals may carry indices after the uniform
    parameters ([nested_mvp_orig_bodyb] below does not require empty
    indices either); only the copies stay index-free. *)
Definition nested_mvp_orig_constructorb target u originals (params : list nested_binder) view : bool :=
 forallb is_assumption (nested_constructor_fields target u originals view) &&
 rec_args_ok target [] (nested_constructor_fields target u originals view).
Definition nested_mvp_body_withb (cb : nested_constructor_view -> bool) (view : nested_body_view) : bool :=
 is_nil view.(nbv_captures) && is_nil view.(nbv_indices) &&
 negb (Sort.is_propositional view.(nbv_sort)) &&
 forallb (fun c => cb c.2) view.(nbv_constructors).
Definition nested_mvp_bodyb target u originals params (view : nested_body_view) : bool :=
 nested_mvp_body_withb (nested_mvp_constructorb target u originals params) view.
Definition nested_mvp_orig_bodyb target u originals params (view : nested_body_view) : bool :=
 negb (Sort.is_propositional view.(nbv_sort)) &&
 forallb (fun c => nested_mvp_orig_constructorb target u originals params c.2) view.(nbv_constructors).
Definition nested_mvp_targetb target universes params originals copies : bool :=
 forallb (nested_mvp_orig_bodyb target (Instance.of_level_instance (abstract_instance universes)) #|originals| params)
   originals &&
 forallb (nested_mvp_bodyb target (Instance.of_level_instance (abstract_instance universes)) #|originals| params)
   copies.
(** G5: the indexed MVP target. The copies are checked like the originals
    (assumption fields, [rec_args_ok], informative sort); they may carry
    indices, dependent fields and (G6b) captures: the capture fields are
    ordinary leading fields of the compiled constructors. [nested_mvp_targetb] implies it
    ([nested_mvp_targetb_itargetb]). *)
Definition nested_mvp_itargetb target universes params originals copies : bool :=
 forallb (nested_mvp_orig_bodyb target (Instance.of_level_instance (abstract_instance universes)) #|originals| params)
   (originals ++ copies).

(** ** Generic syntactic facts *)

Lemma nondep_rec_args_ok kn T : forall q recs, nondep_fields q T = true ->
 forallb (fun i => i <? q) recs = true -> rec_args_ok kn recs T = true.
Proof.
 induction T as [|d T IH]; intros q recs nd hr; [reflexivity|].
 destruct d as [na [body|] ty]; cbn in nd; [discriminate|]. cbn [rec_args_ok decl_body decl_type].
 move/andP: nd => [fresh rest]. apply/andP; split.
 - apply forallb_forall. intros i hi.
   move: (proj1 (forallb_forall _ _) hr i hi) => /Nat.ltb_lt lt. cbn. rw andb_true_r.
   exact (noccur_between_sub _ 0 q i 1 fresh (Nat.le_0_l _) ltac:(lia)).
 - apply (IH (S q)); [exact rest|].
   have shifted : forallb (fun i => i <? S q) (map S recs) = true.
   { rw forallb_map. apply forallb_forall. intros i hi.
     move: (proj1 (forallb_forall _ _) hr i hi) => /Nat.ltb_lt lt. apply Nat.ltb_lt. lia. }
   destruct (negb (no_ind_occ kn ty)); [|exact shifted].
   cbn. apply/andP; split; [apply Nat.ltb_lt; lia|exact shifted].
Qed.

Lemma Forall_rev_intro {A} (P : A -> Prop) l : Forall P l -> Forall P (List.rev l).
Proof.
 intro h. apply Forall_forall. intros x hx. apply in_rev in hx. exact (proj1 (Forall_forall _ _) h x hx).
Qed.

Lemma nested_binders_context_assumptions_none bs :
 Forall (fun d => d.(decl_body) = None) (nested_binders_context bs).
Proof.
 apply Forall_rev_intro. apply Forall_forall. intros d hd. apply in_map_iff in hd.
 destruct hd as [b [<- _]]. reflexivity.
Qed.

Lemma nested_binders_valid_absent source target Γ bs : nested_binders_valid source target Γ bs ->
 Forall (fun d => no_ind_occ target d.(decl_type) /\ option_default (no_ind_occ target) d.(decl_body) true)
   (nested_binders_context bs).
Proof.
 intro valid. apply Forall_rev_intro.
 induction valid as [Γ|Γ b bs dom valid IH]; cbn; constructor; [|exact IH].
 split; [|reflexivity]. unfold nested_retained in dom. now move/andP: dom => [_ h].
Qed.

Lemma nested_block_bodies_forall target universes params originals copies (P : one_inductive_body -> Prop) :
 (forall b view, nth_error (originals ++ copies) b = Some view ->
   P (nested_declaration_body target (Instance.of_level_instance (abstract_instance universes)) #|originals| params b view)) ->
 Forall P (ind_bodies (nested_declaration_block target universes params originals copies)).
Proof.
 intro each. apply Forall_forall. intros body member. apply In_nth_error in member. destruct member as [b found].
 cbn in found. rw nth_error_mapi in found.
 destruct (nth_error (originals ++ copies) b) as [view|] eqn:fv; [|discriminate].
 inversion found; subst body. exact (each b view fv).
Qed.

Lemma nested_mvp_body_with_spec cb view :
 nested_mvp_body_withb cb view = true ->
 view.(nbv_captures) = [] /\ view.(nbv_indices) = [] /\
 Sort.is_propositional view.(nbv_sort) = false /\
 forall c, In c view.(nbv_constructors) -> cb c.2 = true.
Proof.
 unfold nested_mvp_body_withb. move=> /andP [/andP [/andP [caps idx] sort] ctors].
 split; [destruct (nbv_captures view); [reflexivity|discriminate]|].
 split; [destruct (nbv_indices view); [reflexivity|discriminate]|].
 split; [destruct (Sort.is_propositional (nbv_sort view)); [discriminate|reflexivity]|].
 intros c hc. exact (proj1 (forallb_forall _ _) ctors c hc).
Qed.

Lemma nondep_forallb_assumption q T : nondep_fields q T = true -> forallb is_assumption T = true.
Proof.
 induction T as [|[na [b|] ty s] T IH] in q |- *; cbn; [reflexivity|discriminate|].
 move/andP => [_ rest]. exact (IH _ rest).
Qed.

Lemma forallb_assumption_bodies T : forallb is_assumption T = true -> Forall (fun d => d.(decl_body) = None) T.
Proof.
 induction T as [|[na [b|] ty s] T IH]; cbn; [constructor|discriminate|].
 intro rest. constructor; [reflexivity|exact (IH rest)].
Qed.

(** The facts every body of an indexed MVP target satisfies. *)
Lemma nested_mvp_ibody_weak target universes params originals copies b view :
 nested_mvp_itargetb target universes params originals copies = true ->
 nth_error (originals ++ copies) b = Some view ->
 let u := Instance.of_level_instance (abstract_instance universes) in
 True /\
 Sort.is_propositional view.(nbv_sort) = false /\
 forall c, In c view.(nbv_constructors) ->
   forallb is_assumption (nested_constructor_fields target u #|originals| c.2) = true /\
   rec_args_ok target [] (nested_constructor_fields target u #|originals| c.2) = true.
Proof.
 move=> ho found u. apply nth_error_In in found.
 move: (proj1 (forallb_forall _ _) ho view found) => /andP [sort ctors].
 split; [exact I|].
 split; [destruct (Sort.is_propositional (nbv_sort view)); [discriminate|reflexivity]|].
 intros c hcin. move: (proj1 (forallb_forall _ _) ctors c hcin) => /andP [ha hr].
 split; [exact ha|exact hr].
Qed.

Lemma nested_mvp_targetb_itargetb target universes params originals copies :
 nested_mvp_targetb target universes params originals copies = true ->
 nested_mvp_itargetb target universes params originals copies = true.
Proof.
 move=> /andP [ho hc]. rw /nested_mvp_itargetb forallb_app ho /=.
 apply forallb_forall. intros view fc.
 destruct (nested_mvp_body_with_spec _ _ (proj1 (forallb_forall _ _) hc view fc)) as (hcap & _ & hsort & ctors).
 rw /nested_mvp_orig_bodyb hsort /=. apply forallb_forall. intros c hcin.
 move: (ctors c hcin) => /andP [nd _]. apply/andP; split.
 - exact (nondep_forallb_assumption _ _ nd).
 - exact (nondep_rec_args_ok _ _ 0 [] nd eq_refl).
Qed.

(** The facts every body of an MVP target satisfies (originals and copies). *)
Lemma nested_mvp_body_weak target universes params originals copies b view :
 nested_mvp_targetb target universes params originals copies = true ->
 nth_error (originals ++ copies) b = Some view ->
 let u := Instance.of_level_instance (abstract_instance universes) in
 True /\
 Sort.is_propositional view.(nbv_sort) = false /\
 forall c, In c view.(nbv_constructors) ->
   forallb is_assumption (nested_constructor_fields target u #|originals| c.2) = true /\
   rec_args_ok target [] (nested_constructor_fields target u #|originals| c.2) = true.
Proof. intros h. exact (nested_mvp_ibody_weak _ _ _ _ _ _ _ (nested_mvp_targetb_itargetb _ _ _ _ _ h)). Qed.

(** The copies carry no indices. *)
Lemma nested_mvp_body_copy_indices target universes params originals copies b view :
 nested_mvp_targetb target universes params originals copies = true ->
 #|originals| <= b -> nth_error (originals ++ copies) b = Some view ->
 view.(nbv_indices) = [] /\
 forall c, In c view.(nbv_constructors) -> skipn #|params| (nested_constructor_result c.2) = [].
Proof.
 move=> /andP [_ hc] le found. rw nth_error_app_ge in found; [exact le|].
 destruct (nested_mvp_body_with_spec _ _ (proj1 (forallb_forall _ _) hc view (nth_error_In _ _ found)))
   as (_ & idx & _ & ctors).
 split; [exact idx|]. intros c hcin. move: (ctors c hcin) => /andP [_ hn].
 destruct (skipn _ _); [reflexivity|discriminate].
Qed.

(** The copies are moreover non-dependent. *)
Lemma nested_mvp_body_copy target universes params originals copies b view :
 nested_mvp_targetb target universes params originals copies = true ->
 #|originals| <= b -> nth_error (originals ++ copies) b = Some view ->
 forall c, In c view.(nbv_constructors) ->
   nondep_fields 0 (nested_constructor_fields target (Instance.of_level_instance (abstract_instance universes))
     #|originals| c.2) = true.
Proof.
 move=> /andP [_ hc] le found. rw nth_error_app_ge in found; [exact le|].
 destruct (nested_mvp_body_with_spec _ _ (proj1 (forallb_forall _ _) hc view (nth_error_In _ _ found)))
   as (_ & _ & _ & ctors).
 intros c hcin. move: (ctors c hcin) => /andP [nd _]. exact nd.
Qed.

(** ** M3 (b): the compiled target is in the plain supported fragment *)

Section Target.
Context (source target : kername) (universes : universes_decl) (params : list nested_binder)
 (originals copies : list nested_body_view).
Let md := nested_declaration_block target universes params originals copies.
Let u := Instance.of_level_instance (abstract_instance universes).

Theorem nested_compiled_target_supported :
 nested_binders_valid source target [] params ->
 (forall b view k c, nth_error (originals ++ copies) b = Some view -> nth_error view.(nbv_constructors) k = Some c ->
   nested_constructor_valid source target md #|originals| (nested_binders_context params) c.2) ->
 nested_mvp_itargetb target universes params originals copies = true ->
 supported_decl target md /\ plain_decl target md.
Proof.
 intros pvalid cvalid mvp. split; [|split; [split|]].
 - right; right. apply nested_block_bodies_forall. intros b view found.
   destruct (nested_mvp_ibody_weak _ _ _ _ _ _ _ mvp found) as [_ [sort ctors]].
   split; [exact sort|]. apply Forall_forall. intros cd hcd. cbn in hcd.
   apply in_map_iff in hcd. destruct hcd as [c [<- hc]]. cbn.
   destruct (ctors c hc) as [ha hr]. split.
   + apply Forall_rev_intro. apply Forall_forall. intros d hd.
     have none := proj1 (Forall_forall _ _) (forallb_assumption_bodies _ ha) d hd. now rw none.
   + rw List.rev_involutive. exact hr.
 - exact (nested_binders_valid_absent _ _ _ _ pvalid).
 - apply nested_block_bodies_forall. intros b view found.
   apply Forall_forall. intros cd hcd. cbn in hcd.
   apply in_map_iff in hcd. destruct hcd as [c [<- hc]]. cbn.
   apply In_nth_error in hc. destruct hc as [k hk].
   apply Forall_rev_intro. exact (nested_constructor_fields_plain _ _ _ _ _ _ (cvalid b view k c found hk)).
 - apply nested_block_bodies_forall. intros b view found.
   destruct (nested_mvp_ibody_weak _ _ _ _ _ _ _ mvp found) as [_ [sort _]].
   cbn. intro e. rw e in sort. discriminate.
Qed.

Theorem nested_compiled_target_supportedb :
 nested_binders_valid source target [] params ->
 (forall b view k c, nth_error (originals ++ copies) b = Some view -> nth_error view.(nbv_constructors) k = Some c ->
   nested_constructor_valid source target md #|originals| (nested_binders_context params) c.2) ->
 nested_mvp_itargetb target universes params originals copies = true ->
 supported_declb target md = true /\ plain_declb target md = true.
Proof.
 intros pvalid cvalid mvp. destruct (nested_compiled_target_supported pvalid cvalid mvp) as [s p].
 split; [exact (proj2 (supported_declb_spec _ _) s)|exact (proj2 (plain_declb_spec _ _) p)].
Qed.

(** ** M3 (c): the M5 block shape, for every selection *)

Theorem nested_compiled_target_block_shape sel :
 nested_mvp_targetb target universes params originals copies = true ->
 (forall b, sel b = true -> #|originals| <= b) -> block_shape target md sel.
Proof.
 intros mvp hsel. split.
 - cbn. unfold nested_binders_context. now rw ?List.length_rev ?length_map.
 - exact (bodies_assumption_context _ (nested_binders_context_assumptions_none params)).
 - intros b body found. cbn in found. rw nth_error_mapi in found.
   destruct (nth_error (originals ++ copies) b) as [view|] eqn:fv; [|discriminate].
   inversion found; subst body; clear found.
   destruct (nested_mvp_body_weak _ _ _ _ _ _ _ mvp fv) as [_ [sort _]].
   split; [exact sort|]. intros k cd cfound. cbn in cfound. rw nth_error_map in cfound.
   destruct (nth_error (nbv_constructors view) k) as [c|] eqn:fc; [|discriminate].
   inversion cfound; subst cd; clear cfound. cbn.
   intros selected.
   have res := proj2 (nested_mvp_body_copy_indices _ _ _ _ _ _ _ mvp (hsel b selected) fv) c (nth_error_In _ _ fc).
   split; [exact res|]. rw List.rev_involutive.
   exact (nested_mvp_body_copy _ _ _ _ _ _ _ mvp (hsel b selected) fv c (nth_error_In _ _ fc)).
Qed.

Theorem nested_compiled_target_iblock_shape sel :
 nested_mvp_itargetb target universes params originals copies = true -> iblock_shape md sel.
Proof.
 intros mvp. split.
 - cbn. unfold nested_binders_context. now rw ?List.length_rev ?length_map.
 - exact (bodies_assumption_context _ (nested_binders_context_assumptions_none params)).
 - intros b body found. cbn in found. rw nth_error_mapi in found.
   destruct (nth_error (originals ++ copies) b) as [view|] eqn:fv; [|discriminate].
   inversion found; subst body; clear found.
   destruct (nested_mvp_ibody_weak _ _ _ _ _ _ _ mvp fv) as [_ [sort ctors]].
   split; [exact sort|]. intros k cd cfound. cbn in cfound. rw nth_error_map in cfound.
   destruct (nth_error (nbv_constructors view) k) as [c|] eqn:fc; [|discriminate].
   inversion cfound; subst cd; clear cfound. cbn. intros _.
   rw List.rev_involutive. exact (forallb_assumption_bodies _ (proj1 (ctors c (nth_error_In _ _ fc)))).
Qed.



(** ** M3 (a): checked targets are inductives and install *)

Context {cf : checker_flags} {gc : GuardChecker}.

Lemma nested_body_checks_valid Σ :
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 forall b view k c, nth_error (originals ++ copies) b = Some view -> nth_error view.(nbv_constructors) k = Some c ->
   nested_constructor_valid source target md #|originals| (nested_binders_context params) c.2.
Proof.
 intros bodies b view k c found fk.
 have check := Alli_nth_error _ _ _ _ _ _ bodies found. cbn in check.
 destruct check as [_ ctors _ _].
 exact (ncc_valid _ _ _ _ _ _ _ _ _ (All_nth_error _ _ _ _ _ ctors fk)).
Qed.

Theorem nested_compiled_target_checked_supported Σ :
 nested_binders_valid source target [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 nested_mvp_itargetb target universes params originals copies = true ->
 supported_decl target md /\ plain_decl target md.
Proof.
 intros pvalid bodies. exact (nested_compiled_target_supported pvalid (nested_body_checks_valid Σ bodies)).
Qed.

Theorem nested_compiled_target_on_inductive Σ :
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 on_inductive (lift_typing typing) Σ target md.
Proof. exact (nested_declaration_block_checked Σ source target universes params originals copies). Qed.

End Target.

Theorem nested_compiled_target_environment {cf : checker_flags} {gc : GuardChecker}
 univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 nested_mvp_itargetb target universes params originals copies = true ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro) ×
 (on_inductive (lift_typing typing) Σ target md ×
  (supported_decl target md /\ plain_decl target md) ×
  forall sel, iblock_shape md sel).
Proof.
 intros base Σ md wellformed fresh universes_wf valid typed staged bodies mvp.
 split; [|split; [|split]].
 - exact (nested_declaration_environment_checked univs retro rest source target universes params originals copies
     wellformed fresh universes_wf valid typed staged bodies).
 - exact (nested_compiled_target_on_inductive source target universes params originals copies Σ valid typed staged bodies).
 - exact (nested_compiled_target_checked_supported source target universes params originals copies Σ valid bodies mvp).
 - intro sel. exact (nested_compiled_target_iblock_shape target universes params originals copies sel mvp).
Qed.

(** The same without the staged premise (derived by
    [NestedStagedTyping.nested_staged_binders_typed]). *)
Theorem nested_compiled_target_environment_unstaged {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect}
 univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 nested_mvp_itargetb target universes params originals copies = true ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro) ×
 (on_inductive (lift_typing typing) Σ target md ×
  (supported_decl target md /\ plain_decl target md) ×
  forall sel, iblock_shape md sel).
Proof.
 intros base Σ md wellformed fresh universes_wf valid typed bodies mvp.
 exact (nested_compiled_target_environment univs retro rest source target universes params originals copies
   wellformed fresh universes_wf valid typed
   (nested_staged_binders_typed univs retro rest source target universes params originals copies
      wellformed fresh universes_wf typed bodies) bodies mvp).
Qed.

(** ** M3 (a)+(b) in the set model: a checked MVP target extends a modeled
    environment, with the supported/plain premises of
    [nested_declaration_model] discharged generically. *)
Module NestedSupportedTargetModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedChecking.ModelNestedChecking Z C.

Theorem nested_compiled_target_model {cf : checker_flags}
 univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> env_model base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 nested_mvp_itargetb target universes params originals copies = true ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro) ×
 env_model (mk_global_env univs ((target, InductiveDecl md) :: rest) retro).
Proof.
 intros base Σ md wellformed model fresh universes_wf valid typed staged bodies mvp.
 destruct (nested_compiled_target_supportedb source target universes params originals copies valid
   (nested_body_checks_valid source target universes params originals copies Σ bodies) mvp) as [s p].
 exact (nested_declaration_model univs retro rest source target universes params originals copies
   wellformed model fresh universes_wf valid typed staged bodies s p).
Qed.

Theorem nested_compiled_target_model_unstaged {cf : checker_flags}
 univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> env_model base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 nested_mvp_itargetb target universes params originals copies = true ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro) ×
 env_model (mk_global_env univs ((target, InductiveDecl md) :: rest) retro).
Proof.
 intros base Σ md wellformed model fresh universes_wf valid typed bodies mvp.
 exact (nested_compiled_target_model univs retro rest source target universes params originals copies
   wellformed model fresh universes_wf valid typed
   (nested_staged_binders_typed (gcc := structural_guard_checker_correct)
      univs retro rest source target universes params originals copies
      wellformed fresh universes_wf typed bodies) bodies mvp).
Qed.
End NestedSupportedTargetModel.
