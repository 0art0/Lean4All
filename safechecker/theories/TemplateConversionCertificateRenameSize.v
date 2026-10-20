(* Distributed under the terms of the MIT license. *)
(** Renaming preserves the size of retained normalization certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalRenaming
 PCUICNormalCertificateRename.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Section Size.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
(** Branch certificates need the same well-formedness metadata as renaming. *)
Definition rename_size_goal Δ f j (source : certified_derivation Σ j)
 (renamed : nj_rename_goal (Σ := Σ) Δ f j) : Prop :=
 match j as j' return certified_derivation Σ j' -> nj_rename_goal (Σ := Σ) Δ f j' -> Prop with
 | nj_branches _ ci md id p k ctors brs n => fun source renamed =>
     forall wfp declared branches,
     certified_derivation_size _ (renamed wfp declared branches) = certified_derivation_size _ source
 | _ => fun source renamed => certified_derivation_size _ renamed = certified_derivation_size _ source
 end source renamed.

(** Reindexing a certificate changes no constructors. *)
Lemma certificate_size_reindex {I : Type} (J : I -> normalization_judgment) x y (same : x = y)
 (cert : certified_derivation Σ (J x)) :
 certified_derivation_size _ (eq_rect x (fun z => certified_derivation Σ (J z)) cert y same) =
 certified_derivation_size _ cert.
Proof. destruct same. reflexivity. Qed.

Lemma reindex_application {I : Type} (F G : I -> Type) x y (same : x = y)
 (f : F x -> G x) (arg : F y) :
 (eq_rect x (fun z => F z -> G z) f y same) arg =
 eq_rect x G (f (eq_rect y F arg x (eq_sym same))) y same.
Proof. destruct same. reflexivity. Qed.

Local Ltac push_size_casts :=
 repeat multimatch goal with
 | |- context [(@eq_rect ?I ?x ?P ?fn ?y ?same) ?arg] =>
   let F := constr:(fun z : I => ltac:(let T := eval cbv beta in (P z) in
     lazymatch T with ?A -> ?B => exact A end)) in
   let G := constr:(fun z : I => ltac:(let T := eval cbv beta in (P z) in
     lazymatch T with ?A -> ?B => exact B end)) in
   rw (reindex_application F G x y same fn arg)
 end.

Local Ltac erase_size_casts :=
 repeat multimatch goal with
 | |- context [@eq_rect ?I ?x ?P ?cert ?y ?same] =>
   let J := constr:(fun z : I => ltac:(
     let T := eval cbv beta in (P z) in
     lazymatch T with certified_derivation _ ?index => exact index end)) in
   let preserved := fresh "preserved" in
   pose proof (certificate_size_reindex J x y same cert) as preserved;
   first [rw preserved | unfold certified_derivation_size in preserved; rw preserved];
   clear preserved
 end.

Local Ltac refold_renamed_children :=
 repeat multimatch goal with
 | child : certified_derivation Σ ?j |- context[?F ?j ?c ?D ?g ?r] =>
   constr_eq child c;
   let old := constr:(@F j child D g r) in
   let new := constr:(@certified_derivation_rename cf Σ wfΣ j child D g r) in
   tryif constr_eq old new then fail else change old with new
 end.

Local Ltac variable_spine_absurd :=
 match goal with
 | same : ?t = mkApps ?head ?args |- _ =>
   destruct (mkApps_nisApp (eq_sym same) eq_refl) as [impossible _]; discriminate impossible
 | same : mkApps ?head ?args = ?t |- _ =>
   destruct (mkApps_nisApp same eq_refl) as [impossible _]; discriminate impossible
 end.

Section VariableRules.
Context {Γ Δ : context} {f : nat -> nat}.
Lemma any_rel_step_size i u (step : whred1 Σ Γ (tRel i) u) :
 certified_derivation_size _ step = 1.
Proof. unfold whred1 in step. depelim step; try variable_spine_absurd. reflexivity. Qed.

Lemma any_rel_stop_size i (stop : whne Σ Γ (tRel i)) :
 certified_derivation_size _ stop = 1.
Proof. unfold whne in stop. depelim stop; try variable_spine_absurd. reflexivity. Qed.
Lemma neutral_rel_rename_size (hr : nren (Σ := Σ) Γ Δ f) i decl s
 (found : nth_error Γ i = Some decl)
 (hne : certified_derivation Σ (nj_whne Δ (rename f (tRel i))))
 (typed : typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s))
 (sorted : normal_sort_eqb Σ s decl.(decl_sort) = true) :
 certified_derivation_size _ (ren_neutral_rel hr found hne typed sorted) =
 S (certified_derivation_size _ hne).
Proof.
 destruct hr as [[wfD preserves] [injective [assumptions sorts]]].
 unfold ren_neutral_rel. cbn [fst snd].
 match goal with
 | |- context [preserves ?k ?decl ?ok ?located] =>
   destruct (preserves k decl ok located) as [decl' [found' [names [types bodies]]]]
 end.
 unfold eq_rect_r. push_size_casts. erase_size_casts.
 cbn [certified_derivation_size certified_derivation_rec].
 unfold eq_rect_r. push_size_casts. erase_size_casts.
 reflexivity.
Qed.
End VariableRules.

Theorem certified_derivation_rename_size j (h : certified_derivation Σ j) :
 forall Δ f (hr : nren (Σ := Σ) (nj_ctx j) Δ f),
 rename_size_goal Δ f j h (certified_derivation_rename h Δ f hr).
Proof.
 induction h; intros Θ ff hr; cbn [rename_size_goal] in *.
 all: intros.
 all: (lazy beta iota zeta delta [certified_derivation_rename certified_derivation_rect certified_derivation_rec];
 refold_renamed_children;
 lazy beta iota zeta delta [ren_delta ren_rel ren_cofix_proj ren_whne_case ren_whne_case_empty
   ren_whne_fix_short ren_whne_fix_stuck ren_whne_fix_irrel ren_type_ind ren_normal_ind
   ren_normal_construct ren_neutral_proj ren_type_prod ren_normal_prod ren_context_assum
   ren_context_def ren_args_ass ren_args_def ren_mfix_cons ren_neutral_rel ren_neutral_const
   ren_whne_case_irrel ren_iota_irrel ren_fix ren_fix_arg ren_type_neutral ren_normal_fun
   ren_normal_record ren_neutral_red ren_iota ren_proj ren_spine_cons ren_neutral_app ren_whne_rel
   ren_whne_app ren_whne_fix_undef ren_branches_cons ren_neutral_fix ren_normal_cofix ren_conj_of
   ren_neutral_case ren_neutral_case_empty ren_neutral_case_irrel ren_normal_neutral];
 unfold eq_rect_r;
 push_size_casts; erase_size_casts;
 cbn [certified_derivation_size certified_derivation_rec];
 push_size_casts; erase_size_casts;
 cbn [certified_derivation_size certified_derivation_rec];
 push_size_casts; erase_size_casts;
 repeat match goal with IH : context[certified_derivation_size] |- _ =>
   unfold certified_derivation_size in IH end;
 repeat multimatch goal with IH : context[certified_derivation_rename] |- _ =>
   progress rw IH end;
 try reflexivity).
 - apply any_rel_step_size.
 - apply any_rel_stop_size.
 - change (certified_derivation_size _
     (ren_neutral_rel hr e
       (certified_derivation_rename h Θ ff hr) t e0) =
     S (certified_derivation_size _ h)).
   rw neutral_rel_rename_size. apply f_equal. exact (IHh Θ ff hr).
Qed.
End Size.
