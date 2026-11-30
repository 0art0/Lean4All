(** * Run 126: an evaluable form of the born-field check

    [mvp_born_tyck] (NestedMvpBornFieldCk.v) recomputes, for every born field,
    the whole copy context of its prefix ([mvp_copy_ctxf]) and, inside every
    emitted target, the block [mt] and the number of originals (section
    [Let]s).  Measured on the emitted table of [PCUICTyping.typing] this costs
    ~20 s (recorder) per prefix field, i.e. hours on the two big keys.

    [mvp_born_tyck_c] walks a constructor once: the copy context is
    accumulated field by field and the block and its number of originals
    are parameters computed once by the caller.  The universe test is the
    level test [mvp_lv_univb L] (NestedMvpUnivL.v) over a level set [L] included in the
    levels of the target environment ([mvp_lv_univb_wf]); it does not read
    the universes of the environment.
    [mvp_born_tyck_c_spec] gives back the per-field hypothesis of
    [copy_born_ok_tyck]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification PCUICReflect PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpCtorTyping NestedMvpFixT
  NestedMvpBornFieldCk NestedMvpUnivL.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section BornFieldCkC.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {hxf : mvp_hxf} {orc : mvp_orc}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body) (cps : list nested_body_view).
Context (k : mvp_key) (cmd : mutual_inductive_body) (kc : list nested_binder).
Context (cso : sort -> nested_binder -> bool) (base : nat) (vc : nested_field_view -> nested_field_view).
Context (fxt : term -> term) (fxs : term -> sort -> sort).
Context (lk : kername -> option global_decl) (cv : context -> Sort.t -> term -> term -> bool).

Let mt := nested_declaration_block target md.(ind_universes) (mvp_params md)
  (mvp_originals Σ0.(declarations) kn target md) cps.
Let Γc : context := nested_binders_context kc.

(** The emitted target at position [i], for a given block [mt'] with [o'] originals. *)
Definition mvp_copy_ftgt_p (mt' : mutual_inductive_body) (o' : nat) (fb : nat -> term -> option nested_field_view)
  (i : nat) (d : context_decl) : term :=
  nested_field_target target (abstract_ind_instance mt') o'
    (mvp_copy_field_gbft target md cso fxt kc base vc fb k.1.1 cmd k i d.(decl_type)).

(** The born-field check at position [q] in the given copy context [Ξc]. *)
Definition mvp_born_tyck1 (mt' : mutual_inductive_body) (o' : nat) (L : LevelSet.t) (Ξc : context)
  (q : nat) (d : context_decl) (v : nested_field_view) : bool :=
  let σ := mvp_copy_fsort k cmd kc cso fxs q d in
  let t := nested_field_target target (abstract_ind_instance mt') o' v in
  if mvp_infer_cv lk mvp_poly_inst cv (md.(ind_params) ,,, (Ξc ++ Γc)) t == Some (tSort σ) then
    if mvp_lv_univb L t then relevance_of_sort σ == relevance_of_sort d.(decl_sort) else false
  else false.

Fixpoint mvp_born_tyck_go (mt' : mutual_inductive_body) (o' : nat) (L : LevelSet.t)
  (fb : nat -> term -> option nested_field_view) (q : nat) (Ξc : context) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F' =>
    if match fb q d.(decl_type) with Some v => mvp_born_tyck1 mt' o' L Ξc q d v | None => true end
    then mvp_born_tyck_go mt' o' L fb (S q)
      (vass d.(decl_name) (mvp_copy_fsort k cmd kc cso fxs q d) (mvp_copy_ftgt_p mt' o' fb q d) :: Ξc) F'
    else false
  end.

(** All born fields of a constructor (source fields [A], outermost first). *)
Definition mvp_born_tyck_c (mt' : mutual_inductive_body) (o' : nat) (L : LevelSet.t)
  (fb : nat -> term -> option nested_field_view) (A : context) : bool :=
  mvp_born_tyck_go mt' o' L fb 0 [] A.

Context (L : LevelSet.t)
  (hL : LevelSet.Subset L (global_ext_levels (arities_env (Σ0, md.(ind_universes)) target mt))).
Local Abbreviation O := #|mvp_originals Σ0.(declarations) kn target md|.

Lemma mvp_born_tyck1_of fb Ξ1 d v :
  mvp_born_tyck1 mt O L (mvp_copy_ctxf Σ0 kn target md cps k cmd kc cso base vc fxt fxs fb Ξ1) #|Ξ1| d v ->
  mvp_born_tyck Σ0 kn target md cps k cmd kc cso base vc fxt fxs lk cv fb Ξ1 d v.
Proof.
  rw /mvp_born_tyck1 /mvp_born_tyck.
  destruct (_ == _); [|discriminate]. destruct mvp_lv_univb eqn:hu; [|discriminate].
  rw (mvp_lv_univb_wf _ L _ hL hu). exact.
Qed.

Lemma mvp_born_tyck_go_spec fb :
  forall F Ξ0,
  mvp_born_tyck_go mt O L fb #|Ξ0| (mvp_copy_ctxf Σ0 kn target md cps k cmd kc cso base vc fxt fxs fb Ξ0) F ->
  forall Ξ1 d Ξ2 v, F = Ξ1 ++ d :: Ξ2 -> fb (#|Ξ0| + #|Ξ1|) d.(decl_type) = Some v ->
  mvp_born_tyck Σ0 kn target md cps k cmd kc cso base vc fxt fxs lk cv fb (Ξ0 ++ Ξ1) d v.
Proof.
  induction F as [|d0 F IH]; intros Ξ0 hgo Ξ1 d Ξ2 v eF hfb.
  - destruct Ξ1; discriminate.
  - cbn [mvp_born_tyck_go] in hgo.
    destruct Ξ1 as [|d1 Ξ1].
    + cbn in eF. injection eF as -> ->. rw Nat.add_0_r in hfb.
      rw hfb in hgo. rw app_nil_r. apply mvp_born_tyck1_of.
      destruct mvp_born_tyck1; [reflexivity|discriminate].
    + cbn in eF. injection eF as -> eF.
      destruct (match fb #|Ξ0| d1.(decl_type) with Some v => _ | None => true end); [|discriminate].
      have e : Ξ0 ++ d1 :: Ξ1 = (Ξ0 ++ [d1]) ++ Ξ1 by rw -app_assoc.
      rw e. apply (IH (Ξ0 ++ [d1])) with (Ξ2 := Ξ2); [|exact eF|].
      * rw length_app /= Nat.add_1_r mvp_copy_ctxf_snoc. exact hgo.
      * rw length_app /= -Nat.add_assoc. exact hfb.
Qed.

Lemma mvp_born_tyck_c_spec fb A :
  mvp_born_tyck_c mt O L fb A ->
  forall Ξ1 d Ξ2 v, A = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v ->
  mvp_born_tyck Σ0 kn target md cps k cmd kc cso base vc fxt fxs lk cv fb Ξ1 d v.
Proof.
  move=> h Ξ1 d Ξ2 v eA hfb.
  exact (mvp_born_tyck_go_spec fb A [] h Ξ1 d Ξ2 v eA hfb).
Qed.

End BornFieldCkC.
