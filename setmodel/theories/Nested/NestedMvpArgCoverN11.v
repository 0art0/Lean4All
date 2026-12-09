(** * Run 111: coverage of the n9 argument check by the n10 one

    [mvp_infer_cvs] and [mvp_check_cvis] (NestedMvpInferS.v) are monotone in
    the conversion oracle: a larger oracle keeps every success with the same
    answer ([mvp_infer_cvs_mono], [mvp_check_cvis_mono]).  Since
    [mvp_cv_d5] contains [mvp_cv_d4] ([mvp_cv_d5_of_d4]), every argument
    accepted by [mvp_arg_capb_n9] (NestedMvpArgSOpenZ9.v) is accepted by
    [mvp_arg_capb_n10] (NestedMvpArgSOpenZ10.v): [mvp_arg_capb_n10_of_n9],
    lifted to the telescope checks ([mvp_dargs_go_n10_of_n9],
    [mvp_args_capb_n10_of_n9]).  So a single n10 arg check can replace
    [n9 || n10].  Not wired into the gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpConv NestedMvpConvZ
  NestedMvpInferS NestedMvpConvTmpl NestedMvpArgSOpen NestedMvpArgSOpenZ7
  NestedMvpArgSOpenZ9 NestedMvpArgSOpenZ10.
Import MetaRocq.SetModel.Nested.NestedMvpConvZ.NestedMvpConvZT.
Set Default Goal Selector "!".

Section Mono.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B).

Lemma mvp_cmp_cv_mono Γ s T B : mvp_cmp_cv cv1 Γ s T B -> mvp_cmp_cv cv2 Γ s T B.
Proof. rw !mvp_cmp_cv_orb => /orP [->|/hcv ->] //. by rw orbT. Qed.

Lemma mvp_if_mono (b1 b2 : bool) (X : option term) T :
  (b1 -> b2) -> (if b1 then X else None) = Some T -> (if b2 then X else None) = Some T.
Proof. destruct b1; [intros h; by rw (h eq_refl)|discriminate]. Qed.

Lemma mvp_infer_cvs_mono t : forall Γ T,
  mvp_infer_cvs lk oki cv1 Γ t = Some T -> mvp_infer_cvs lk oki cv2 Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv1 Γ t1) as [T1|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv1 _ t2) as [T2|] eqn:e2;
      [|destruct T1 as [| | | |? | | | | | | | | | | | | | | | ]; discriminate].
    by rw (IHt2 _ _ e2).
  - destruct (_ && _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv1 Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv1 _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvs lk oki cv1 _ t3) as [Tb|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    apply mvp_if_mono. move=> /andP [-> /mvp_cmp_cv_mono ->]. reflexivity.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv1 Γ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvs lk oki cv1 Γ t1) as [Tb|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv1 _ t4) as [TA|] eqn:e4; [|discriminate]. rw (IHt4 _ _ e4).
    destruct (mvp_infer_cvs lk oki cv1 _ t3) as [Tt|] eqn:e3;
      [|destruct TA as [| | | |? | | | | | | | | | | | | | | | ]; discriminate].
    rw (IHt3 _ _ e3).
    destruct TA as [| | |sA| | | | | | | | | | | | | | | | ]; try discriminate.
    apply mvp_if_mono. move=> /andP [/andP [-> /mvp_cmp_cv_mono ->] /mvp_cmp_cv_mono ->]. reflexivity.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv1 Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv1 _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvs lk oki cv1 Γ t3) as [Tf|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    destruct (mvp_infer_cvs lk oki cv1 Γ t4) as [Ta|] eqn:e4; [|discriminate]. rw (IHt4 _ _ e4).
    apply mvp_if_mono. move=> /andP [/andP [-> /mvp_cmp_cv_mono ->] /mvp_cmp_cv_mono ->]. reflexivity.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    apply mvp_if_mono. move=> /andP [-> h] /=. move: h.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cvs lk oki cv1 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [/mvp_cmp_cv_mono -> h2]. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    apply mvp_if_mono. move=> /andP [-> h] /=. move: h.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cvs lk oki cv1 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [/mvp_cmp_cv_mono -> h2]. exact (IHX _ h2).
  - destruct (mvp_infer_cvs lk oki cv1 Γ t) as [TA|] eqn:e1; [|discriminate]. by rw (IHt _ _ e1).
  - destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_cvs lk oki cv1 Γ t2) eqn:e1; [|discriminate]. rw (IHt2 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv1 Γ (tProd na sA sB A B)) eqn:e3; [|discriminate]. now rw (IHt1 _ _ e3).
Qed.

Lemma mvp_check_cvis_mono Γ s t B : mvp_check_cvis lk oki cv1 Γ s t B -> mvp_check_cvis lk oki cv2 Γ s t B.
Proof.
  rw /mvp_check_cvis.
  destruct (mvp_infer_cvs lk oki cv1 Γ t) as [T|] eqn:e; [|discriminate].
  rw (mvp_infer_cvs_mono _ _ _ e). exact (mvp_cmp_cv_mono _ _ _ _).
Qed.
End Mono.

Section Cover.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.

Lemma mvp_copy_dv5_of_dv4 D Γ s T B : mvp_copy_dv4 D Γ s T B -> mvp_copy_dv5 D Γ s T B.
Proof. exact (mvp_cv_d5_of_d4 _ _ _ _ _ _ _). Qed.

Lemma mvp_sopenz10_of_z9 ue D kn target md caps ui a p :
  mvp_sopenz9_arg_mb ue D kn target md caps ui a p -> mvp_sopenz10_arg_mb ue D kn target md caps ui a p.
Proof.
  rw /mvp_sopenz9_arg_mb /mvp_sopenz10_arg_mb. destruct ue as [L|]; [|discriminate].
  move=> /andP [h1 h2]. rw h1 /=. move: h2.
  destruct (mvp_infer_cvs _ _ (mvp_copy_dv4 D) _ _) as [T0|] eqn:hi; [|discriminate].
  rw (mvp_infer_cvs_mono _ _ _ _ (mvp_copy_dv5_of_dv4 D) _ _ _ hi).
  destruct T0; try discriminate.
  exact (mvp_check_cvis_mono _ _ _ _ (mvp_copy_dv5_of_dv4 _) _ _ _ _).
Qed.

Context (ue : option LevelSet.t) (D : global_declarations) (kn target : kername) (md mt : mutual_inductive_body).

Lemma mvp_arg_capb_n10_of_n9 caps ui a p :
  mvp_arg_capb_n9 ue D kn target md mt caps ui a p -> mvp_arg_capb_n10 ue D kn target md mt caps ui a p.
Proof.
  rw /mvp_arg_capb_n9 /mvp_arg_capb_n10 => /orP [->|h] //. by rw (mvp_sopenz10_of_z9 _ _ _ _ _ _ _ _ _ h) orbT.
Qed.

Lemma mvp_dargs_go_n10_of_n9 caps ui prev safe args ps :
  mvp_dargs_go_n9 ue D kn target md mt caps ui prev safe args ps -> mvp_dargs_go_n10 ue D kn target md mt caps ui prev safe args ps.
Proof.
  revert ui prev safe ps. induction args as [|a args IH]; intros ui prev safe [|p ps]; cbn; try done.
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  rw h1 h2 h3 (mvp_arg_capb_n10_of_n9 _ _ _ _ h4) /=. exact (IH _ _ _ _ h5).
Qed.

Lemma mvp_args_capb_n10_of_n9 caps k cmd :
  mvp_args_capb_n9 ue D kn target md mt caps k cmd -> mvp_args_capb_n10 ue D kn target md mt caps k cmd.
Proof.
  rw /mvp_args_capb_n9 /mvp_args_r11_capb_n9 /mvp_dargs_capb_n9 /mvp_args_capb_n10 /mvp_args_r11_capb_n10 /mvp_dargs_capb_n10.
  move=> /orP [/andP [h1 h2]|/andP [h1 h2]].
  - apply/orP; left. rw h2 andbT. move: h1.
    generalize k.2 (List.rev cmd.(ind_params)). induction l as [|a l IH]; intros [|p ps]; cbn; try done.
    move=> /andP [ha hl]. rw (mvp_arg_capb_n10_of_n9 _ _ _ _ ha). exact (IH _ hl).
  - apply/orP; right. rw h2 andbT. exact (mvp_dargs_go_n10_of_n9 _ _ _ _ _ _ h1).
Qed.

(** The union measured by runs 109/110 equals n10 alone. *)
Lemma mvp_arg_capb_n9_or_n10 caps ui a p :
  mvp_arg_capb_n9 ue D kn target md mt caps ui a p || mvp_arg_capb_n10 ue D kn target md mt caps ui a p =
  mvp_arg_capb_n10 ue D kn target md mt caps ui a p.
Proof.
  destruct (mvp_arg_capb_n9 _ _ _ _ _ _ _ _ _ _) eqn:h => //=. by rw (mvp_arg_capb_n10_of_n9 _ _ _ _ h).
Qed.
End Cover.

(* ---- run 211: merged from NestedMvpArgCoverN11.v ---- *)
(** * Run 111: coverage of the n10 argument check by the n11 one

    Every success of [mvp_infer_cvs] (NestedMvpInferS.v) is one of
    [mvp_infer_cva] (NestedMvpInferA.v) with the same answer, for the same
    conversion oracle ([mvp_infer_cva_of_cvs], [mvp_check_cvia_of_cvis]): the
    two functions differ only at [tUpA], where [mvp_infer_cva] accepts a
    disjunction whose first disjunct is the [mvp_infer_cvs] test.  Hence
    [mvp_arg_capb_n10] ⊆ [mvp_arg_capb_n11] ([mvp_arg_capb_n11_of_n10],
    [mvp_dargs_go_n11_of_n10], [mvp_args_capb_n11_of_n10]) and, with
    NestedMvpArgCoverN10.v, n9 ⊆ n11 ([mvp_arg_capb_n11_of_n9]).  Not wired. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpConv NestedMvpConvZ NestedMvpInferS NestedMvpInferA NestedMvpConvTmpl NestedMvpArgSOpen NestedMvpArgSOpenZ7 NestedMvpArgSOpenZ9 NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11.
Import MetaRocq.SetModel.Nested.NestedMvpConvZ.NestedMvpConvZT.
Set Default Goal Selector "!".

Section OfS.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (cv : context -> Sort.t -> term -> term -> bool).

Lemma mvp_infer_cva_of_cvs t : forall Γ T,
  mvp_infer_cvs lk oki cv Γ t = Some T -> mvp_infer_cva lk oki cv Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv Γ t1) as [T1|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv _ t2) as [T2|] eqn:e2;
      [|destruct T1 as [| | | |? | | | | | | | | | | | | | | | ]; discriminate].
    by rw (IHt2 _ _ e2).
  - destruct (_ && _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvs lk oki cv _ t3) as [Tb|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    apply mvp_if_mono. move=> /andP [-> ->]. reflexivity.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv Γ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvs lk oki cv Γ t1) as [Tb|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv _ t4) as [TA|] eqn:e4; [|discriminate]. rw (IHt4 _ _ e4).
    destruct (mvp_infer_cvs lk oki cv _ t3) as [Tt|] eqn:e3;
      [|destruct TA as [| | | |? | | | | | | | | | | | | | | | ]; discriminate].
    rw (IHt3 _ _ e3).
    destruct TA as [| | |sA| | | | | | | | | | | | | | | | ]; try discriminate.
    apply mvp_if_mono. move=> /andP [/andP [-> ->] ->]. reflexivity.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvs lk oki cv Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvs lk oki cv Γ t3) as [Tf|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    destruct (mvp_infer_cvs lk oki cv Γ t4) as [Ta|] eqn:e4; [|discriminate]. rw (IHt4 _ _ e4).
    apply mvp_if_mono. move=> /andP [/andP [-> ->] ->]. reflexivity.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    apply mvp_if_mono. move=> /andP [-> h] /=. move: h.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cvs lk oki cv Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [-> h2]. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    apply mvp_if_mono. move=> /andP [-> h] /=. move: h.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cvs lk oki cv Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [-> h2]. exact (IHX _ h2).
  - destruct (mvp_infer_cvs lk oki cv Γ t) as [TA|] eqn:e1; [|discriminate]. by rw (IHt _ _ e1).
  - destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_cvs lk oki cv Γ t2) eqn:e1; [|discriminate]. rw (IHt2 _ _ e1).
    destruct (mvp_infer_cvs lk oki cv Γ (tProd na sA sB A B)) as [TT|] eqn:e3; [|discriminate]. rw (IHt1 _ _ e3).
    destruct TT; try discriminate. destruct arity_concl; [|discriminate].
    apply mvp_if_mono. move=> /andP [/andP [-> ->] ->]. reflexivity.
Qed.

Lemma mvp_check_cvia_of_cvis Γ s t B : mvp_check_cvis lk oki cv Γ s t B -> mvp_check_cvia lk oki cv Γ s t B.
Proof.
  rw /mvp_check_cvis /mvp_check_cvia.
  destruct (mvp_infer_cvs lk oki cv Γ t) as [T|] eqn:e; [|discriminate].
  by rw (mvp_infer_cva_of_cvs _ _ _ e).
Qed.
End OfS.

Section Cover.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.

Lemma mvp_sopenz11_of_z10 ue D kn target md caps ui a p :
  mvp_sopenz10_arg_mb ue D kn target md caps ui a p -> mvp_sopenz11_arg_mb ue D kn target md caps ui a p.
Proof.
  rw /mvp_sopenz10_arg_mb /mvp_sopenz11_arg_mb. destruct ue as [L|]; [|discriminate].
  move=> /andP [h1 h2]. rw h1 /=. move: h2.
  destruct (mvp_infer_cvs _ _ (mvp_copy_dv5 D) _ _) as [T0|] eqn:hi; [|discriminate].
  rw (mvp_infer_cva_of_cvs _ _ _ _ _ _ hi).
  destruct T0; try discriminate.
  exact (mvp_check_cvia_of_cvis _ _ _ _ _ _ _).
Qed.

Context (ue : option LevelSet.t) (D : global_declarations) (kn target : kername) (md mt : mutual_inductive_body).

Lemma mvp_arg_capb_n11_of_n10 caps ui a p :
  mvp_arg_capb_n10 ue D kn target md mt caps ui a p -> mvp_arg_capb_n11 ue D kn target md mt caps ui a p.
Proof.
  rw /mvp_arg_capb_n10 /mvp_arg_capb_n11 => /orP [->|h] //. by rw (mvp_sopenz11_of_z10 _ _ _ _ _ _ _ _ _ h) orbT.
Qed.

Lemma mvp_arg_capb_n11_of_n9 caps ui a p :
  mvp_arg_capb_n9 ue D kn target md mt caps ui a p -> mvp_arg_capb_n11 ue D kn target md mt caps ui a p.
Proof. move=> h. exact (mvp_arg_capb_n11_of_n10 _ _ _ _ (mvp_arg_capb_n10_of_n9 _ _ _ _ _ _ _ _ _ _ h)). Qed.

Lemma mvp_dargs_go_n11_of_n10 caps ui prev safe args ps :
  mvp_dargs_go_n10 ue D kn target md mt caps ui prev safe args ps -> mvp_dargs_go_n11 ue D kn target md mt caps ui prev safe args ps.
Proof.
  revert ui prev safe ps. induction args as [|a args IH]; intros ui prev safe [|p ps]; cbn; try done.
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  rw h1 h2 h3 (mvp_arg_capb_n11_of_n10 _ _ _ _ h4) /=. exact (IH _ _ _ _ h5).
Qed.

Lemma mvp_args_capb_n11_of_n10 caps k cmd :
  mvp_args_capb_n10 ue D kn target md mt caps k cmd -> mvp_args_capb_n11 ue D kn target md mt caps k cmd.
Proof.
  rw /mvp_args_capb_n10 /mvp_args_r11_capb_n10 /mvp_dargs_capb_n10 /mvp_args_capb_n11 /mvp_args_r11_capb_n11 /mvp_dargs_capb_n11.
  move=> /orP [/andP [h1 h2]|/andP [h1 h2]].
  - apply/orP; left. rw h2 andbT. move: h1.
    generalize k.2 (List.rev cmd.(ind_params)). induction l as [|a l IH]; intros [|p ps]; cbn; try done.
    move=> /andP [ha hl]. rw (mvp_arg_capb_n11_of_n10 _ _ _ _ ha). exact (IH _ hl).
  - apply/orP; right. rw h2 andbT. exact (mvp_dargs_go_n11_of_n10 _ _ _ _ _ _ h1).
Qed.
End Cover.
