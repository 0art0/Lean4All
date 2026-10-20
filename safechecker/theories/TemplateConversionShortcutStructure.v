(* Distributed under the terms of the MIT license. *)
(** Structural components of the total Template shortcut. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateSyntaxEquality
 TemplateConversionPartial TemplateConversionShortcutSoundness TemplateConversionErasureCoherence TemplateConversionTranslation TemplateConversionReduction TemplateConversionSyntactic TemplateConversionSpine.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Definition template_partial_structure (x y : Ast.term) : bool :=
  match x, y with
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m &&& lazy_forallb2 template_partial_shortcut xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' &&& template_partial_shortcut t t' &&& template_partial_shortcut A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut A A' &&& template_partial_shortcut B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut b b' &&& template_partial_shortcut A A' &&& template_partial_shortcut t t'
  | tApp f args, tApp f' args' =>
      template_partial_shortcut f f' &&& lazy_forallb2 template_partial_shortcut args args'
  | tConst c u, tConst c' u' => eqb c c' &&& eqb u u'
  | tInd i u, tInd i' u' => eqb i i' &&& eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' &&& eqb k k' &&& eqb u u'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' &&& lazy_forallb2 template_partial_shortcut p.(pparams) p'.(pparams) &&
      eqb p.(puinst) p'.(puinst) &&& lazy_forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) p.(pcontext) p'.(pcontext) &&
      template_partial_shortcut p.(preturn) p'.(preturn) &&&
      match p.(pinvert), p'.(pinvert) with
      | Some l, Some l' => lazy_forallb2 template_partial_shortcut l l'
      | None, None => true
      | _, _ => false
      end &&& template_partial_shortcut c c' &&
      lazy_forallb2 (fun b b' => lazy_forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) b.(bcontext) b'.(bcontext) &&
        template_partial_shortcut b.(bbody) b'.(bbody)) brs brs'
  | tProj pr c, tProj pr' c' => eqb pr pr' &&& template_partial_shortcut c c'
  | tFix ds n, tFix ds' n'
  | tCoFix ds n, tCoFix ds' n' =>
      eqb n n' &&& lazy_forallb2 (fun d d' =>
        template_partial_shortcut d.(dtype) d'.(dtype) &&& template_partial_shortcut d.(dbody) d'.(dbody) &&
        eqb d.(rarg) d'.(rarg) &&& eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance)) ds ds'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' &&& lazy_forallb2 template_partial_shortcut xs xs' &&
      template_partial_shortcut d d' &&& template_partial_shortcut A A'
  | _, _ => false
  end.

Lemma template_partial_shortcut_structure x y :
 template_partial_shortcut x y =
 if template_partial_probe x y then true else template_partial_structure x y.
Proof.
 unfold template_partial_probe. destruct x; cbn [template_partial_shortcut template_partial_structure];
 fold template_partial_shortcut; destruct (eqb_template_term _ _); reflexivity.
Qed.

Lemma template_partial_structure_accepts x y
 (structural : template_partial_structure x y = true) : template_partial_shortcut x y = true.
Proof. rw template_partial_shortcut_structure. destruct (template_partial_probe x y); assumption || reflexivity. Qed.

Lemma template_partial_shortcut_structural x y
 (probe : template_partial_probe x y = false)
 (accepted : template_partial_shortcut x y = true) : template_partial_structure x y = true.
Proof. now rw template_partial_shortcut_structure probe in accepted. Qed.

Lemma template_partial_structure_mkApps h g xs ys
 (left : Ast.isApp h = false) (right : Ast.isApp g = false)
 (heads : template_partial_shortcut h g = true)
 (args : All2 (fun x y => template_partial_shortcut x y = true) xs ys) :
 template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys) = true.
Proof.
 destruct args; [exact heads|].
 apply template_partial_structure_accepts.
 destruct h; try discriminate left; destruct g; try discriminate right;
 cbn [Ast.mkApps template_partial_structure]; rw heads;
 rw lazy_forallb2_forallb2; apply All2_forallb2; constructor; assumption.
Qed.

Lemma template_nonempty_mkApps f xs (head : Ast.isApp f = false) (args : xs <> []) :
 Ast.mkApps f xs = Ast.tApp f xs.
Proof. destruct xs; [contradiction|]. destruct f; try reflexivity; discriminate head. Qed.

Lemma template_partial_structure_application h g xs ys
 (accepted : template_partial_structure (Ast.tApp h xs) (Ast.tApp g ys) = true) :
 (template_partial_shortcut h g = true) *
 All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 cbn [template_partial_structure] in accepted.
 destruct (template_partial_shortcut h g) eqn:heads; [|discriminate accepted].
 split; [reflexivity|]. rw lazy_forallb2_forallb2 in accepted. now apply forallb2_All2.
Qed.

Lemma template_partial_structure_last f g a b
 (left : template_flat_application f) (right : template_flat_application g)
 (accepted : template_partial_structure (Ast.mkApps f [a]) (Ast.mkApps g [b]) = true) :
 template_partial_shortcut f g = true /\ template_partial_shortcut a b = true.
Proof.
 destruct (template_flat_decomposition f left) as [headL shapeL].
 destruct (template_flat_decomposition g right) as [headR shapeR].
 destruct (AstUtils.decompose_app f) as [h xs] eqn:df.
 destruct (AstUtils.decompose_app g) as [k ys] eqn:dg.
 cbn [fst snd] in headL, headR, shapeL, shapeR.
 rw shapeL shapeR !AstUtils.mkApps_app in accepted.
 rw (template_nonempty_mkApps h (xs ++ [a]) headL ltac:(intro e; apply app_eq_nil in e as [e bad]; discriminate bad))
    (template_nonempty_mkApps k (ys ++ [b]) headR ltac:(intro e; apply app_eq_nil in e as [e bad]; discriminate bad)) in accepted.
 destruct (template_partial_structure_application _ _ _ _ accepted) as [heads arguments].
 assert (lengths : #|xs| = #|ys|).
 { pose proof (All2_length arguments). rw !length_app /= in H. lia. }
 destruct (All2_app_inv _ _ _ _ _ _ _ lengths arguments) as [prefix tail].
 split.
 - rw shapeL shapeR. exact (template_partial_structure_mkApps _ _ _ _ headL headR heads prefix).
 - now depelim tail.
Qed.

Lemma template_partial_global_origin reverse x g
 (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_shortcut g x else template_partial_shortcut x g) = true) :
 template_global_head x = true \/
 exists reduced, template_surface_step x = Some reduced /\ template_global_head reduced = true.
Proof.
 assert (stopped : template_surface_step g = None).
 { destruct g; try discriminate global; reflexivity. }
 destruct reverse; rw template_partial_shortcut_structure in accepted;
 destruct (template_partial_probe _ _) eqn:probe.
 - unfold template_partial_probe in probe. rw stopped in probe.
   destruct (eqb_template_term g x) eqn:same.
   + apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same. subst x. now left.
   + destruct (template_surface_step x) as [reduced|] eqn:reduction; [|discriminate probe].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in probe. subst reduced.
     right. exists g. now split.
 - destruct g; try discriminate global; destruct x;
     cbn [template_partial_structure] in accepted; try discriminate accepted;
     left; reflexivity.
 - unfold template_partial_probe in probe. rw stopped in probe.
   destruct (eqb_template_term x g) eqn:same.
   + apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same. subst x. now left.
   + destruct (template_surface_step x) as [reduced|] eqn:reduction; [|discriminate probe].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in probe. subst reduced.
     right. exists g. now split.
 - destruct g; try discriminate global; destruct x;
     cbn [template_partial_structure] in accepted; try discriminate accepted;
     left; reflexivity.
Qed.

Lemma template_partial_structure_tag x y
 (accepted : template_partial_structure x y = true) :
 template_syntactic_tag x = template_syntactic_tag y.
Proof. destruct x, y; cbn [template_partial_structure] in accepted; try discriminate accepted; reflexivity. Qed.

Lemma template_nonempty_mkApps_tag f xs (nonempty : xs <> []) :
 template_syntactic_tag (Ast.mkApps f xs) = 8.
Proof. destruct xs; [contradiction|]. destruct f; reflexivity. Qed.
