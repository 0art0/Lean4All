(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNestedPositivity PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Lia Wf_nat.

Fixpoint nested_module_depth p :=
 match p with MPdot p _ => S (nested_module_depth p) | _ => 0 end.
Definition nested_name_depth (kn : kername) := nested_module_depth kn.1.
Definition nested_list_bound {A} (f : A -> nat) xs :=
 fold_right (fun x n => f x + n) 0 xs.

(** A finite syntactic bound, also strictly larger than each child bound. *)
Fixpoint nested_term_bound t := S (
 match t with
 | Ast.tEvar _ args => nested_list_bound nested_term_bound args
 | Ast.tCast t _ A | Ast.tProd _ t A | Ast.tLambda _ t A =>
   nested_term_bound t + nested_term_bound A
 | Ast.tLetIn _ b A t => nested_term_bound b + nested_term_bound A + nested_term_bound t
 | Ast.tApp f args => nested_term_bound f + nested_list_bound nested_term_bound args
 | Ast.tInd i _ | Ast.tConstruct i _ _ => nested_name_depth i.(inductive_mind)
 | Ast.tCase ci p c brs => nested_name_depth ci.(ci_ind).(inductive_mind) +
   nested_list_bound nested_term_bound p.(Ast.pparams) +
   (match p.(Ast.pinvert) with Some indices => nested_list_bound nested_term_bound indices | None => 0 end) +
   nested_term_bound p.(Ast.preturn) +
   nested_term_bound c + nested_list_bound (fun b => nested_term_bound b.(Ast.bbody)) brs
 | Ast.tProj p c => nested_name_depth p.(proj_ind).(inductive_mind) + nested_term_bound c
 | Ast.tFix ds _ | Ast.tCoFix ds _ => nested_list_bound
   (fun d => nested_term_bound d.(TemplateBasicAst.dtype) + nested_term_bound d.(TemplateBasicAst.dbody)) ds
 | Ast.tArray _ arr def ty => nested_list_bound nested_term_bound arr +
   nested_term_bound def + nested_term_bound ty
 | _ => 0 end).

Lemma nested_list_bound_member {A} (f : A -> nat) xs x :
 In x xs -> f x <= nested_list_bound f xs.
Proof. unfold nested_list_bound. induction xs; cbn; intros member; [contradiction|]. destruct member; subst; [lia|]. specialize (IHxs H). lia. Qed.
Lemma nested_deeper_name a b : nested_name_depth b < nested_name_depth a ->
 negb (eqb a b) = true.
Proof. intro deeper. destruct (eqb a b) eqn:same; [apply eqb_eq in same; subst; lia|reflexivity]. Qed.

Lemma nested_term_bound_fresh t : forall name,
 nested_term_bound t < nested_name_depth name -> template_no_ind_occ name t = true.
Proof.
 induction t as [t ih] using (well_founded_induction (well_founded_ltof Ast.term nested_term_bound)).
 intros name bound. destruct t;
 try match goal with p : Ast.predicate Ast.term |- _ => destruct (Ast.pinvert p) eqn:inversion end;
 cbn [nested_term_bound] in bound; cbn [template_no_ind_occ];
 try match goal with h : Ast.pinvert _ = _ |- _ => rewrite h in bound |- *; cbn in bound |- * end;
 try reflexivity;
 repeat match goal with |- _ && _ = true => apply andb_true_iff; split end;
 try reflexivity;
 try (apply nested_deeper_name; lia);
 try (apply ih; unfold ltof; cbn [nested_term_bound];
     try match goal with h : Ast.pinvert _ = _ |- _ => rewrite h end; lia).
 all: apply forallb_forall; intros item member;
   lazymatch type of member with In item ?xs =>
     lazymatch type of bound with context[nested_list_bound ?f xs] =>
       pose proof (nested_list_bound_member f xs item member) as smaller
     end end;
   cbn in smaller;
   repeat match goal with |- _ && _ = true => apply andb_true_iff; split end;
   apply ih; unfold ltof; cbn [nested_term_bound];
     try match goal with h : Ast.pinvert _ = _ |- _ => rewrite h end; lia.
Qed.

Definition nested_fresh_bound (declarations : Ast.Env.global_declarations) kn
 (heads : list nested_template_head) args sources :=
 nested_name_depth kn + nested_list_bound (fun d => nested_name_depth d.1) declarations +
 nested_list_bound (fun h => nested_name_depth h.1.(inductive_mind)) heads +
 nested_list_bound nested_term_bound args + nested_list_bound nested_term_bound sources.

Lemma nested_lookup_deeper declarations candidate :
 nested_list_bound (fun d => nested_name_depth d.1) declarations < nested_name_depth candidate ->
 template_lookup declarations candidate = None.
Proof.
 unfold nested_list_bound. induction declarations as [|[name decl] declarations ih]; cbn [template_lookup]; intro bound;
 [reflexivity|].
 destruct (eqb name candidate) eqn:same.
 - apply eqb_eq in same. subst name. cbn [fold_right fst] in bound. lia.
 - apply ih. cbn [fold_right fst] in bound |- *. lia.
Qed.

Lemma nested_freshb_deeper declarations kn candidate heads args sources :
 nested_fresh_bound declarations kn heads args sources < nested_name_depth candidate ->
 nested_template_freshb declarations kn candidate heads args sources = true.
Proof.
 unfold nested_fresh_bound, nested_template_freshb. intro bound.
 rewrite (nested_lookup_deeper declarations candidate ltac:(lia)). cbn.
 repeat match goal with |- _ && _ = true => apply andb_true_iff; split end.
 - apply nested_deeper_name. lia.
 - apply forallb_forall. intros h member.
   pose proof (nested_list_bound_member (fun h : inductive * Instance.t => nested_name_depth h.1.(inductive_mind)) heads h member) as smaller. cbn beta in smaller.
   apply nested_deeper_name. lia.
 - apply forallb_forall. intros t member.
   pose proof (nested_list_bound_member nested_term_bound args t member).
   apply nested_term_bound_fresh. lia.
 - apply forallb_forall. intros t member.
   pose proof (nested_list_bound_member nested_term_bound sources t member).
   apply nested_term_bound_fresh. lia.
Qed.

Section FreshWorker.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (u : Instance.t) (arities : list nat).
Let worker := nested_template_body declarations kn u arities.
Definition nested_fresh_pre q := match q with nt_fresh _ _ _ _ => True | _ => False end.
Definition nested_fresh_post q : nested_template_response q -> Prop :=
 match q with nt_fresh _ heads args sources => fun result =>
 nested_template_freshb declarations kn result heads args sources = true
 | _ => fun _ => True end.
Lemma nested_fresh_worker_sound : funind worker nested_fresh_pre nested_fresh_post.
Proof.
 intros q pre. destruct q; try contradiction.
 unfold worker, nested_template_body, nested_template_fresh_body. cbn.
 destruct (nested_template_freshb declarations kn candidate heads args sources) eqn:fresh;
 cbn [orec_ind_step nested_fresh_post nested_fresh_pre].
 - exact fresh.
 - split; [exact I|]. intros result good. exact good.
Qed.
Theorem nested_template_fresh_sound candidate heads args sources result :
 graph worker (nt_fresh candidate heads args sources) result ->
 nested_template_freshb declarations kn result heads args sources = true.
Proof.
 intro execution. exact (funind_graph worker nested_fresh_pre nested_fresh_post (nt_fresh candidate heads args sources) result
 nested_fresh_worker_sound I execution).
Qed.

Lemma nested_fresh_returns candidate heads args sources result :
 orec_returns worker (nested_template_fresh_body declarations kn candidate heads args sources) result ->
 graph worker (nt_fresh candidate heads args sources) result.
Proof. intro execution. apply orec_returns_graph. exact execution. Qed.

Theorem nested_template_fresh_total heads args sources candidate :
 exists result, graph worker (nt_fresh candidate heads args sources) result.
Proof.
 remember (nested_fresh_bound declarations kn heads args sources) as bound.
 assert (search : forall distance candidate, bound < nested_name_depth candidate + distance ->
   exists result, graph worker (nt_fresh candidate heads args sources) result).
 { induction distance as [|distance ih]; intros current remaining.
   - exists current. apply nested_fresh_returns. unfold nested_template_fresh_body.
     rewrite nested_freshb_deeper; [constructor|subst bound; lia].
   - destruct (nested_template_freshb declarations kn current heads args sources) eqn:fresh.
     + exists current. apply nested_fresh_returns. unfold nested_template_fresh_body.
       rewrite fresh. constructor.
     + destruct (ih (MPdot current.1 "_nested", current.2) ltac:(cbn [nested_name_depth nested_module_depth fst]; unfold nested_name_depth in remaining; lia))
         as [result execution].
       exists result. apply nested_fresh_returns. unfold nested_template_fresh_body.
       rewrite fresh. eapply returns_call; [exact execution|constructor]. }
 apply (search (S bound) candidate). lia.
Qed.
End FreshWorker.
