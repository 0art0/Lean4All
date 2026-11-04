(* Distributed under the terms of the MIT license. *)
(** Separate computation within fields from repeated container opening.
    An opening frontier consists of any finite sequence of non-opening calls
    followed by one opening. The accessibility split is an equivalence for the
    existing inspection relation; it neither strengthens its obligations nor
    claims universal termination of well-typed inputs. Computation accessibility
    follows from the existing source-normalization results. The opening measure
    is the boundary bound each request carries: the checker opens a container
    only below the bound of the enclosing opening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityReduction TemplateNestedPositivityAbstractionTotal
 TemplateNestedPositivityTotal TemplateNestedPositivityExhaustiveTotal
 TemplateNestedPositivityExhaustive PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality Relations Operators_Properties
 Wellfounded.Inclusion Wellfounded.Inverse_Image Wellfounded.Transitive_Closure.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_inspection_term q : Ast.term :=
 match q with
 | nt_argument _ _ _ _ t | nt_constructor _ _ _ _ _ _ _ t => t
 | _ => Ast.tRel 0 end.
Definition nested_opens_container child parent : bool :=
 match parent,child with
 | nt_argument _ _ _ _ _,nt_constructor _ _ _ _ _ _ _ _ => true
 | _,_ => false end.
Definition nested_computation_descent declarations kn child parent : Prop :=
 nested_inspection_descent declarations kn child parent /\
 nested_opens_container child parent=false.
Definition nested_container_descent declarations kn child parent : Prop :=
 nested_inspection_descent declarations kn child parent /\
 nested_opens_container child parent=true.
Definition nested_opening_frontier declarations kn child parent : Prop :=
 exists boundary,
 clos_refl_trans _ (nested_computation_descent declarations kn) boundary parent /\
 nested_container_descent declarations kn child boundary.
Definition nested_opening_local_normalization declarations kn root : Prop :=
 forall node,clos_refl_trans _ (nested_opening_frontier declarations kn) node root ->
 Acc(nested_computation_descent declarations kn)node.

Lemma nested_computation_source_descent declarations kn child parent :
 nested_computation_descent declarations kn child parent ->
 nested_abstraction_descent declarations (nested_inspection_term child)(nested_inspection_term parent).
Proof.
 intros[edge local]. destruct edge;cbn[nested_opens_container]in local;try discriminate;
 cbn[nested_inspection_term].
 - apply nad_product_body.
 - apply nad_reduction. reflexivity.
 - apply nad_reduction. apply nested_template_reduct_selected; first [eassumption|eapply nested_inspection_reduct_selected; eassumption].
 - apply nad_product_domain.
 - apply nad_product_body.
 - apply nad_reduction. reflexivity.
 - apply nad_reduction. apply nested_template_reduct_selected; first [eassumption|eapply nested_inspection_reduct_selected; eassumption].
Qed.
Lemma nested_source_computation_accessible declarations kn q :
 Acc(nested_abstraction_descent declarations)(nested_inspection_term q) ->
 Acc(nested_computation_descent declarations kn)q.
Proof.
 intro normal. remember(nested_inspection_term q)as source eqn:erased.
 revert q erased. induction normal as[source children ih]. intros q erased. subst source.
 constructor. intros child edge. eapply ih;[now apply nested_computation_source_descent in edge|reflexivity].
Qed.
Lemma nested_path_inclusion {A}(R S:A->A->Prop)
 (included:forall x y,R x y->S x y) x y :
 clos_refl_trans A R x y -> clos_refl_trans A S x y.
Proof. intro path. induction path;[apply rt_step;now apply included|apply rt_refl|eapply rt_trans;eassumption]. Qed.
Lemma nested_path_accessible {A}(R:A->A->Prop) x y :
 clos_refl_trans A R x y -> Acc R y -> Acc R x.
Proof.
 intro path. induction path;intro normal.
 - eapply Acc_inv; eassumption.
 - exact normal.
 - now apply IHpath1,IHpath2.
Qed.
Lemma nested_frontier_inspection_path declarations kn child parent :
 nested_opening_frontier declarations kn child parent ->
 clos_trans _ (nested_inspection_descent declarations kn)child parent.
Proof.
 intros[boundary[path[opened opening]]].
 assert(first:clos_trans _ (nested_inspection_descent declarations kn)child boundary)
   by(now apply t_step).
 clear opening opened. induction path.
 - eapply t_trans;[exact first|apply t_step;exact(proj1 H)].
 - exact first.
 - apply IHpath2,IHpath1;exact first.
Qed.

Lemma nested_computation_inspection_accessible declarations kn root
 (normal:Acc(nested_computation_descent declarations kn)root)
 (opened:forall child,nested_opening_frontier declarations kn child root ->
   Acc(nested_inspection_descent declarations kn)child):
 Acc(nested_inspection_descent declarations kn)root.
Proof.
 assert(finish:forall node,Acc(nested_computation_descent declarations kn)node ->
   clos_refl_trans _ (nested_computation_descent declarations kn)node root ->
   Acc(nested_inspection_descent declarations kn)node).
 { intros node accessible. induction accessible as[node smaller inner]. intro path.
   constructor. intros child edge. destruct(nested_opens_container child node)eqn:opening.
   - apply opened. exists node. split;[exact path|now split].
   - apply(inner child(conj edge opening)). eapply rt_trans;[|exact path].
     apply rt_step. now split. }
 apply finish;[exact normal|apply rt_refl].
Qed.

Theorem nested_inspection_accessibility_split declarations kn root :
 Acc(nested_inspection_descent declarations kn)root <->
 Acc(nested_opening_frontier declarations kn)root /\
 nested_opening_local_normalization declarations kn root.
Proof.
 split.
 - intro accessible. split.
   + eapply Acc_incl;[intros child parent;apply nested_frontier_inspection_path|].
     now apply Acc_clos_trans.
   + intros node path. eapply Acc_incl;[intros child parent edge;exact(proj1 edge)|].
     eapply nested_path_accessible;[|exact accessible].
     clear accessible. induction path.
     * pose proof(nested_frontier_inspection_path _ _ _ _ H)as steps.
       now apply clos_t_clos_rt.
     * apply rt_refl.
     * eapply rt_trans;eassumption.
 - intros[openings normal]. revert normal.
   induction openings as[root children outer]. intro normal.
   apply nested_computation_inspection_accessible.
   + apply normal,rt_refl.
   + intros child frontier. apply(outer child frontier).
     intros descendant reachable. apply normal.
     eapply rt_trans;[exact reachable|now apply rt_step].
Qed.

Theorem nested_inspection_opening_measure {A} declarations kn root
 (order:A->A->Prop)(wellfounded:well_founded order)(measure:nested_template_request->A)
 (decreases:forall child parent,nested_opening_frontier declarations kn child parent ->
   order(measure child)(measure parent))
 (normal:nested_opening_local_normalization declarations kn root):
 Acc(nested_inspection_descent declarations kn)root.
Proof.
 apply(proj2(nested_inspection_accessibility_split declarations kn root)). split;[|exact normal].
 clear normal. pose proof(wellfounded(measure root))as accessible.
 remember(measure root)as value eqn:measured. revert root measured.
 induction accessible as[value children ih]. intros root measured. subst value.
 constructor. intros child edge. eapply ih;[exact(decreases _ _ edge)|reflexivity].
Qed.

Corollary nested_inspection_opening_rank declarations kn root (rank:nested_template_request->nat)
 (decreases:forall child parent,nested_opening_frontier declarations kn child parent -> rank child<rank parent)
 (normal:nested_opening_local_normalization declarations kn root):
 Acc(nested_inspection_descent declarations kn)root.
Proof.
 eapply nested_inspection_opening_measure;[exact lt_wf|exact decreases|exact normal].
Qed.
Corollary nested_exhaustive_opening_terminates declarations kn instance arities q
 (sources:nested_sources_accessible declarations kn)
 (openings:Acc(nested_opening_frontier declarations kn)q)
 (normal:nested_opening_local_normalization declarations kn q)
 (inspected:nested_inspection_request q):
 exists result,graph(nested_exhaustive_body declarations kn instance arities)q result.
Proof.
 eapply nested_exhaustive_inspection_total;[exact sources| |exact inspected].
 apply(proj2(nested_inspection_accessibility_split declarations kn q)). now split.
Qed.

Definition nested_block_opening_conditions declarations kn (rawmd:Ast.Env.mutual_inductive_body):Type:=
 Alli(fun i body=>All(fun cd=>
   let root:=nt_constructor [] None [] 0 (mkInd kn i) (nested_template_instance rawmd) false
     (TemplateIndCheck.name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0
       (nested_template_instance rawmd) cd.(Ast.Env.cstr_type)) in
   Acc(nested_opening_frontier declarations kn)root /\
   nested_opening_local_normalization declarations kn root)body.(Ast.Env.ind_ctors))
   0 rawmd.(Ast.Env.ind_bodies).
Lemma nested_opening_block_accessible declarations kn rawmd:
 nested_block_opening_conditions declarations kn rawmd -> nested_block_accessible declarations kn rawmd.
Proof.
 intro conditions. eapply Alli_impl;[exact conditions|]. intros i body fields.
 eapply All_impl;[exact fields|]. intros cd ready.
 now apply(proj2(nested_inspection_accessibility_split declarations kn _)).
Qed.
Lemma nested_accessible_block_openings declarations kn rawmd:
 nested_block_accessible declarations kn rawmd -> nested_block_opening_conditions declarations kn rawmd.
Proof.
 intro conditions. eapply Alli_impl;[exact conditions|]. intros i body fields.
 eapply All_impl;[exact fields|]. intros cd ready.
 now apply(proj1(nested_inspection_accessibility_split declarations kn _)).
Qed.

(** The bound a request carries; requests outside inspection carry none. *)
Definition nested_request_bound q : nested_bound :=
 match q with
 | nt_argument _ bound _ _ _ | nt_constructor _ bound _ _ _ _ _ _ => bound
 | _ => None end.

Lemma nested_computation_bound declarations kn child parent :
 nested_computation_descent declarations kn child parent ->
 nested_request_bound child=nested_request_bound parent.
Proof. intros[edge opening]. revert opening. destruct edge;cbn;trivial;discriminate. Qed.

Lemma nested_container_bound declarations kn child parent :
 nested_container_descent declarations kn child parent ->
 nested_bound_lt(nested_request_bound child)(nested_request_bound parent).
Proof.
 intros[edge opening]. revert opening. destruct edge;cbn;try discriminate.
 intros _. now apply nested_bound_admits_lt.
Qed.

Lemma nested_frontier_bound declarations kn child parent :
 nested_opening_frontier declarations kn child parent ->
 nested_bound_lt(nested_request_bound child)(nested_request_bound parent).
Proof.
 intros[boundary[path opening]].
 assert(same:nested_request_bound boundary=nested_request_bound parent).
 { clear opening. induction path as[x y step| |x y z _ first _ second].
   - exact(nested_computation_bound _ _ _ _ step).
   - reflexivity.
   - now rw first. }
 rw -same. exact(nested_container_bound _ _ _ _ opening).
Qed.

(** Repeated openings terminate for every request. *)
Theorem nested_opening_frontier_wf declarations kn :
 well_founded(nested_opening_frontier declarations kn).
Proof.
 eapply wf_incl;[|exact(wf_inverse_image _ _ _ nested_request_bound nested_bound_lt_wf)].
 intros child parent frontier. exact(nested_frontier_bound _ _ _ _ frontier).
Qed.
