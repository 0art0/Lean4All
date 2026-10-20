(* Distributed under the terms of the MIT license. *)
(** Keeping the runtime context's type certificates during binder descent.
    A domain moves from the parent's certificate into the context evidence;
    the total forest still strictly decreases. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder TemplateConversionRank PCUICNormalizationCompleteness.
From Stdlib Require Import ssreflect Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Module C := TypingCertificates.

Section ContextOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

(** Initial context evidence follows from logical normalization. It is
    constructed in the proof and introduces no executable normalizer. *)
Theorem template_context_certificate (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
 Γ (wfΓ : wf_local Σ Γ) : {n : normal_form & C.deep_context Σ [] Γ n}.
Proof.
 induction wfΓ as [|Γ na s A wfΓ ih declaration|Γ na s b A wfΓ ih declaration].
 - exists nfNil. constructor.
 - destruct ih as [nΓ context].
   destruct declaration as [_ [s' [typed [same relevant]]]]. cbn in same. subst s'.
   destruct (certified_type_normalization wfΣ hNorm Γ A s typed) as [nA domain].
   exists (nfCons (nfAssum na.(binder_relevance) s nA) nΓ).
   apply C.dn_context_assum; [exact context|]. now rw app_context_nil_l.
 - destruct ih as [nΓ context].
   destruct declaration as [typed [s' [sorted [same relevant]]]]. cbn in same. subst s'.
   destruct (@C.deep_type_normalization_in cf Σ hNorm Γ b A s typed sorted) as [nA [nb body]].
   exists (nfCons (nfDef na.(binder_relevance) s nA nb) nΓ).
   apply C.dn_context_def; [exact context| |].
   + rw app_context_nil_l. exact (C.deep_normal_boundary Σ _ _ _ _ _ _ body).
   + now rw app_context_nil_l.
Qed.

Definition template_context_entry_statement j (parent : C.certified_derivation Σ j) : Type :=
 match j as j' return C.certified_derivation Σ j' -> Type with
 | C.nj_context Γ Ξ nΞ => fun parent => forall i decl,
     nth_error Ξ i = Some decl ->
     {n : normal_form &
       {entry : C.deep_type Σ (Γ ,,, skipn (S i) Ξ) decl.(decl_type) n decl.(decl_sort) &
         csize entry < csize parent}}
 | _ => fun _ => unit
 end parent.

(** A declaration's own type normalization is retained at its prefix,
    rather than obtained afresh after looking the declaration up. *)
Lemma template_context_entry j (parent : C.certified_derivation Σ j) :
 template_context_entry_statement j parent.
Proof.
 induction parent; cbn [template_context_entry_statement] in *; try exact tt.
 - intros i decl missing. destruct i; discriminate missing.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nA, parent2.
     change (csize parent2 < Datatypes.S (csize parent1 + csize parent2)). lia.
   + destruct (IHparent1 i decl selected) as [n [entry lower]]. exists n, entry.
     change (csize entry < Datatypes.S (csize parent1 + csize parent2)). lia.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nA, parent2.
     change (csize parent2 < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
   + destruct (IHparent1 i decl selected) as [n [entry lower]]. exists n, entry.
     change (csize entry < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
Qed.


Definition template_context_entry_prefix_statement j (parent : C.certified_derivation Σ j) : Type :=
 match j as j' return C.certified_derivation Σ j' -> Type with
 | C.nj_context Γ Ξ nΞ => fun parent => forall i decl,
     nth_error Ξ i = Some decl ->
     {nPrefix : normal_form &
       {prefix : C.deep_context Σ Γ (skipn (S i) Ξ) nPrefix &
       {n : normal_form &
       {entry : C.deep_type Σ (Γ ,,, skipn (S i) Ξ) decl.(decl_type) n decl.(decl_sort) &
         csize prefix + csize entry < csize parent}}}}
 | _ => fun _ => unit
 end parent.

(** The prefix and selected type are disjoint retained parts of the context
    certificate, so lookup can keep the older declarations for nested queries. *)
Lemma template_context_entry_prefix j (parent : C.certified_derivation Σ j) :
 template_context_entry_prefix_statement j parent.
Proof.
 induction parent; cbn [template_context_entry_prefix_statement] in *; try exact tt.
 - intros i decl missing. destruct i; discriminate missing.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nΔ, parent1, nA, parent2.
     change (csize parent1 + csize parent2 < Datatypes.S (csize parent1 + csize parent2)). lia.
   + destruct (IHparent1 i decl selected) as [nPrefix [prefix [n [entry lower]]]].
     exists nPrefix, prefix, n, entry.
     change (csize prefix + csize entry < Datatypes.S (csize parent1 + csize parent2)). lia.
 - intros [|i] decl selected.
   + cbn in selected. injection selected as <-. exists nΔ, parent1, nA, parent2.
     change (csize parent1 + csize parent2 < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
   + destruct (IHparent1 i decl selected) as [nPrefix [prefix [n [entry lower]]]].
     exists nPrefix, prefix, n, entry.
     change (csize prefix + csize entry < Datatypes.S (csize parent1 + csize parent2 + csize parent3)). lia.
Qed.

Lemma template_context_entry_head Γ Ξ nΞ (context : C.deep_context Σ Γ Ξ nΞ)
 i decl (selected : nth_error Ξ i = Some decl) :
 {head : template_head_task (Σ := Σ) (Γ ,,, skipn (S i) Ξ) decl.(decl_type) &
   template_head_task_size head < csize context}.
Proof.
 destruct (template_context_entry _ context i decl selected) as [n [entry lower]].
 destruct (template_retained_type_head _ entry) as [head smaller].
 exists head. lia.
Qed.

Lemma template_context_product_descent Γ Ξ nΞ Δ
 na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ Γ Ξ nΞ)
 (left_typed : typing Σ (Γ ,,, Ξ) (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ (Γ ,,, Ξ) A nA sa)
 (left_body : C.deep_type Σ (Γ ,,, Ξ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd) rest :
 comparison_forest_lt
   ([pack_comparison_certificate (C.dn_context_assum Σ Γ Ξ na sa A nΞ nA context left_domain);
     pack_comparison_certificate left_body; pack_comparison_certificate right_body] ++ rest)
   ([pack_comparison_certificate context;
     pack_comparison_certificate (C.dn_type_prod Σ (Γ ,,, Ξ) na sa sb A B S nA nB
       left_typed left_sort left_domain left_body);
     pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
       right_typed right_sort right_domain right_body)] ++ rest).
Proof.
 unfold comparison_forest_lt. rw !comparison_forest_size_app.
 change (Datatypes.S (csize context + csize left_domain) + (csize left_body + (csize right_body + 0)) +
     comparison_forest_size rest <
   csize context + (Datatypes.S (csize left_domain + csize left_body) +
     (Datatypes.S (csize right_domain + csize right_body) + 0)) + comparison_forest_size rest).
 lia.
Qed.

Lemma template_context_function_descent Γ Ξ nΞ Δ
 na sa sb f A B S nA nB nf nb sc sd g D E T nD nE ng
 (context : C.deep_context Σ Γ Ξ nΞ)
 (left_typed : typing Σ (Γ ,,, Ξ) f (tProd na sa sb A B))
 (left_sorted : typing Σ (Γ ,,, Ξ) (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ (Γ ,,, Ξ) A nA sa)
 (left_codomain : C.deep_type Σ (Γ ,,, Ξ ,, vass na sa A) B nB sb)
 (left_body : C.deep_normal Σ (Γ ,,, Ξ ,, vass na sa A)
   (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) nf B nB sb)
 (right_typed : typing Σ Δ g (tProd nb sc sd D E))
 (right_sorted : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_codomain : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd)
 (right_body : C.deep_normal Σ (Δ ,, vass nb sc D)
   (tApp nb sc sd (lift0 1 D) (lift 1 1 E) (lift0 1 g) (tRel 0)) ng E nE sd) rest :
 comparison_forest_lt
   ([pack_comparison_certificate (C.dn_context_assum Σ Γ Ξ na sa A nΞ nA context left_domain);
     pack_comparison_certificate left_body; pack_comparison_certificate right_body] ++ rest)
   ([pack_comparison_certificate context;
     pack_comparison_certificate (C.dn_normal_fun Σ (Γ ,,, Ξ) na sa sb f A B S nA nB nf
       left_typed left_sorted left_sort left_domain left_codomain left_body);
     pack_comparison_certificate (C.dn_normal_fun Σ Δ nb sc sd g D E T nD nE ng
       right_typed right_sorted right_sort right_domain right_codomain right_body)] ++ rest).
Proof.
 unfold comparison_forest_lt. rw !comparison_forest_size_app.
 change (Datatypes.S (csize context + csize left_domain) + (csize left_body + (csize right_body + 0)) +
     comparison_forest_size rest <
   csize context + (Datatypes.S (csize left_domain + csize left_codomain + csize left_body) +
     (Datatypes.S (csize right_domain + csize right_codomain + csize right_body) + 0)) + comparison_forest_size rest).
 lia.
Qed.
End ContextOrder.
