(* Distributed under the terms of the MIT license. *)
(** * Explicit universe lifts: design (2026-11-02)

    NOT part of [_RocqProject.in] and NOT meant to compile against the real
    files.  Each block below is the text that would be added to the file named
    in its header; [...] stands for the existing constructors.  Rationale and
    the restated metatheory are in TO_REVIEW.md, section 1.12.

    Reference: A. Assaf, "A calculus of constructions with explicit
    subtyping", TYPES 2014.  Codes are lifted explicitly ([tUp]); the
    decoding of a lifted code is the decoding of the code (Tarski coherence
    [El (lift A) = El A], Palmgren and Martin-Löf; Sterling, Kovács).  In our
    Russell-style syntax [El] is "a type in the position of [T] in [t : T]",
    so coherence becomes two typing rules that move a TERM between [A] and
    [tUp s s' A] without changing it.

    Naming.  [lift], [lift0], [lift_typing] (de Bruijn lifting, judgement
    lifting) and [cumul_quot_lift] (Lean's [Quot.lift]) are all taken, so the
    term former is [tUp], its normal form [nfUp], and the coherence rules are
    [type_Raise] / [type_Lower]. *)

(* ========================================================================= *)
(** ** 1. Syntax: [PCUICAst.v], after [tSort] (line 276)                      *)
(* ========================================================================= *)

(*
| tUp (s s' : sort) (A : term)
  (* [tUp s s' A] is the code [A : tSort s] seen as a code of [tSort s'],
     for [leq_sort s s'].  Both sorts are on the node: the conclusion's type
     [tSort s'] and the premise's [tSort s] are then functions of the node, as
     the fully annotated discipline asks.  It binds nothing. *)

   Structural functions (one line each, mechanical):
     lift n k (tUp s s' A)          = tUp s s' (lift n k A)
     subst s k (tUp s0 s1 A)        = tUp s0 s1 (subst s k A)
     rename f / inst σ              likewise
     subst_instance u (tUp s s' A)  = tUp (subst_instance_sort u s)
                                          (subst_instance_sort u s')
                                          (subst_instance u A)
     closedu k (tUp s s' A)         = closedu_sort k s && closedu_sort k s'
                                        && closedu k A
     on_universes fu fc (tUp s s' A) = fu s && fu s' && on_universes fu fc A
     closedn / on_free_vars / noccur_between / size / nl / eqb_term:
                                    recurse into [A], sorts by [eqb].
*)

(* ========================================================================= *)
(** ** 2. Typing: [PCUICTyping.v], three new constructors                   *)
(* ========================================================================= *)

(*
(* Formation.  [leq_sort] is the order of [Universes.v]: it relates SProp to
   SProp, Prop to Prop and Type to Type only, so a lift never changes a
   type's relevance.  Prop <= Type (Rocq's [Prop <= Set]) is NOT included:
   see open question (d) in TO_REVIEW 1.12. *)
| type_Up : forall Σ Γ A s s',
    Σ ;;; Γ |- A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ |- tUp s s' A : tSort s'

(* Tarski coherence [El (tUp s s' A) = El A], as two rules.  The term is
   unchanged; only the type it is read at moves.  The premise [A : tSort s]
   pins [A] to the node's lower sort, so [tUp s s' A] is well formed by
   [type_Up] once [leq_sort s s'] is known; [type_Raise] asks for it, and
   [type_Lower] gets it from the typing of [tUp s s' A], which the typing
   boundary supplies. *)
| type_Raise : forall Σ Γ t A s s',
    Σ ;;; Γ |- t : A ->
    Σ ;;; Γ |- A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ |- t : tUp s s' A

| type_Lower : forall Σ Γ t A s s',
    Σ ;;; Γ |- t : tUp s s' A ->
    Σ ;;; Γ |- A : tSort s ->
    Σ ;;; Γ |- t : A

(* [type_Cumul] is UNCHANGED: it still compares by typed conversion at one
   sort.  "Types equal up to lifts" is the closure of [type_Cumul],
   [type_Raise] and [type_Lower], i.e. the extended [Chain] below.  No
   erasure function and no new comparison relation enter the typing rules. *)
*)

(* ========================================================================= *)
(** ** 3. Typed conversion: [PCUICCumulativitySpec.v]                        *)
(* ========================================================================= *)

(*
(* Mirrors of the two coherence rules, next to [cumul_Cumul] (line 818).
   They are what lets [conversion_retype] follow a uniqueness chain that
   contains a lift step, exactly as [cumul_Cumul] lets it follow a
   conversion step. *)
| cumul_Raise : forall t u A s s',
    Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> leq_sort Σ s s' ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : tUp s s' A

| cumul_Lower : forall t u A s s',
    Σ ;;; Γ ⊢ t ≤s[pb] u : tUp s s' A ->
    typing Σ Γ A (tSort s) ->
    Σ ;;; Γ ⊢ t ≤s[pb] u : A

(* Congruence, with the sorts compared as duplicated data (as [cumul_Prod]).
   [leq_sort] of the right node is carried rather than derived through a
   valuation argument, as [cumul_Const] carries [consistent_instance_ext]. *)
| cumul_Up : forall A A' s s' t t',
    wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
    compare_sort Σ Conv s t -> compare_sort Σ Conv s' t' ->
    leq_sort Σ s s' -> leq_sort Σ t t' ->
    Σ ;;; Γ ⊢ A ≤s[Conv] A' : tSort s ->
    Σ ;;; Γ ⊢ tUp s s' A ≤s[pb] tUp t t' A' : tSort s'

(* Computation.  Each rule relates two codes of [tSort s']. *)

(* A lift between equal sorts is the identity.  The right side is typed at
   [tSort s'] by [type_Cumul] along [cumul_Sort]. *)
| cumul_up_refl : forall A s s',
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> compare_sort Σ Conv s s' ->
    Σ ;;; Γ ⊢ tUp s s' A ≤s[pb] A : tSort s'

(* Lifts compose. *)
| cumul_up_up : forall A s s' s'',
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> wf_sort Σ s'' ->
    leq_sort Σ s s' -> leq_sort Σ s' s'' ->
    Σ ;;; Γ ⊢ tUp s' s'' (tUp s s' A) ≤s[pb] tUp s s'' A : tSort s''

(* A lift goes into the CODOMAIN of a product only; the domain and its sort
   stay (Assaf's rule, and the Template checker's product cumulativity:
   domain Conv, codomain Cumul).  The codomain annotation becomes [s'].
   Lemma [sort_of_product_up] (to prove, by cases on [sort_of_product_]):
     leq_sort φ (sort_of_product sA sB) s' ->
       leq_sort φ sB s' /\ eq_sort φ (sort_of_product sA s') s'
   types the right side at [tSort s'] (type_Prod, then type_Cumul along
   cumul_Sort).  The Prop/SProp codomain case is covered: [leq_sort] then
   forces [s'] propositional, and the inner lift is an identity. *)
| cumul_up_Prod : forall na A B sA sB s',
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    wf_sort Σ s' ->
    leq_sort Σ (Sort.sort_of_product sA sB) s' ->
    Σ ;;; Γ ⊢ tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B)
        ≤s[pb] tProd na sA s' A (tUp sB s' B) : tSort s'

(* NO rule for [tUp (Sort.super k) s' (tSort k)].  The ruling's
   [lift (tSort k) ⇝ tSort k] is not statable as typed conversion in
   Russell style: its right side would have to be typed [tSort k : tSort s']
   with [s'] above [Sort.super k], which is sort cumulativity, the thing this
   design avoids.  The two codes ARE identified where it matters: both
   decode to the same type, [t : tSort k] iff [t : tUp _ s' (tSort k)] by
   [type_Raise] / [type_Lower].  So a lifted sort is a stuck canonical code,
   like a lifted inductive.  (Open question (c).)

   NO rule for [tUp _ _ (tInd ...)]: stuck, canonical.  For template
   polymorphism or cumulative inductives with Irrelevant variance positions
   one could add [tUp s s' (tInd i u args) ≡ tInd i u' args] for the
   instance [u'] that raises the irrelevant levels; deferred (open (b)).
   Lean has neither, and the Rocq quoter can always keep the lift. *)

   [cumulSpec0_ind_all] (and its two siblings at lines ~2074, ~2636) gains
   six hypotheses.
*)

(* ========================================================================= *)
(** ** 4. Uniqueness chain: [PCUICConversionChain.v], line 13                *)
(* ========================================================================= *)

(*
(* A chain step is now a conversion at some sort, or a lift step in either
   direction.  [cstep] is unchanged; the chain gets two constructors. *)
Inductive Chain Σ Γ : term -> term -> Type :=
| chain_nil X : Chain Σ Γ X X
| chain_cons X Y Z : cstep Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z
| chain_raise X s s' Z :
    typing Σ Γ X (tSort s) -> wf_sort Σ s' -> leq_sort Σ s s' ->
    Chain Σ Γ (tUp s s' X) Z -> Chain Σ Γ X Z
| chain_lower X s s' Z :
    typing Σ Γ X (tSort s) ->
    Chain Σ Γ X Z -> Chain Σ Γ (tUp s s' X) Z.

   [typing_head_chain] (PCUICAnnotatedTypingUnique.v:101) gets two more
   trailing-rule cases, [typing_unique] (line 117) is unchanged in statement
   and proof: unicity holds up to [Chain], which now means "convertible up to
   lift insertion".  [head_type] gets [head_Up s s' A : head_type Σ Γ
   (tUp s s' A) (tSort s')].  [conversion_along_cumul_path] uses
   [cumul_Raise] / [cumul_Lower] at the new steps.
*)

(* ========================================================================= *)
(** ** 5. Normal forms: [Conversion/PCUICNormalForms.v]                     *)
(* ========================================================================= *)

(*
| nfUp (s s' : sort) (code : normal_form)
  (* only on a stuck code: a whne, an [nfInd], or an [nfSort]; never with
     [eq_sort s s'], never nested, never on an [nfProd] *)

In [normal_form_eqb] (line 78), strict structural comparison:
  | nfUp s s' a, nfUp t t' b =>
      normal_sort_eqb phi s t && normal_sort_eqb phi s' t' && normal_form_eqb phi a b

New: comparison of TYPE forms up to lifts, the decision procedure for
[Chain] on normal types.  It erases lifts in the positive positions that
[cumul_up_Prod] reaches (top level and product codomains, recursively), and
there it ignores the codomain sort except for its relevance class, which a
lift cannot change.  Domains, inductive arguments and every term position
are compared strictly.

Fixpoint normal_type_el_eqb (phi : UnivConstraintSet.t) (x y : normal_form) : bool :=
  match x, y with
  | nfUp _ _ a, _ => normal_type_el_eqb phi a y
  | _, nfUp _ _ b => normal_type_el_eqb phi x b
  | nfProd r sa sb a b, nfProd r' sa' sb' a' b' =>
      eqb r r' && normal_sort_eqb phi sa sa'
        && eqb (Sort.relevance_of sb) (Sort.relevance_of sb')  (* by cases *)
        && normal_form_eqb phi a a'
        && normal_type_el_eqb phi b b'
  | _, _ => normal_form_eqb phi x y
  end.
(The two first branches need a measure or an explicit [strip_up] first;
 written this way for readability.)
*)

(* ========================================================================= *)
(** ** 6. Normal derivations: [Conversion/PCUICDeepNormal.v]                 *)
(*        and the certified twin [PCUICNormalCertificate.v]                  *)
(* ========================================================================= *)

(*
(* weak-head steps, next to [dn_beta] *)
| dn_up_refl Γ s s' A :
    normal_sort_eqb Σ s s' = true ->
    normal_derivation (nj_step Γ (tUp s s' A) A)
| dn_up_up Γ s s' s'' A :
    normal_sort_eqb Σ s' s'' = false ->
    normal_derivation (nj_step Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A))
| dn_up_prod Γ s' na sA sB A B :
    normal_sort_eqb Σ (Sort.sort_of_product sA sB) s' = false ->
    normal_derivation (nj_step Γ (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B))
                                 (tProd na sA s' A (tUp sB s' B)))
(* congruence, next to [dn_step_app] (line 223): reduce the code first *)
| dn_step_up Γ s s' A A' :
    normal_sort_eqb Σ s s' = false ->
    normal_derivation (nj_step Γ A A') ->
    normal_derivation (nj_step Γ (tUp s s' A) (tUp s s' A'))
(* stuck: a lift is an eliminator of codes, so it is neutral on a neutral
   and canonical on a canonical stuck code *)
| dn_whne_up Γ s s' A :
    normal_sort_eqb Σ s s' = false ->
    normal_derivation (nj_whne Γ A) ->
    normal_derivation (nj_whne Γ (tUp s s' A))
| dn_whnf_up_ind Γ s s' i u args :
    normal_sort_eqb Σ s s' = false ->
    normal_derivation (nj_whnf Γ (tUp s s' (tInd i u args)))
| dn_whnf_up_sort Γ s s' k :
    normal_sort_eqb Σ s s' = false ->
    normal_derivation (nj_whnf Γ (tUp s s' (tSort k)))
(* deep type forms, next to [dn_type_sort] (line 328) *)
| dn_type_up Γ s s' A nA S :
    wf_sort Σ s' -> normal_sort_eqb Σ S s' = true ->
    normal_sort_eqb Σ s s' = false ->
    leq_sort Σ s s' ->
    (* [A] is a whne, an inductive or a sort, by the whnf derivation *)
    normal_derivation (nj_type_whnf Γ A nA s) ->
    normal_derivation (nj_type_whnf Γ (tUp s s' A) (nfUp s s' nA) S)
(* and the term-level forms of a code at [tSort S], next to
   [dn_normal_sort]: [dn_normal_up] with the same premises, and
   [dn_neutral_up] for the whne case. *)

(* Where a STORED type is compared with an INFERRED one, the comparison is
   [normal_type_el_eqb], not [normal_form_eqb]:
     [dn_normal_neutral] (line 471):   nA vs nA'
     [dn_spine_cons]     (line 638):   nT vs the annotation's nfProd
     [dn_normal_construct], [dn_normal_cofix]: nI vs nT
   These are exactly the places where the two types are related by [Chain]
   rather than by one conversion.  Term comparisons ([normal_case_guard],
   the algorithmic conversion of two terms at one type) stay strict.  The
   certified derivations change in lockstep. *)
*)

(* ========================================================================= *)
(** ** 7. Injectivity: [Conversion/PCUICNormalInjectivity.v]                 *)
(* ========================================================================= *)

(*
(* [deep_type_ctor_agree] (line 44) gains the canonical stuck lift; a lift
   of a neutral is covered by [dtca_ne], since it is whne. *)
| dtca_Up s s' t t' A A' :
    compare_sort Σ Conv s t -> compare_sort Σ Conv s' t' ->
    ~ eq_sort Σ s s' ->
    sconv Σ Γ A A' s ->
    deep_type_ctor_agree Σ Γ pb (tUp s s' A) (tUp t t' A')
(* Property1's statement is unchanged. Its no-confusion consequences
   (property1_prod_not_ind etc.) gain the lines "a stuck lift is not a
   sort / product / inductive".  Property1 does NOT relate [A] and
   [tUp s s' A]: they live at different sorts and are never compared by
   [cumulSpec0]; that relation is [Chain], decided by [normal_type_el_eqb]. *)
*)

(* ========================================================================= *)
(** ** 8. PCUIC to Template: [template-pcuic/theories/PCUICToTemplate.v:32] *)
(* ========================================================================= *)

(*
  | P.tUp _ _ A => trans A

  Template has no lift.  [trans] of the two sides of every new conversion
  rule are syntactically equal ([cumul_up_Prod]: the annotations are
  dropped), so [trans] still maps conversion to (Template) conversion.  A
  typing [t : tUp s s' A] translates to [trans t : trans A], typed in
  Template at [tSort s'] only by Template's cumulativity.
*)

(* ========================================================================= *)
(** ** 9. Template elaboration: [safechecker/theories/TemplateBidirectional.v] *)
(* ========================================================================= *)

(*
(* Coercion along a Template [Cumul] fact, defined on the whnf's of the
   inferred and expected types.  An element [t : tSort k] is a code at [k]:
     coe (tSort k) (tSort k') t          := tUp k k' t           (leq_sort k k')
     coe (tProd na sA sB A B) (tProd na sA sB' A B') (tLambda ...) :=
         push the coercion into the body                      (no redex)
     coe (tProd na sA sB A B) (tProd na sA sB' A B') f :=
         tLambda na sA sB' A B' (coe B B' (tApp ... (lift0 1 f) (tRel 0)))
                                                               (eta)
     coe A B t := t  when A and B are related by Chain (no element change)
   and [annotate_check] (line 257) gains a sibling [annotate_check_cumul]
   whose output is [coe inferred expected t].  Its readback relation
   [template_adaptation] (line 33) gains [adapt_up] (trans erases tUp) and
   [adapt_eta] (the eta expansion under a coerced function). *)
*)
