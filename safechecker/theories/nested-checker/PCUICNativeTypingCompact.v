(** Equality-preserving representation cleanup for native positivity witnesses.
    Substitution can rebuild universe invariant-proof histories after initial
    annotation. Drop those histories before normalizing intermediate syntax,
    and transport certificates back to their original terms and contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
Fixpoint native_compact_term (c : term) : term :=
  match c with
  | tRel _ | tVar _ | tNat _ _ => c
  | tEvar ev args => tEvar ev (List.map (native_compact_term) args)
  | tSort s => tSort (native_compact_sort s)
  | tConst c u' => tConst c (native_compact_instance u')
  | tInd i u' args =>
      tInd i (native_compact_instance u') (List.map (native_compact_term) args)
  | tConstruct ind k u' args =>
      tConstruct ind k (native_compact_instance u')
        (List.map (native_compact_term) args)
  | tLambda na sA sB T C M =>
      tLambda na (native_compact_sort sA) (native_compact_sort sB)
        (native_compact_term T) (native_compact_term C)
        (native_compact_term M)
  | tApp na sA sB A B f v =>
      tApp na (native_compact_sort sA) (native_compact_sort sB)
        (native_compact_term A) (native_compact_term B)
        (native_compact_term f) (native_compact_term v)
  | tProd na sA sB A B =>
      tProd na (native_compact_sort sA) (native_compact_sort sB)
        (native_compact_term A) (native_compact_term B)
  | tLetIn na sB b ty b' T =>
      tLetIn na (native_compact_sort sB)
        (native_compact_term b) (native_compact_term ty)
        (native_compact_term b') (native_compact_term T)
  | tCase ind p c brs =>
    let p' := map_predicate (native_compact_instance) (native_compact_sort)
                (native_compact_term) (native_compact_term) id p in
    let brs' := List.map (map_branch (native_compact_term) id) brs in
    tCase ind p' (native_compact_term c) brs'
  | tUp s s' A => tUp (native_compact_sort s) (native_compact_sort s') (native_compact_term A)
  | tStr n p e => tStr {| sn_string := n.(sn_string); sn_char := n.(sn_char); sn_list := n.(sn_list);
      sn_list_univ := native_compact_instance n.(sn_list_univ); sn_nat := n.(sn_nat);
      sn_of_list := n.(sn_of_list); sn_of_nat := n.(sn_of_nat) |} p (native_compact_term e)
  | tUpA T s' f => tUpA (native_compact_term T) (native_compact_sort s') (native_compact_term f)
  | tProj p ui pars s c =>
      tProj p (native_compact_instance ui)
        (List.map (native_compact_term) pars)
        (native_compact_sort s) (native_compact_term c)
  (* Compact definition sort annotations as well as types and bodies. *)
  | tFix mfix idx =>
    let mfix' := List.map (map_def_su (native_compact_sort)
                             (native_compact_term) (native_compact_term)) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let mfix' := List.map (map_def_su (native_compact_sort)
                             (native_compact_term) (native_compact_term)) mfix in
    tCoFix mfix' idx
  | tPrim p => tPrim (mapu_prim (native_compact_universe) (native_compact_term) p)
  end.

Lemma native_compact_term_eq t : native_compact_term t = t.
Proof.
 induction t using term_forall_list_ind; cbn;
 try rewrite !native_compact_sort_eq; try rewrite !native_compact_instance_eq;
 try solve [f_equal; auto; solve_all].
 all: try (unfold map_predicate, map_predicate_k, map_branch, map_branch_k,
    map_def_su, map_def, mapu_prim, map_prim, mapu_array_model in *;
    cbn in *; try rewrite !native_compact_sort_eq; f_equal; solve_all).
 - destruct p; cbn in *. rewrite native_compact_instance_eq. f_equal; auto; solve_all.
 - destruct x; cbn in *. rewrite native_compact_sort_eq. f_equal; auto.
 - destruct x; cbn in *. rewrite native_compact_sort_eq. f_equal; auto.
 - destruct p as [tag value]; destruct value; cbn in *; try reflexivity.
   f_equal. f_equal. destruct a; cbn in *; rewrite native_compact_universe_eq.
   f_equal; auto; solve_all.
 - destruct n; cbn in *; rewrite ?native_compact_instance_eq; f_equal; auto.
Qed.
Lemma native_compact_goal (P : term -> Type) t : P (native_compact_term t) -> P t.
Proof. now rewrite native_compact_term_eq. Qed.
Definition native_compact_context (ctx : context) :=
 map (map_decl_su native_compact_sort native_compact_term) ctx.
Lemma native_compact_context_eq ctx : native_compact_context ctx = ctx.
Proof.
 unfold native_compact_context. induction ctx as [|[na body ty s] ctx IH]; cbn; [reflexivity|].
 rewrite IH. f_equal. destruct body; unfold map_decl_su, map_decl; cbn;
 rewrite ?native_compact_term_eq, ?native_compact_sort_eq; reflexivity.
Qed.
Lemma native_compact_context_goal (P : context -> Type) ctx :
 P (native_compact_context ctx) -> P ctx.
Proof. now rewrite native_compact_context_eq. Qed.
Definition checked_native_compact_abstraction owner marker u nrec t parameters :=
 option_map native_compact_term (checked_native_abstraction owner marker u nrec t parameters).
Lemma checked_native_compact_abstraction_sound Σ owner marker u nrec t parameters Γ result :
 checked_native_compact_abstraction owner marker u nrec t parameters = Some result ->
 abstract_nested_constructor Σ owner marker u nrec parameters Γ t result.
Proof.
 unfold checked_native_compact_abstraction.
 destruct (checked_native_abstraction owner marker u nrec t parameters) eqn:checked;
 cbn; try discriminate. intro same. injection same as same. subst result.
 rewrite native_compact_term_eq. now apply checked_native_abstraction_sound.
Qed.
