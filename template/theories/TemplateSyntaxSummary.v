(* Distributed under the terms of the MIT license. *)
(** Cutoff-independent summaries of the exact substitution-safety predicate.
    The bound concerns de Bruijn indices, not typing or definitional equality. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From Stdlib Require Import Lia Bool ssreflect ssrbool.

Record syntax_summary_info := { summary_bound : nat; summary_canonical : bool }.
Definition summary_empty := {| summary_bound := 0; summary_canonical := true |}.
Definition summary_join a b :=
 {| summary_bound := Nat.max (summary_bound a) (summary_bound b);
    summary_canonical := summary_canonical a && summary_canonical b |}.
Definition summary_under n s :=
 {| summary_bound := summary_bound s - n; summary_canonical := summary_canonical s |}.
Definition summary_check k s := summary_canonical s && Nat.leb (summary_bound s) k.
Definition summary_spine fn (args : list term) s :=
 {| summary_bound := summary_bound s;
    summary_canonical := negb (Ast.isApp fn) &&
      (match args with [] => false | _ => true end) && summary_canonical s |}.

Lemma summary_join_check k a b :
 summary_check k (summary_join a b) = (summary_check k a && summary_check k b).
Proof.
 destruct a as [a ca], b as [b cb]. unfold summary_check, summary_join; cbn.
 apply eq_true_iff_eq. rewrite !andb_true_iff !Nat.leb_le Nat.max_lub_iff. tauto.
Qed.
Lemma summary_under_check k n s :
 summary_check k (summary_under n s) = summary_check (n+k) s.
Proof.
 destruct s as [bound canonical]. unfold summary_check,summary_under; cbn.
 destruct canonical; cbn; [|reflexivity].
 apply eq_true_iff_eq. rewrite !Nat.leb_le. lia.
Qed.
Lemma summary_empty_check k : summary_check k summary_empty = true.
Proof. reflexivity. Qed.
Lemma summary_spine_check k fn args s :
 summary_check k (summary_spine fn args s) =
 (negb (Ast.isApp fn) && (match args with [] => false | _ => true end) && summary_check k s).
Proof. unfold summary_check,summary_spine; cbn. now rewrite andb_assoc. Qed.

Fixpoint syntax_summary (t : term) : syntax_summary_info :=
 let many xs := List.fold_right (fun t acc => summary_join (syntax_summary t) acc) summary_empty xs in
 match t with
 | tRel i => {| summary_bound := S i; summary_canonical := true |}
 | tEvar _ args => many args
 | tCast t _ ty => summary_join (syntax_summary t) (syntax_summary ty)
 | tProd _ ty body | tLambda _ ty body => summary_join (syntax_summary ty) (summary_under 1 (syntax_summary body))
 | tLetIn _ value ty body => summary_join (summary_join (syntax_summary value) (syntax_summary ty)) (summary_under 1 (syntax_summary body))
 | tApp fn args => summary_spine fn args (summary_join (syntax_summary fn) (many args))
 | tCase _ p discr brs =>
   let params := many (pparams p) in
   let ret := summary_under (List.length (pcontext p)) (syntax_summary (preturn p)) in
   let inv := match pinvert p with None => summary_empty | Some xs => many xs end in
   let branches := List.fold_right (fun b acc => summary_join
       (summary_under (List.length (bcontext b)) (syntax_summary (bbody b))) acc) summary_empty brs in
   summary_join (summary_join (summary_join params ret) inv) (summary_join (syntax_summary discr) branches)
 | tProj _ t => syntax_summary t
 | tFix defs _ | tCoFix defs _ =>
   List.fold_right (fun d acc => summary_join (summary_join (syntax_summary (dtype d))
      (summary_under (List.length defs) (syntax_summary (dbody d)))) acc) summary_empty defs
 | tArray _ xs def ty => summary_join (summary_join (many xs) (syntax_summary def)) (syntax_summary ty)
 | _ => summary_empty
 end.

Lemma summary_fold_check {A} (f : A -> syntax_summary_info) k xs :
 summary_check k (List.fold_right (fun x acc => summary_join (f x) acc) summary_empty xs) =
 List.forallb (fun x => summary_check k (f x)) xs.
Proof. induction xs as [|x xs ih]; cbn; [reflexivity|]. now rewrite summary_join_check ih. Qed.

Lemma summary_forallb_ext {A} (f g : A -> bool) xs : (forall x, f x = g x) -> List.forallb f xs = List.forallb g xs.
Proof. intro same. induction xs as [|x xs ih]; cbn; [reflexivity|now rewrite same ih]. Defined.

Fixpoint syntax_summary_exact k (t : term) {struct t} :
 summary_check k (syntax_summary t) = syntax_supported k t.
Proof.
 destruct t as [i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 cbn [syntax_summary syntax_supported]; try reflexivity.
- rewrite summary_fold_check. apply summary_forallb_ext. intro x. exact (syntax_summary_exact k x).
- rewrite summary_join_check (syntax_summary_exact k a) (syntax_summary_exact k ty). reflexivity.
- rewrite summary_join_check summary_under_check (syntax_summary_exact k ty) (syntax_summary_exact (S k) body). reflexivity.
- rewrite summary_join_check summary_under_check (syntax_summary_exact k ty) (syntax_summary_exact (S k) body). reflexivity.
- rewrite summary_join_check summary_join_check summary_under_check (syntax_summary_exact k value) (syntax_summary_exact k ty) (syntax_summary_exact (S k) body). reflexivity.
- rewrite summary_spine_check summary_join_check (syntax_summary_exact k fn) summary_fold_check.
 assert (same : List.forallb (fun x => summary_check k (syntax_summary x)) args = List.forallb (syntax_supported k) args).
 { apply summary_forallb_ext. intro x. exact (syntax_summary_exact k x). }
 rewrite same. now rewrite !andb_assoc.
- repeat rewrite summary_join_check. rewrite summary_under_check !summary_fold_check (syntax_summary_exact _ (preturn p)) (syntax_summary_exact k discr).
 unfold test_predicate. cbn. rewrite <- !andb_assoc.
 assert (params : List.forallb (fun x => summary_check k (syntax_summary x)) (pparams p) = List.forallb (syntax_supported k) (pparams p)).
 { apply summary_forallb_ext. intro x. exact (syntax_summary_exact k x). }
 rewrite params.
 assert (inv : summary_check k (match pinvert p with None => summary_empty | Some xs => List.fold_right (fun x acc => summary_join (syntax_summary x) acc) summary_empty xs end) = option_default (List.forallb (syntax_supported k)) (pinvert p) true).
 { destruct (pinvert p) as [xs|]; [rewrite summary_fold_check; apply summary_forallb_ext; intro x; exact (syntax_summary_exact k x)|reflexivity]. }
 rewrite inv.
 assert (branches : List.forallb (fun b => summary_check k (summary_under (List.length (bcontext b)) (syntax_summary (bbody b)))) brs = test_branches_k syntax_supported k brs).
 { apply summary_forallb_ext. intro b. rewrite summary_under_check. exact (syntax_summary_exact _ (bbody b)). }
 rewrite branches. reflexivity.
- exact (syntax_summary_exact k value).
- rewrite summary_fold_check. apply summary_forallb_ext. intro d.
 rewrite summary_join_check summary_under_check (syntax_summary_exact k (dtype d)) (syntax_summary_exact _ (dbody d)). reflexivity.
- rewrite summary_fold_check. apply summary_forallb_ext. intro d.
 rewrite summary_join_check summary_under_check (syntax_summary_exact k (dtype d)) (syntax_summary_exact _ (dbody d)). reflexivity.
- rewrite !summary_join_check summary_fold_check (syntax_summary_exact k default) (syntax_summary_exact k ty).
 assert (same : List.forallb (fun x => summary_check k (syntax_summary x)) arr = List.forallb (syntax_supported k) arr).
 { apply summary_forallb_ext. intro x. exact (syntax_summary_exact k x). }
 now rewrite same.
Defined.
