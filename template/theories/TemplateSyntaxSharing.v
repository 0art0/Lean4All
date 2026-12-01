(* Distributed under the terms of the MIT license. *)
(** Traversal-local sharing of exact lifting and substitution results. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From Stdlib Require Import ssreflect ssrbool.

Definition syntax_state : Type := unit.
Definition syntax_with_state {A} (run : syntax_state -> A) := run tt.
Definition syntax_share_lift (_ : syntax_state) n k t
  (compute : unit -> { r : term | r = Ast.lift n k t }) := compute tt.
Definition syntax_share_subst (_ : syntax_state) s k t
  (compute : unit -> { r : term | r = Ast.subst s k t }) := compute tt.

Definition syntax_pure {A} (x : A) := @exist A (fun r => r = x) x eq_refl.
Definition syntax_one {A B} (f : A -> B) {x} (a : {r : A | r = x})
  : {r : B | r = f x}.
Proof. destruct a as [a ha]. refine (@exist _ _ (f a) _). now rw ha. Defined.
Definition syntax_two {A B C} (f : A -> B -> C) {x y}
  (a : {r : A | r = x}) (b : {r : B | r = y}) : {r : C | r = f x y}.
Proof. destruct a as [a ha], b as [b hb]. refine (@exist _ _ (f a b) _). now rw ha hb. Defined.
Definition syntax_three {A B C D} (f : A -> B -> C -> D) {x y z}
  (a : {r : A | r = x}) (b : {r : B | r = y}) (c : {r : C | r = z})
  : {r : D | r = f x y z}.
Proof. destruct a as [a ha], b as [b hb], c as [c hc]. refine (@exist _ _ (f a b c) _). now rw ha hb hc. Defined.
Fixpoint syntax_map {A} (f : A -> A) (g : forall x, {r : A | r = f x}) (xs : list A)
 : {r : list A | r = List.map f xs}.
Proof. destruct xs as [|x xs].
- exact (syntax_pure []).
- exact (syntax_two (@cons A) (g x) (syntax_map A f g xs)).
Defined.
Definition syntax_option_map {A} (f : A -> A) (g : forall x, {r : A | r = f x}) (x : option A)
 : {r : option A | r = option_map f x}.
Proof. destruct x as [x|].
- exact (syntax_one (@Some A) (g x)).
- exact (syntax_pure None).
Defined.
Definition syntax_predicate (f g : term -> term)
  (wf : forall t, {r : term | r = f t}) (wg : forall t, {r : term | r = g t})
  (p : predicate term) : {r : predicate term | r = map_predicate id f g p} :=
 syntax_three (fun ps ret inv => {| puinst := puinst p; pparams := ps;
 pcontext := pcontext p; preturn := ret; pinvert := inv |})
 (syntax_map f wf (pparams p)) (wg (preturn p))
 (syntax_option_map (List.map f) (syntax_map f wf) (pinvert p)).
Definition syntax_def (f g : term -> term)
 (wf : forall t, {r : term | r = f t}) (wg : forall t, {r : term | r = g t})
 (d : def term) : {r : def term | r = map_def f g d} :=
 syntax_two (fun ty body => {| dname := dname d; dtype := ty; dbody := body; rarg := rarg d |})
 (wf (dtype d)) (wg (dbody d)).
Definition syntax_branch (f : nat -> term -> term)
 (wf : forall k t, {r : term | r = f k t}) k (b : branch term)
 : {r : branch term | r = map_branch (f (List.length (bcontext b) + k)) b} :=
 syntax_one (fun body => {| bcontext := bcontext b; bbody := body |})
 (wf (List.length (bcontext b) + k) (bbody b)).

Fixpoint syntax_map_identity {A} (f : A -> A) (same : forall x, f x = x) (xs : list A)
 : List.map f xs = xs.
Proof. destruct xs as [|x xs]; [reflexivity|]. cbn.
 now rw (same x) (syntax_map_identity A f same xs).
Defined.
Definition syntax_predicate_identity (f g : term -> term)
 (pf : forall t, f t = t) (pg : forall t, g t = t) (p : predicate term)
 : map_predicate id f g p = p.
Proof. destruct p as [u ps ctx ret inv]. unfold map_predicate. cbn [puinst pparams pcontext preturn pinvert id].
 rw (syntax_map_identity f pf ps) (pg ret).
 destruct inv as [inv|]; cbn; [rw (syntax_map_identity f pf inv)|]; reflexivity.
Defined.
Definition syntax_def_identity (f g : term -> term)
 (pf : forall t, f t = t) (pg : forall t, g t = t) (d : def term)
 : map_def f g d = d.
Proof. destruct d as [na ty body arg]. unfold map_def. cbn. now rw (pf ty) (pg body). Defined.
Definition syntax_branch_identity (f : nat -> term -> term)
 (pf : forall k t, f k t = t) k (b : branch term)
 : map_branch (f (List.length (bcontext b) + k)) b = b.
Proof. destruct b as [ctx body]. unfold map_branch. cbn. now rw pf. Defined.
Fixpoint syntax_zero_lift k t {struct t} : Ast.lift 0 k t = t.
Proof.
 destruct t as [i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value|sn sp sx]; cbn [Ast.lift].
- destruct (Nat.leb k i); reflexivity.
- reflexivity.
- now rw (syntax_map_identity _ (syntax_zero_lift k) args).
- reflexivity.
- now rw (syntax_zero_lift k a) (syntax_zero_lift k ty).
- now rw (syntax_zero_lift k ty) (syntax_zero_lift (S k) body).
- now rw (syntax_zero_lift k ty) (syntax_zero_lift (S k) body).
- now rw (syntax_zero_lift k value) (syntax_zero_lift k ty) (syntax_zero_lift (S k) body).
- now rw (syntax_zero_lift k fn) (syntax_map_identity _ (syntax_zero_lift k) args).
- reflexivity.
- reflexivity.
- reflexivity.
- rw (syntax_predicate_identity _ _ (syntax_zero_lift k) (syntax_zero_lift (List.length (pcontext p)+k)) p) (syntax_zero_lift k discr).
 rw (syntax_map_identity _ (syntax_branch_identity _ syntax_zero_lift k) brs). reflexivity.
- now rw (syntax_zero_lift k value).
- rw (syntax_map_identity _ (syntax_def_identity _ _ (syntax_zero_lift k) (syntax_zero_lift (List.length defs+k))) defs). reflexivity.
- rw (syntax_map_identity _ (syntax_def_identity _ _ (syntax_zero_lift k) (syntax_zero_lift (List.length defs+k))) defs). reflexivity.
- reflexivity.
- reflexivity.
- reflexivity.
- now rw (syntax_map_identity _ (syntax_zero_lift k) arr) (syntax_zero_lift k default) (syntax_zero_lift k ty).
- reflexivity.
- now rw (syntax_zero_lift k sx).
Defined.


Fixpoint syntax_test_map_identity {A} (test : A -> bool) (f : A -> A)
 (same : forall x, test x = true -> f x = x) xs :
 forall checked : List.forallb test xs = true, List.map f xs = xs.
Proof. destruct xs as [|x xs]; intro checked; [reflexivity|].
 cbn in checked |- *. apply andb_true_iff in checked as [head tail].
 rw (same x head) (syntax_test_map_identity A test f same xs tail). reflexivity.
Defined.
Definition syntax_test_predicate_identity test1 test2 f g
 (same1 : forall x, test1 x = true -> f x = x)
 (same2 : forall x, test2 x = true -> g x = x) (p : predicate term) :
 test_predicate (fun _ => true) test1 test2 p = true -> map_predicate id f g p = p.
Proof. destruct p as [u ps ctx ret inv]. unfold test_predicate,map_predicate. cbn.
 intro checked. repeat rw andb_true_iff in checked.
 destruct checked as [[params body] inversion].
 rw (syntax_test_map_identity test1 f same1 ps params) (same2 ret body).
 destruct inv as [inv|]; cbn in inversion |- *; [rw (syntax_test_map_identity test1 f same1 inv inversion)|]; reflexivity.
Defined.
Definition syntax_test_def_identity test1 test2 f g
 (same1 : forall x, test1 x = true -> f x = x)
 (same2 : forall x, test2 x = true -> g x = x) (d : def term) :
 test_def test1 test2 d = true -> map_def f g d = d.
Proof. destruct d as [na ty body arg]. unfold test_def,map_def. cbn.
 intro checked. apply andb_true_iff in checked as [tyok bodyok].
 now rw (same1 ty tyok) (same2 body bodyok).
Defined.
Definition syntax_test_branch_identity (test : nat -> term -> bool) f
 (same : forall k x, test k x = true -> f k x = x) k (b : branch term) :
 test_branch (test (List.length (bcontext b)+k)) b = true ->
 map_branch (f (List.length (bcontext b)+k)) b = b.
Proof. destruct b as [ctx body]. unfold test_branch,map_branch. cbn.
 intro checked. now rw (same _ body checked).
Defined.
Fixpoint syntax_closed_lift n k t {struct t} : Ast.closedn k t = true -> Ast.lift n k t = t.
Proof.
 destruct t as [i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value|sn sp sx]; cbn [Ast.closedn Ast.lift]; intro checked;
 try reflexivity.
- apply Nat.ltb_lt in checked. assert (Nat.leb k i = false) as outside by (apply Nat.leb_gt; exact checked). now rw outside.
- now rw (syntax_test_map_identity _ _ (syntax_closed_lift n k) args checked).
- apply andb_true_iff in checked as [ca ct]. now rw (syntax_closed_lift n k a ca) (syntax_closed_lift n k ty ct).
- apply andb_true_iff in checked as [ct cb]. now rw (syntax_closed_lift n k ty ct) (syntax_closed_lift n (S k) body cb).
- apply andb_true_iff in checked as [ct cb]. now rw (syntax_closed_lift n k ty ct) (syntax_closed_lift n (S k) body cb).
- repeat rw andb_true_iff in checked. destruct checked as [[cv ct] cb]. now rw (syntax_closed_lift n k value cv) (syntax_closed_lift n k ty ct) (syntax_closed_lift n (S k) body cb).
- apply andb_true_iff in checked as [cf ca]. now rw (syntax_closed_lift n k fn cf) (syntax_test_map_identity _ _ (syntax_closed_lift n k) args ca).
- apply andb_true_iff in checked as [left cb]. apply andb_true_iff in left as [cp cc].
 rw (syntax_test_predicate_identity _ _ _ _ (syntax_closed_lift n k) (syntax_closed_lift n (List.length(pcontext p)+k)) p cp) (syntax_closed_lift n k discr cc).
 rw (syntax_test_map_identity _ _ (syntax_test_branch_identity _ _ (syntax_closed_lift n) k) brs cb). reflexivity.
- now rw (syntax_closed_lift n k value checked).
- rw (syntax_test_map_identity _ _ (syntax_test_def_identity _ _ _ _ (syntax_closed_lift n k) (syntax_closed_lift n (List.length defs+k))) defs checked). reflexivity.
- rw (syntax_test_map_identity _ _ (syntax_test_def_identity _ _ _ _ (syntax_closed_lift n k) (syntax_closed_lift n (List.length defs+k))) defs checked). reflexivity.
- repeat rw andb_true_iff in checked. destruct checked as [[ca cd] ct]. now rw (syntax_test_map_identity _ _ (syntax_closed_lift n k) arr ca) (syntax_closed_lift n k default cd) (syntax_closed_lift n k ty ct).
- now rw (syntax_closed_lift n k sx checked).
Defined.
(** Substitution may leave a closed term unchanged only if its application
    spines are already canonical: [Ast.subst] otherwise normalizes [mkApps]. *)
Fixpoint syntax_supported k (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k
  | tEvar ev args => List.forallb (syntax_supported k) args
  | tLambda _ T M | tProd _ T M => syntax_supported k T && syntax_supported (S k) M
  | tApp u v => negb (Ast.isApp u) && (match v with [] => false | _ => true end) && syntax_supported k u && List.forallb (syntax_supported k) v
  | tCast c kind t => syntax_supported k c && syntax_supported k t
  | tLetIn na b t b' => syntax_supported k b && syntax_supported k t && syntax_supported (S k) b'
  | tCase ind p c brs =>
    let k' := List.length (pcontext p) + k in
    let p' := test_predicate (fun _ => true) (syntax_supported k) (syntax_supported k') p in
    let brs' := test_branches_k syntax_supported k brs in
    p' && syntax_supported k c && brs'
  | tProj p c => syntax_supported k c
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (syntax_supported k) (syntax_supported k')) mfix
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (syntax_supported k) (syntax_supported k')) mfix
  | tArray u arr def ty =>
    List.forallb (syntax_supported k) arr && syntax_supported k def && syntax_supported k ty
  | tStr _ _ x => syntax_supported k x
  | _ => true
  end.
Fixpoint syntax_supported_subst s k t {struct t} : syntax_supported k t = true -> Ast.subst s k t = t.
Proof.
 destruct t as [i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value|sn sp sx]; cbn [syntax_supported Ast.subst]; intro checked;
 try reflexivity.
- apply Nat.ltb_lt in checked. assert (Nat.leb k i = false) as outside by (apply Nat.leb_gt; exact checked). now rw outside.
- now rw (syntax_test_map_identity _ _ (syntax_supported_subst s k) args checked).
- apply andb_true_iff in checked as [ca ct]. now rw (syntax_supported_subst s k a ca) (syntax_supported_subst s k ty ct).
- apply andb_true_iff in checked as [ct cb]. now rw (syntax_supported_subst s k ty ct) (syntax_supported_subst s (S k) body cb).
- apply andb_true_iff in checked as [ct cb]. now rw (syntax_supported_subst s k ty ct) (syntax_supported_subst s (S k) body cb).
- repeat rw andb_true_iff in checked. destruct checked as [[cv ct] cb]. now rw (syntax_supported_subst s k value cv) (syntax_supported_subst s k ty ct) (syntax_supported_subst s (S k) body cb).
- repeat rw andb_true_iff in checked. destruct checked as [[[head nonempty] cf] ca].
 rw (syntax_supported_subst s k fn cf) (syntax_test_map_identity _ _ (syntax_supported_subst s k) args ca).
 apply negb_true_iff in head. destruct args; [discriminate nonempty|].
 destruct fn; cbn [Ast.isApp] in head; try discriminate; reflexivity.

- apply andb_true_iff in checked as [left cb]. apply andb_true_iff in left as [cp cc].
 rw (syntax_test_predicate_identity _ _ _ _ (syntax_supported_subst s k) (syntax_supported_subst s (List.length(pcontext p)+k)) p cp) (syntax_supported_subst s k discr cc).
 rw (syntax_test_map_identity _ _ (syntax_test_branch_identity _ _ (syntax_supported_subst s) k) brs cb). reflexivity.
- now rw (syntax_supported_subst s k value checked).
- rw (syntax_test_map_identity _ _ (syntax_test_def_identity _ _ _ _ (syntax_supported_subst s k) (syntax_supported_subst s (List.length defs+k))) defs checked). reflexivity.
- rw (syntax_test_map_identity _ _ (syntax_test_def_identity _ _ _ _ (syntax_supported_subst s k) (syntax_supported_subst s (List.length defs+k))) defs checked). reflexivity.
- repeat rw andb_true_iff in checked. destruct checked as [[ca cd] ct]. now rw (syntax_test_map_identity _ _ (syntax_supported_subst s k) arr ca) (syntax_supported_subst s k default cd) (syntax_supported_subst s k ty ct).
- now rw (syntax_supported_subst s k sx checked).
Defined.
Definition syntax_node_rel (_ : term) := tRel.
Definition syntax_node_var (_ : term) := tVar.
Definition syntax_node_evar (_ : term) := tEvar.
Definition syntax_node_sort (_ : term) := tSort.
Definition syntax_node_cast (_ : term) := tCast.
Definition syntax_node_prod (_ : term) := tProd.
Definition syntax_node_lambda (_ : term) := tLambda.
Definition syntax_node_letin (_ : term) := tLetIn.
Definition syntax_node_app (_ : term) := tApp.
Definition syntax_node_const (_ : term) := tConst.
Definition syntax_node_ind (_ : term) := tInd.
Definition syntax_node_construct (_ : term) := tConstruct.
Definition syntax_node_case (_ : term) := tCase.
Definition syntax_node_proj (_ : term) := tProj.
Definition syntax_node_fix (_ : term) := tFix.
Definition syntax_node_cofix (_ : term) := tCoFix.
Definition syntax_node_array (_ : term) := tArray.
Definition syntax_node_nat (_ : term) := tNat.
Definition syntax_node_apps (_ : term) := Ast.mkApps.

Definition syntax_atomic t := match t with
| tRel _ | tVar _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _
| tInt _ | tFloat _ | tString _ | tNat _ _ => true | _ => false end.

Fixpoint syntax_lift_witness (state : syntax_state) n k t {struct t} : {r : term | r = Ast.lift n k t}.
Proof.
 destruct (Nat.eqb n 0) eqn:zero.
- apply Nat.eqb_eq in zero. subst n. exact (@exist _ _ t (eq_sym (syntax_zero_lift k t))).
-
 destruct (syntax_atomic t) eqn:atomic.
 {  refine (match t as input return syntax_atomic input = true -> {r : term | r = Ast.lift n k input} with
| tRel i => _ | tVar v => _ | tEvar ev args => _ | tSort u => _
| tCast a kind ty => _ | tProd na ty body => _ | tLambda na ty body => _
| tLetIn na value ty body => _ | tApp fn args => _ | tConst c u => _
| tInd ind u => _ | tConstruct ind idx u => _ | tCase ci p discr brs => _
| tProj p value => _ | tFix defs idx => _ | tCoFix defs idx => _
| tInt i => _ | tFloat fl => _ | tString str => _ | tArray u arr default ty => _
| tNat ind value => _ | tStr sn sp sx => _
end atomic).
{ intro atom_checked. exact (syntax_pure (syntax_node_rel t (if Nat.leb k i then n + i else i))). }
{ intro atom_checked. exact (syntax_pure (syntax_node_var t v)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (syntax_node_sort t u)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (syntax_node_const t c u)). }
{ intro atom_checked. exact (syntax_pure (syntax_node_ind t ind u)). }
{ intro atom_checked. exact (syntax_pure (syntax_node_construct t ind idx u)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (tInt i)). }
{ intro atom_checked. exact (syntax_pure (tFloat fl)). }
{ intro atom_checked. exact (syntax_pure (tString str)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (syntax_node_nat t ind value)). }
{ intro atom_checked. discriminate atom_checked. }
 }
 {  refine (syntax_share_lift state n k t (fun ready => _)).
 refine (match t as input return {r : term | r = Ast.lift n k input} with
| tRel i => _ | tVar v => _ | tEvar ev args => _ | tSort u => _
| tCast a kind ty => _ | tProd na ty body => _ | tLambda na ty body => _
| tLetIn na value ty body => _ | tApp fn args => _ | tConst c u => _
| tInd ind u => _ | tConstruct ind idx u => _ | tCase ci p discr brs => _
| tProj p value => _ | tFix defs idx => _ | tCoFix defs idx => _
| tInt i => _ | tFloat fl => _ | tString str => _ | tArray u arr default ty => _
| tNat ind value => _ | tStr sn sp sx => _
end).
+ exact (syntax_pure (syntax_node_rel t (if Nat.leb k i then n + i else i))).
+ exact (syntax_pure (syntax_node_var t v)).
+ exact (syntax_one (syntax_node_evar t ev) (syntax_map (Ast.lift n k) (syntax_lift_witness state n k) args)).
+ exact (syntax_pure (syntax_node_sort t u)).
+ exact (syntax_two (fun a ty => syntax_node_cast t a kind ty) (syntax_lift_witness state n k a) (syntax_lift_witness state n k ty)).
+ exact (syntax_two (syntax_node_prod t na) (syntax_lift_witness state n k ty) (syntax_lift_witness state n (S k) body)).
+ exact (syntax_two (syntax_node_lambda t na) (syntax_lift_witness state n k ty) (syntax_lift_witness state n (S k) body)).
+ exact (syntax_three (syntax_node_letin t na) (syntax_lift_witness state n k value) (syntax_lift_witness state n k ty) (syntax_lift_witness state n (S k) body)).
+ exact (syntax_two (syntax_node_app t) (syntax_lift_witness state n k fn) (syntax_map (Ast.lift n k) (syntax_lift_witness state n k) args)).
+ exact (syntax_pure (syntax_node_const t c u)).
+ exact (syntax_pure (syntax_node_ind t ind u)).
+ exact (syntax_pure (syntax_node_construct t ind idx u)).
+ exact (syntax_three (syntax_node_case t ci)
   (syntax_predicate (Ast.lift n k) (Ast.lift n (List.length (pcontext p)+k)) (syntax_lift_witness state n k) (syntax_lift_witness state n (List.length (pcontext p)+k)) p)
   (syntax_lift_witness state n k discr)
   (syntax_map (fun b => map_branch (Ast.lift n (List.length (bcontext b)+k)) b)
    (syntax_branch (Ast.lift n) (syntax_lift_witness state n) k) brs)).
+ exact (syntax_one (syntax_node_proj t p) (syntax_lift_witness state n k value)).
+ exact (syntax_one (fun defs => syntax_node_fix t defs idx)
   (syntax_map (map_def (Ast.lift n k) (Ast.lift n (List.length defs+k)))
    (syntax_def (Ast.lift n k) (Ast.lift n (List.length defs+k)) (syntax_lift_witness state n k) (syntax_lift_witness state n (List.length defs+k))) defs)).
+ exact (syntax_one (fun defs => syntax_node_cofix t defs idx)
   (syntax_map (map_def (Ast.lift n k) (Ast.lift n (List.length defs+k)))
    (syntax_def (Ast.lift n k) (Ast.lift n (List.length defs+k)) (syntax_lift_witness state n k) (syntax_lift_witness state n (List.length defs+k))) defs)).
+ exact (syntax_pure (tInt i)).
+ exact (syntax_pure (tFloat fl)).
+ exact (syntax_pure (tString str)).
+ exact (syntax_three (syntax_node_array t u) (syntax_map (Ast.lift n k) (syntax_lift_witness state n k) arr) (syntax_lift_witness state n k default) (syntax_lift_witness state n k ty)).
+ exact (syntax_pure (syntax_node_nat t ind value)).
+ exact (syntax_one (tStr sn sp) (syntax_lift_witness state n k sx)). }
Defined.

Definition syntax_share_lift_root := syntax_share_lift.
Definition syntax_share_subst_root := syntax_share_subst.
Definition syntax_share_closed (state : syntax_state) k t
 (compute : unit -> {b : bool | b = Ast.closedn k t}) := compute tt.
Definition syntax_closed state k t := syntax_share_closed state k t
 (fun _ => @exist _ _ (Ast.closedn k t) eq_refl).
Definition syntax_lift_checked (state : syntax_state) n k t : {r : term | r = Ast.lift n k t}.
Proof.
 destruct (Nat.eqb n 0) eqn:zero.
- apply Nat.eqb_eq in zero. subst n. exact (@exist _ _ t (eq_sym (syntax_zero_lift k t))).
- destruct (syntax_closed state k t) as [closed same]. destruct closed.
 + exact (@exist _ _ t (eq_sym (syntax_closed_lift n k t (eq_sym same)))).
 + exact (syntax_lift_witness state n k t).
Defined.
Definition syntax_lift n k t := match n with
 | 0 => t
 | S amount => syntax_with_state (fun state => proj1_sig
 (syntax_share_lift_root state (S amount) k t (fun _ => syntax_lift_checked state (S amount) k t)))
 end.
Lemma syntax_lift_exact n k t : syntax_lift n k t = Ast.lift n k t.
Proof. destruct n as [|n].
- symmetry; apply syntax_zero_lift.
- exact (proj2_sig (syntax_lift_checked tt (S n) k t)). Qed.

Definition syntax_share_supported (state : syntax_state) k t
 (compute : unit -> {b : bool | b = syntax_supported k t}) := compute tt.
Definition syntax_supported_cached state k t := syntax_share_supported state k t
 (fun _ => @exist _ _ (syntax_supported k t) eq_refl).

Fixpoint syntax_subst_witness (state : syntax_state) s k t {struct t} : {r : term | r = Ast.subst s k t}.
Proof.
 destruct (syntax_atomic t) eqn:atomic.
 {  refine (match t as input return syntax_atomic input = true -> {r : term | r = Ast.subst s k input} with
| tRel i => _ | tVar v => _ | tEvar ev args => _ | tSort u => _
| tCast a kind ty => _ | tProd na ty body => _ | tLambda na ty body => _
| tLetIn na value ty body => _ | tApp fn args => _ | tConst c u => _
| tInd ind u => _ | tConstruct ind idx u => _ | tCase ci p discr brs => _
| tProj p value => _ | tFix defs idx => _ | tCoFix defs idx => _
| tInt i => _ | tFloat fl => _ | tString str => _ | tArray u arr default ty => _
| tNat ind value => _ | tStr sn sp sx => _
end atomic).
{ intro atom_checked. cbn [Ast.subst]. destruct (Nat.leb k i); [destruct (nth_error s (i-k)) as [b|]|].
  + exact (syntax_lift_checked state k 0 b).
  + exact (syntax_pure (syntax_node_rel t (i - List.length s))).
  + exact (syntax_pure (syntax_node_rel t i)). }
{ intro atom_checked. exact (syntax_pure (syntax_node_var t v)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (syntax_node_sort t u)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (syntax_node_const t c u)). }
{ intro atom_checked. exact (syntax_pure (syntax_node_ind t ind u)). }
{ intro atom_checked. exact (syntax_pure (syntax_node_construct t ind idx u)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (tInt i)). }
{ intro atom_checked. exact (syntax_pure (tFloat fl)). }
{ intro atom_checked. exact (syntax_pure (tString str)). }
{ intro atom_checked. discriminate atom_checked. }
{ intro atom_checked. exact (syntax_pure (syntax_node_nat t ind value)). }
{ intro atom_checked. discriminate atom_checked. }
 }
 {  destruct (syntax_supported_cached state k t) as [supported same].
 destruct supported; [exact (@exist _ _ t (eq_sym (syntax_supported_subst s k t (eq_sym same))))|].
 refine (syntax_share_subst state s k t (fun ready => _)).
 refine (match t as input return {r : term | r = Ast.subst s k input} with
| tRel i => _ | tVar v => _ | tEvar ev args => _ | tSort u => _
| tCast a kind ty => _ | tProd na ty body => _ | tLambda na ty body => _
| tLetIn na value ty body => _ | tApp fn args => _ | tConst c u => _
| tInd ind u => _ | tConstruct ind idx u => _ | tCase ci p discr brs => _
| tProj p value => _ | tFix defs idx => _ | tCoFix defs idx => _
| tInt i => _ | tFloat fl => _ | tString str => _ | tArray u arr default ty => _
| tNat ind value => _ | tStr sn sp sx => _
end).
- cbn [Ast.subst]. destruct (Nat.leb k i); [destruct (nth_error s (i-k)) as [b|]|].
  + exact (syntax_lift_checked state k 0 b).
  + exact (syntax_pure (syntax_node_rel t (i - List.length s))).
  + exact (syntax_pure (syntax_node_rel t i)).
- exact (syntax_pure (syntax_node_var t v)).
- exact (syntax_one (syntax_node_evar t ev) (syntax_map (Ast.subst s k) (syntax_subst_witness state s k) args)).
- exact (syntax_pure (syntax_node_sort t u)).
- exact (syntax_two (fun a ty => syntax_node_cast t a kind ty) (syntax_subst_witness state s k a) (syntax_subst_witness state s k ty)).
- exact (syntax_two (syntax_node_prod t na) (syntax_subst_witness state s k ty) (syntax_subst_witness state s (S k) body)).
- exact (syntax_two (syntax_node_lambda t na) (syntax_subst_witness state s k ty) (syntax_subst_witness state s (S k) body)).
- exact (syntax_three (syntax_node_letin t na) (syntax_subst_witness state s k value) (syntax_subst_witness state s k ty) (syntax_subst_witness state s (S k) body)).
- exact (syntax_two (syntax_node_apps t) (syntax_subst_witness state s k fn) (syntax_map (Ast.subst s k) (syntax_subst_witness state s k) args)).
- exact (syntax_pure (syntax_node_const t c u)).
- exact (syntax_pure (syntax_node_ind t ind u)).
- exact (syntax_pure (syntax_node_construct t ind idx u)).
- exact (syntax_three (syntax_node_case t ci)
   (syntax_predicate (Ast.subst s k) (Ast.subst s (List.length (pcontext p)+k)) (syntax_subst_witness state s k) (syntax_subst_witness state s (List.length (pcontext p)+k)) p)
   (syntax_subst_witness state s k discr)
   (syntax_map (fun b => map_branch (Ast.subst s (List.length (bcontext b)+k)) b)
    (syntax_branch (Ast.subst s) (syntax_subst_witness state s) k) brs)).
- exact (syntax_one (syntax_node_proj t p) (syntax_subst_witness state s k value)).
- exact (syntax_one (fun defs => syntax_node_fix t defs idx)
   (syntax_map (map_def (Ast.subst s k) (Ast.subst s (List.length defs+k)))
    (syntax_def (Ast.subst s k) (Ast.subst s (List.length defs+k)) (syntax_subst_witness state s k) (syntax_subst_witness state s (List.length defs+k))) defs)).
- exact (syntax_one (fun defs => syntax_node_cofix t defs idx)
   (syntax_map (map_def (Ast.subst s k) (Ast.subst s (List.length defs+k)))
    (syntax_def (Ast.subst s k) (Ast.subst s (List.length defs+k)) (syntax_subst_witness state s k) (syntax_subst_witness state s (List.length defs+k))) defs)).
- exact (syntax_pure (tInt i)).
- exact (syntax_pure (tFloat fl)).
- exact (syntax_pure (tString str)).
- exact (syntax_three (syntax_node_array t u) (syntax_map (Ast.subst s k) (syntax_subst_witness state s k) arr) (syntax_subst_witness state s k default) (syntax_subst_witness state s k ty)).
- exact (syntax_pure (syntax_node_nat t ind value)).
- exact (syntax_one (tStr sn sp) (syntax_subst_witness state s k sx)). }
Defined.

Definition syntax_subst s k t := syntax_with_state (fun state => proj1_sig
 (syntax_share_subst_root state s k t (fun _ => syntax_subst_witness state s k t))).
Lemma syntax_subst_exact s k t : syntax_subst s k t = Ast.subst s k t.
Proof. exact (proj2_sig (syntax_subst_witness tt s k t)). Qed.


(** Keep original operations definitionally visible to existing proofs. *)
Definition syntax_equal {A} (reference efficient : unit -> A)
 (same : forall u, efficient u = reference u) := reference tt.
Definition shared_lift n k t := syntax_equal (fun _ => Ast.lift n k t)
 (fun _ => syntax_lift n k t) (fun _ => syntax_lift_exact n k t).
Definition shared_subst s k t := syntax_equal (fun _ => Ast.subst s k t)
 (fun _ => syntax_subst s k t) (fun _ => syntax_subst_exact s k t).
Lemma shared_lift_exact n k t : shared_lift n k t = Ast.lift n k t.
Proof. reflexivity. Qed.
Lemma shared_subst_exact s k t : shared_subst s k t = Ast.subst s k t.
Proof. reflexivity. Qed.
Abbreviation shared_lift0 n := (shared_lift n 0).
Abbreviation shared_subst0 s := (shared_subst s 0).
Definition shared_subst1 t k u := shared_subst [t] k u.
Abbreviation shared_subst10 t := (shared_subst1 t 0).

Definition syntax_share_instance (state : syntax_state) (u : Instance.t) (t : term)
 (compute : unit -> {r : term | r = Ast.subst_instance_constr u t})
 : {r : term | r = Ast.subst_instance_constr u t} := compute tt.
Definition syntax_instance u t := syntax_with_state (fun state =>
 proj1_sig (syntax_share_instance state u t (fun _ =>
 @exist _ _ (Ast.subst_instance_constr u t) eq_refl))).
Lemma syntax_instance_exact u t : syntax_instance u t = Ast.subst_instance_constr u t.
Proof. reflexivity. Qed.
Definition shared_instance u t := syntax_equal
 (fun _ => Ast.subst_instance_constr u t) (fun _ => syntax_instance u t) (fun _ => syntax_instance_exact u t).
Lemma shared_instance_exact u t : shared_instance u t = Ast.subst_instance_constr u t.
Proof. reflexivity. Qed.

Definition syntax_instance_term : UnivSubst term := shared_instance.
