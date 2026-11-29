(* Distributed under the terms of the MIT license. *)
(** Native byte payloads only describe data observed from the original
    evaluator. Packing is checked by round trip, including capacity/range. *)
From Stdlib Require Import NArith ZArith PString Uint63.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNativeData TemplateConversionSplitNeutrals TemplateConversionPartial.
Import ListNotations.
Set Default Goal Selector "!".

Fixpoint native_number (data : native_data) : option (inductive * Instance.t * nat) :=
 match data with
 | native_constructor i 0 u [] => Some (i,u,0)
 | native_constructor i 1 u [child] =>
   match native_number child with
   | Some (j,v,n) => if eqb i j && eqb u v then Some (i,u,S n) else None
   | None => None end
 | _ => None end.
Fixpoint native_number_data i u n : native_data :=
 match n with
 | 0 => native_constructor i 0 u []
 | S n => native_constructor i 1 u [native_number_data i u n]
 end.

Record native_bytes_interface := {
 native_bytes_list : inductive;
 native_bytes_list_instance : Instance.t;
 native_bytes_nat : inductive;
 native_bytes_nat_instance : Instance.t
}.
Definition native_bytes_parameter interface :=
 native_atom (Ast.tInd interface.(native_bytes_nat) interface.(native_bytes_nat_instance)).
Fixpoint native_bytes_data interface values : native_data :=
 match values with
 | [] => native_constructor interface.(native_bytes_list) 0
     interface.(native_bytes_list_instance) [native_bytes_parameter interface]
 | n::values => native_constructor interface.(native_bytes_list) 1
     interface.(native_bytes_list_instance)
     [native_bytes_parameter interface;
      native_number_data interface.(native_bytes_nat) interface.(native_bytes_nat_instance) n;
      native_bytes_data interface values]
 end.
Definition native_bytes_interface_equal x y :=
 eqb x.(native_bytes_list) y.(native_bytes_list) &&
 eqb x.(native_bytes_list_instance) y.(native_bytes_list_instance) &&
 eqb x.(native_bytes_nat) y.(native_bytes_nat) &&
 eqb x.(native_bytes_nat_instance) y.(native_bytes_nat_instance).
Definition native_bytes_header i u ni nu :=
 {| native_bytes_list:=i; native_bytes_list_instance:=u;
    native_bytes_nat:=ni; native_bytes_nat_instance:=nu |}.
Fixpoint native_bytes_view data : option (native_bytes_interface * list nat) :=
 match data with
 | native_constructor i 0 u [native_atom (Ast.tInd ni nu)] =>
   Some (native_bytes_header i u ni nu,[])
 | native_constructor i 1 u [native_atom (Ast.tInd ni nu);head;tail] =>
   match native_number head,native_bytes_view tail with
   | Some (j,v,n),Some (interface,values) =>
     let header := native_bytes_header i u ni nu in
     if eqb ni j && eqb nu v && native_bytes_interface_equal header interface
     then Some (header,n::values) else None
   | _,_ => None end
 | _ => None end.

Fixpoint native_numbers_equal (left right : list N) :=
 match left,right with
 | [],[] => true
 | x::xs,y::ys => N.eqb x y && native_numbers_equal xs ys
 | _,_ => false end.
Definition native_string_numbers payload :=
 map (fun c => Z.to_N (Uint63.to_Z c)) (PrimStringAxioms.to_list payload).
Definition native_pack values : option PrimString.string :=
 let numbers := map N.of_nat values in
 let payload := PrimStringAxioms.of_list (map (fun n => Uint63.of_Z (Z.of_N n)) numbers) in
 if native_numbers_equal (native_string_numbers payload) numbers
 then Some payload else None.
Definition native_bytes_equal left right :=
 match native_bytes_view left,native_bytes_view right with
 | Some (i,xs),Some (j,ys) =>
   if native_bytes_interface_equal i j then
     match native_pack xs,native_pack ys with
     | Some x,Some y => match PrimString.compare x y with Eq=>true|_=>false end
     | _,_ => false end
   else false
 | _,_ => false end.

Lemma native_numbers_equal_spec xs ys : native_numbers_equal xs ys = true -> xs = ys.
Proof.
 revert ys. induction xs as [|x xs IH]; intros [|y ys] same;
   cbn in same; try discriminate; [reflexivity|].
 apply andb_true_iff in same as [head tail]. apply N.eqb_eq in head.
 subst y. f_equal. now apply IH.
Qed.
Lemma native_pack_exact values payload : native_pack values = Some payload ->
 native_string_numbers payload = map N.of_nat values.
Proof.
 unfold native_pack. destruct (native_numbers_equal _ _) eqn:roundtrip;
   intro result; try discriminate.
 injection result as <-. now apply native_numbers_equal_spec.
Qed.
Lemma native_pack_compare_exact xs ys x y :
 native_pack xs = Some x -> native_pack ys = Some y ->
 PrimString.compare x y = Eq -> xs = ys.
Proof.
 intros packedX packedY equal. apply PString.compare_eq in equal. subst y.
 pose proof (native_pack_exact _ _ packedX) as hx.
 pose proof (native_pack_exact _ _ packedY) as hy.
 assert (same : map N.of_nat xs = map N.of_nat ys) by congruence.
 clear packedX packedY hx hy. revert ys same. induction xs as [|a xs IH]; intros [|b ys] same;
   cbn in same; try discriminate; [reflexivity|].
 injection same as head tail. apply Nat2N.inj in head. subst b.
 f_equal. now apply IH.
Qed.
Lemma native_bytes_interface_equal_spec i j :
 native_bytes_interface_equal i j = true -> i = j.
Proof.
 destruct i, j. unfold native_bytes_interface_equal; cbn.
 repeat rewrite andb_true_iff.
 intros [[[a b] c] d]. apply ReflectEq.eqb_eq in a,b,c,d.
 subst. reflexivity.
Qed.

Lemma native_number_shape data : forall i u n,
 native_number data = Some (i,u,n) -> data = native_number_data i u n.
Proof.
 revert data. fix IH 1. intros data i u n.
 destruct data as [raw|j k v children]; [discriminate|].
 destruct k as [|[|k]]; try discriminate.
 - destruct children; cbn; intro result; try discriminate.
   injection result as <- <- <-. reflexivity.
 - destruct children as [|child [|other rest]]; cbn; try discriminate.
   destruct (native_number child) as [[[l w] m]|] eqn:value; try discriminate.
   destruct (eqb j l && eqb v w) eqn:metadata; try discriminate.
   intro result. injection result as <- <- <-.
   apply andb_true_iff in metadata as [same_i same_u].
   apply ReflectEq.eqb_eq in same_i,same_u. subst l w.
   cbn. f_equal. f_equal. eapply IH. exact value.
Qed.

Lemma native_bytes_shape data : forall interface values,
 native_bytes_view data = Some (interface,values) ->
 data = native_bytes_data interface values.
Proof.
 revert data. fix IH 1. intros data interface values found.
 destruct data as [raw|i k u children]; [discriminate|].
 destruct k as [|[|k]]; try discriminate.
 - destruct children as [|parameter [|extra rest]]; try discriminate;
   destruct parameter as [raw|j l v fields]; try discriminate;
   destruct raw; cbn [native_bytes_view] in found; try discriminate.
   injection found as <- <-. reflexivity.
 - destruct children as [|parameter [|head [|tail [|extra rest]]]]; try discriminate;
   destruct parameter as [raw|j l v fields]; try discriminate;
   destruct raw; cbn [native_bytes_view] in found; try discriminate.
   destruct (native_number head) as [[[ni nu] n]|] eqn:number; try discriminate.
   destruct (native_bytes_view tail) as [[other ns]|] eqn:bytes; try discriminate.
   match type of found with context [if ?b then _ else _] => destruct b eqn:metadata end;
     try discriminate.
   repeat rewrite andb_true_iff in metadata.
   destruct metadata as [[same_i same_u] same_interface].
   apply ReflectEq.eqb_eq in same_i,same_u.
   apply native_bytes_interface_equal_spec in same_interface.
   subst other ni nu.
   injection found as <- <-.
   rewrite (native_number_shape _ _ _ _ number), (IH _ _ _ bytes).
   reflexivity.
Qed.

Lemma native_number_data_reflexive i u n :
 native_data_equal (native_number_data i u n) (native_number_data i u n) = true.
Proof.
 induction n; cbn [native_number_data native_data_equal];
 rewrite !ReflectEq.eqb_refl; cbn; [reflexivity|now rewrite IHn].
Qed.
Lemma native_bytes_data_reflexive interface values :
 native_data_equal (native_bytes_data interface values) (native_bytes_data interface values) = true.
Proof.
 induction values as [|n values IH]; cbn [native_bytes_data native_data_equal];
 rewrite !ReflectEq.eqb_refl; cbn [andb].
 - change (TemplateConversionPartial.template_partial_shortcut
     (Ast.tInd (native_bytes_nat interface) (native_bytes_nat_instance interface))
     (Ast.tInd (native_bytes_nat interface) (native_bytes_nat_instance interface)) && true = true).
   rewrite template_partial_shortcut_reflexive. reflexivity.
 - change (TemplateConversionPartial.template_partial_shortcut
     (Ast.tInd (native_bytes_nat interface) (native_bytes_nat_instance interface))
     (Ast.tInd (native_bytes_nat interface) (native_bytes_nat_instance interface)) &&
     (native_data_equal (native_number_data (native_bytes_nat interface) (native_bytes_nat_instance interface) n) (native_number_data (native_bytes_nat interface) (native_bytes_nat_instance interface) n) &&
      (native_data_equal (native_bytes_data interface values) (native_bytes_data interface values) && true)) = true).
   rewrite template_partial_shortcut_reflexive,
     native_number_data_reflexive, IH. reflexivity.
Qed.
Lemma native_bytes_equal_sound left right :
 native_bytes_equal left right = true -> native_data_equal left right = true.
Proof.
 unfold native_bytes_equal.
 destruct (native_bytes_view left) as [[i xs]|] eqn:l; try discriminate.
 destruct (native_bytes_view right) as [[j ys]|] eqn:r; try discriminate.
 destruct (native_bytes_interface_equal i j) eqn:metadata; try discriminate.
 destruct (native_pack xs) as [x|] eqn:packedX; try discriminate.
 destruct (native_pack ys) as [y|] eqn:packedY; try discriminate.
 destruct (PrimString.compare x y) eqn:same; try discriminate.
 intros _.
 apply native_bytes_interface_equal_spec in metadata. subst j.
 pose proof (native_pack_compare_exact _ _ _ _ packedX packedY same) as values. subst ys.
 rewrite (native_bytes_shape _ _ _ l), (native_bytes_shape _ _ _ r).
 apply native_bytes_data_reflexive.
Qed.
