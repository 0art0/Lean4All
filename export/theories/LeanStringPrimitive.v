(* Distributed under the terms of the MIT license. *)
(** Lean UTF-8 literals reuse the primitive-string payload of Template [tString]
    and PCUIC [primStringModel]. This module defines no new literal datatype or
    extraction override. Decoding is accepted only after scalar validation and
    exact UTF-8 re-encoding; primitive-string size truncation is also checked. *)
From Stdlib Require Import List NArith ZArith Lia Bool PrimString PrimStringAxioms Uint63.
From MetaRocq.Common Require Import NatLit.
From MetaRocq.Utils Require Import utils bytestring.
Import ListNotations.
Local Open Scope N_scope.

Definition scalar (n : N) : bool :=
 (n <? 1114112) && ((n <? 55296) || (57343 <? n)).

Definition encode_scalar (n : N) : list N :=
 if n <? 128 then [n] else
 if n <? 2048 then [192 + n / 64; 128 + n mod 64] else
 if n <? 65536 then [224 + n / 4096; 128 + (n / 64) mod 64; 128 + n mod 64] else
 [240 + n / 262144; 128 + (n / 4096) mod 64;
  128 + (n / 64) mod 64; 128 + n mod 64].
Definition encode (points : list N) : list N := flat_map encode_scalar points.

Fixpoint decode_raw (bytes : list N) : option (list N) :=
 match bytes with
 | [] => Some []
 | a :: rest =>
   if a <? 128 then option_map (cons a) (decode_raw rest) else
   if a <? 224 then match rest with
     | b :: tail => option_map (cons ((a mod 32) * 64 + b mod 64)) (decode_raw tail)
     | _ => None end else
   if a <? 240 then match rest with
     | b :: c :: tail => option_map (cons ((a mod 16) * 4096 + (b mod 64) * 64 + c mod 64)) (decode_raw tail)
     | _ => None end else match rest with
     | b :: c :: d :: tail => option_map (cons ((a mod 8) * 262144 + (b mod 64) * 4096 + (c mod 64) * 64 + d mod 64)) (decode_raw tail)
     | _ => None end
 end.

Fixpoint bytes_eqb (a b : list N) : bool :=
 match a,b with
 | [],[] => true
 | x::xs,y::ys => N.eqb x y && bytes_eqb xs ys
 | _,_ => false end.
Lemma bytes_eqb_spec a b : bytes_eqb a b = true <-> a = b.
Proof.
 induction a as [|x xs IH] in b |- *; destruct b as [|y ys]; cbn; try tauto; try (split; discriminate).
 rewrite andb_true_iff, N.eqb_eq, IH. split; [intros [-> ->];reflexivity|intros [= -> ->];tauto].
Qed.

(* The bytes of a primitive string, read from the last index down with a
   machine index.  [PrimStringAxioms.to_list] converts every index from a
   unary number, which is quadratic in the length; [bytes_of_primitive_exact]
   states that the result is the same. *)
Fixpoint primitive_bytes_from (s : PrimString.string) (count : nat) (index : int) (acc : list N) : list N :=
 match count with
 | O => acc
 | S count => let previous := Uint63.sub index 1 in
   primitive_bytes_from s count previous (Z.to_N (Uint63.to_Z (PrimString.get s previous)) :: acc)
 end.
Definition bytes_of_primitive (s : PrimString.string) : list N :=
 primitive_bytes_from s (Z.to_nat (Uint63.to_Z (PrimString.length s))) (PrimString.length s) [].

Lemma index_predecessor n : Uint63.sub (Uint63.of_Z (Z.of_nat (S n))) 1 = Uint63.of_Z (Z.of_nat n).
Proof.
 apply Uint63.to_Z_inj. rewrite Uint63.sub_spec, !Uint63.of_Z_spec, Uint63.to_Z_1.
 rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.
Lemma primitive_bytes_from_exact s count acc :
 primitive_bytes_from s count (Uint63.of_Z (Z.of_nat count)) acc =
 map (fun c => Z.to_N (Uint63.to_Z c))
  (map (fun i => PrimString.get s (Uint63.of_Z (Z.of_nat i))) (seq 0 count)) ++ acc.
Proof.
 revert acc. induction count as [|count IH]; intros acc; [reflexivity|].
 cbn [primitive_bytes_from]. cbv zeta. rewrite index_predecessor, IH, seq_S, !map_app, <- app_assoc.
 reflexivity.
Qed.
Lemma bytes_of_primitive_exact s :
 bytes_of_primitive s = map (fun c => Z.to_N (Uint63.to_Z c)) (PrimStringAxioms.to_list s).
Proof.
 unfold bytes_of_primitive, PrimStringAxioms.to_list.
 pose proof (Uint63.to_Z_bounded (PrimString.length s)) as bounded.
 rewrite <- (Uint63.of_to_Z (PrimString.length s)) at 2.
 rewrite <- (Z2Nat.id (Uint63.to_Z (PrimString.length s))) at 2 by lia.
 rewrite primitive_bytes_from_exact, app_nil_r. reflexivity.
Qed.
Definition bytes_of_source (s : String.t) : list N := map Byte.to_N (String.print s).
Definition primitive_payload (s : String.t) : option PrimString.string :=
 let bytes := bytes_of_source s in
 if (Z.of_nat (List.length bytes) <=? Uint63.to_Z PrimString.max_length)%Z then
 let p := PrimStringAxioms.of_list (map (fun b => Uint63.of_Z (Z.of_N b)) bytes) in
 if bytes_eqb (bytes_of_primitive p) bytes then Some p else None
 else None.
Definition decode (s : PrimString.string) : option (list N) :=
 let bytes := bytes_of_primitive s in
 match decode_raw bytes with
 | Some points => if forallb scalar points && bytes_eqb (encode points) bytes
                  then Some points else None
 | None => None end.

Definition literal_payload (s : PrimString.string) : option (list NatLit.natlit) :=
 option_map (List.map NatLit.of_N) (decode s).

Lemma primitive_payload_exact source payload :
 primitive_payload source = Some payload -> bytes_of_primitive payload = bytes_of_source source.
Proof.
 unfold primitive_payload. destruct Z.leb; [|discriminate].
 destruct bytes_eqb eqn:same; [|discriminate].
 intros [= <-]. now apply bytes_eqb_spec.
Qed.
Lemma decode_correct payload points : decode payload = Some points ->
 Forall (fun n => n < 1114112 /\ (n < 55296 \/ 57343 < n)) points /\
 encode points = bytes_of_primitive payload.
Proof.
 unfold decode. destruct decode_raw as [xs|]; [|discriminate].
 destruct (_ && _) eqn:valid; [|discriminate]. intros [= <-].
 apply andb_true_iff in valid as [scalars bytes]. split.
 - apply Forall_forall. intros n inside.
   apply forallb_forall with (x := n) in scalars; [|exact inside].
   unfold scalar in scalars. rewrite andb_true_iff, orb_true_iff, !N.ltb_lt in scalars. exact scalars.
 - now apply bytes_eqb_spec.
Qed.
Corollary source_decode_exact source payload points :
 primitive_payload source = Some payload -> decode payload = Some points ->
 encode points = bytes_of_source source.
Proof. intros packed decoded. rewrite <- (primitive_payload_exact _ _ packed). exact (proj2 (decode_correct _ _ decoded)). Qed.
