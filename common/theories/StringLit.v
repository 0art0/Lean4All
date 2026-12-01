(* Distributed under the terms of the MIT license. *)
(** * String literals

    The data a string literal node carries besides its payload. Lean's kernel
    stores a string literal as its UTF-8 text and reads it, when it has to,
    as [String.ofList [Char.ofNat c1; ...; Char.ofNat cn]] where the [ci] are
    the code points ([string_lit_to_constructor] in [type_checker.cpp]). The
    node names every global its expansion mentions, so that the expansion is
    a function of the node.

    [string_names] is shared by the Template and PCUIC nodes. The PCUIC node
    also carries the annotated expansion itself, whose annotations the
    Template node, whose applications carry none, does not need. The payload
    is the list of code points, as natural number literals. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames Reflect.
From MetaRocq.Common Require NatLit.

Record string_names := {
  sn_string : inductive;   (** [String] *)
  sn_char : inductive;     (** [Char] *)
  sn_list : inductive;     (** [List] *)
  sn_list_univ : Instance.t; (** the instance of [List] at [Char] *)
  sn_nat : kername;        (** the block of [Nat], as in [tNat] *)
  sn_of_list : kername;    (** [String.ofList : List Char -> String] *)
  sn_of_nat : kername      (** [Char.ofNat : Nat -> Char] *)
}.

Definition string_names_tuple (n : string_names) :=
  (n.(sn_string), n.(sn_char), n.(sn_list), n.(sn_list_univ), n.(sn_nat),
   n.(sn_of_list), n.(sn_of_nat)).

Lemma string_names_tuple_inj n n' :
  string_names_tuple n = string_names_tuple n' -> n = n'.
Proof. destruct n, n'; cbn; now intros [= -> -> -> -> -> -> ->]. Qed.

#[global, program] Instance reflect_string_names : ReflectEq string_names := {
  eqb n n' := eqb (string_names_tuple n) (string_names_tuple n') }.
Next Obligation.
  destruct (eqb_spec (string_names_tuple x) (string_names_tuple y)) as [e|ne]; constructor.
  - now apply string_names_tuple_inj.
  - intros ->. now apply ne.
Qed.

(** A payload is the list of the literal's code points. *)
Definition string_payload := list NatLit.natlit.

(** The blocks a literal names: those of its type and of its expansion.
    The occurrence tests read them besides the expansion, so that renaming
    blocks a literal does not mention leaves its names alone. *)
Definition string_names_blocks (n : string_names) : list kername :=
  [n.(sn_string).(inductive_mind); n.(sn_list).(inductive_mind);
   n.(sn_char).(inductive_mind); n.(sn_nat)].

(** The inductive types the names designate; [Nat] is the first block of
    its declaration, as at [tNat]. *)
Definition string_names_inductives (n : string_names) : list inductive :=
  [n.(sn_string); n.(sn_list); n.(sn_char); mkInd n.(sn_nat) 0].

Lemma string_names_blocks_inductives n :
  string_names_blocks n = map inductive_mind (string_names_inductives n).
Proof. reflexivity. Qed.

(** The universes of the names: the instance of [List].  A typed literal is
    ground, so universe substitution leaves the node unchanged. *)
Definition closedu_string (k : nat) (n : string_names) : bool :=
  closedu_instance k n.(sn_list_univ).
