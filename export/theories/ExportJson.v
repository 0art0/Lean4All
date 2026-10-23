(* Distributed under the terms of the MIT license. *)
(** * Export format: JSON values

    The export format is NDJSON as written by lean4export 3.1: one JSON
    value per line.  This file defines JSON values over [bytestring], a
    printer that agrees byte for byte with [Lean.Json.compress], a lenient
    parser, and line-at-a-time printing and parsing.

    - Values: [json].  Numbers are nonnegative integers ([N]).  Objects
      keep their keys in the given order and may repeat keys; the codecs
      of [ExportJsonCodec] print keys sorted and read the first occurrence.
    - Printing is compact (no whitespace) and prints keys as given.
      Strings are escaped exactly like [Lean.Json.compress] (Lean 4
      v4.34.1, [src/lean/Lean/Data/Json/Printer.lean], [escapeAux]): the
      double quote (0x22) and the backslash get a backslash, LF and CR
      become [\n] and [\r], every other byte below 0x20 becomes [\u00xx]
      with lowercase hex digits (so TAB is [\u0009]), and every byte from
      0x20 on, including 0x7f and the bytes of UTF-8 sequences, is printed
      raw.  Strings are byte strings: bytes that are not UTF-8 are printed
      raw too.  The examples at the end are the output of [lean --run].
    - Parsing is more lenient than printing: whitespace (space, TAB, LF,
      CR) around tokens; all JSON escapes, [\uXXXX] with hex digits of
      either case, decoded to UTF-8, including surrogate pairs; lone
      surrogates are rejected, and so are raw bytes below 0x20 inside a
      string.  A number is a sequence of decimal digits (leading zeros are
      accepted); there are no fractions, exponents or negative numbers.
      [parse_json] stops right after the value.
    - Lines: [print_line j rest] is [j] and a newline in front of [rest];
      [parse_line] reads a value, optional blanks (space, TAB, CR) and a
      newline (or the end of the input), so CRLF files are read too;
      [parse_lines] reads lines up to the end of the input and skips blank
      lines.

    Main results: [parse_print_json], [parse_print_line],
    [parse_print_lines] and [parse_lines_print_lines_parse].

    Extraction.  The printer writes into a reversed accumulator: it is
    tail recursive except in the nesting depth of the value, and the line
    printer [print_lines] is tail recursive in the number of lines.  The
    value parser recurses in the nesting depth only (the elements of
    arrays and objects are read by tail calls); the lexers of strings,
    numbers and whitespace and [parse_lines] are tail recursive.  The
    parsers use their input string as fuel (one byte per call), so no
    unary [nat] is ever built.  The exception is the conversion of a
    digit sequence to [N] ([N.of_uint]), whose binary arithmetic recurses
    in the number of bits: a number with hundreds of thousands of digits
    overflows the stack.  The proofs are about the prepend-style
    specifications [print_json_spec] and [escape_string_spec], which the
    printers are shown to agree with ([print_json_eq], [escape_string_eq],
    [print_lines_spec]).

    The measure of the parsers is the input string itself, not a unary
    number; [escape_string] prints the quotes too, which is what makes
    [unescape_escape] hold for every [rest]; [print_lines] is the
    tail-recursive version of [fold_right print_line ""], see
    [print_lines_spec]. *)
From Stdlib Require Import List NArith Decimal DecimalN Bool Lia.
From MetaRocq.Utils Require Import bytestring ByteCompare.
Import ListNotations.
Local Open Scope bs_scope.

#[warnings="-register-all"]
Inductive json : Set :=
| JNull
| JBool (b : bool)
| JNum (n : N)
| JStr (s : string)
| JArr (l : list json)
| JObj (kvs : list (string * json)).

(** Induction with hypotheses for the elements of arrays and objects. *)
Definition json_ind' (P : json -> Prop) (hnull : P JNull) (hbool : forall b, P (JBool b))
  (hnum : forall n, P (JNum n)) (hstr : forall s, P (JStr s))
  (harr : forall l, Forall P l -> P (JArr l))
  (hobj : forall kvs, Forall (fun kv => P (snd kv)) kvs -> P (JObj kvs)) : forall j, P j :=
  fix go j :=
    match j with
    | JNull => hnull
    | JBool b => hbool b
    | JNum n => hnum n
    | JStr s => hstr s
    | JArr l =>
      harr l ((fix gol l : Forall P l :=
                 match l with
                 | [] => Forall_nil _
                 | j :: l => Forall_cons _ (go j) (gol l)
                 end) l)
    | JObj kvs =>
      hobj kvs ((fix gok kvs : Forall (fun kv => P (snd kv)) kvs :=
                   match kvs with
                   | [] => Forall_nil _
                   | (k, j) :: kvs => @Forall_cons _ (fun kv => P (snd kv)) (k, j) _ (go j) (gok kvs)
                   end) kvs)
    end.

(** ** Bytes *)

Lemma byte_eqb_refl b : ByteCompare.eqb b b = true.
Proof. unfold ByteCompare.eqb. apply N.eqb_refl. Qed.

(** JSON whitespace: space, TAB, LF, CR.  These two are tested on every
    byte between tokens, so they match on the byte directly. *)
Definition is_ws (b : Byte.byte) : bool :=
  match b with
  | Byte.x20 | Byte.x0a | Byte.x0d | Byte.x09 => true
  | _ => false
  end.

(** Blanks: whitespace other than the newline. *)
Definition is_blank (b : Byte.byte) : bool :=
  match b with
  | Byte.x20 | Byte.x0d | Byte.x09 => true
  | _ => false
  end.

Definition digit_of_byte (b : Byte.byte) : option (uint -> uint) :=
  match b with
  | Byte.x30 => Some D0 | Byte.x31 => Some D1
  | Byte.x32 => Some D2 | Byte.x33 => Some D3
  | Byte.x34 => Some D4 | Byte.x35 => Some D5
  | Byte.x36 => Some D6 | Byte.x37 => Some D7
  | Byte.x38 => Some D8 | Byte.x39 => Some D9
  | _ => None
  end.

Definition byte_of_N (n : N) : Byte.byte :=
  match Byte.of_N n with Some b => b | None => Byte.x00 end.

(** Lowercase hex digit of [n < 16]. *)
Definition hex_digit (n : N) : Byte.byte :=
  if (n <? 10)%N then byte_of_N (48 + n) else byte_of_N (87 + n).

Definition hex_val (b : Byte.byte) : option N :=
  let n := Byte.to_N b in
  if (48 <=? n)%N && (n <=? 57)%N then Some (n - 48)%N
  else if (97 <=? n)%N && (n <=? 102)%N then Some (n - 87)%N
  else if (65 <=? n)%N && (n <=? 70)%N then Some (n - 55)%N
  else None.

(** [String.rev rest acc] is the bytes of [acc], reversed, in front of
    [rest]: the printers below build their output reversed in [acc]. *)
Lemma rev_push s rest acc : String.rev rest (String.rev acc s) = String.rev (s ++ rest) acc.
Proof. induction s as [|b s ih] in acc |- *; cbn; [reflexivity|apply ih]. Qed.

Lemma rev_app_rest acc l rest : String.rev (l ++ rest) acc = String.rev l acc ++ rest.
Proof. induction acc as [|b acc ih] in l |- *; cbn; [reflexivity|apply (ih (String.String b l))]. Qed.

Lemma length_app (s t : string) : String.length (s ++ t) = String.length s + String.length t.
Proof. induction s; cbn; congruence. Qed.

(** ** Escaping *)

(** The escape of one byte, as [escapeAux] in Lean's [Printer.lean]. *)
Definition escape_byte (b : Byte.byte) (rest : string) : string :=
  if ByteCompare.eqb b Byte.x22 then String.String Byte.x5c (String.String Byte.x22 rest)
  else if ByteCompare.eqb b Byte.x5c then String.String Byte.x5c (String.String Byte.x5c rest)
  else if ByteCompare.eqb b Byte.x0a then String.String Byte.x5c (String.String Byte.x6e rest)
  else if ByteCompare.eqb b Byte.x0d then String.String Byte.x5c (String.String Byte.x72 rest)
  else if (Byte.to_N b <? 32)%N then
    String.String Byte.x5c (String.String Byte.x75 (String.String Byte.x30 (String.String Byte.x30
      (String.String (hex_digit (Byte.to_N b / 16)) (String.String (hex_digit (Byte.to_N b mod 16)) rest)))))
  else String.String b rest.

Fixpoint escape_chars (s : string) (rest : string) : string :=
  match s with
  | String.EmptyString => rest
  | String.String b s => escape_byte b (escape_chars s rest)
  end.

(** The string literal of [s], quotes included, in front of [rest]. *)
Definition escape_string_spec (s : string) (rest : string) : string :=
  String.String Byte.x22 (escape_chars s (String.String Byte.x22 rest)).

(** The escape of [s] pushed onto the reversed accumulator [acc]. *)
Fixpoint escape_rev (s : string) (acc : string) : string :=
  match s with
  | String.EmptyString => acc
  | String.String b s => escape_rev s (String.rev acc (escape_byte b String.EmptyString))
  end.

Definition escape_string (s : string) (rest : string) : string :=
  String.rev rest (String.String Byte.x22 (escape_rev s (String.String Byte.x22 String.EmptyString))).

Lemma escape_byte_app b rest : escape_byte b rest = escape_byte b String.EmptyString ++ rest.
Proof. destruct b; reflexivity. Qed.

Lemma escape_rev_spec s rest acc :
  String.rev rest (escape_rev s acc) = String.rev (escape_chars s rest) acc.
Proof.
  induction s as [|b s ih] in acc |- *; cbn; [reflexivity|].
  rewrite ih, rev_push, <- escape_byte_app. reflexivity.
Qed.

Lemma escape_string_eq s rest : escape_string s rest = escape_string_spec s rest.
Proof. unfold escape_string. cbn. rewrite escape_rev_spec. reflexivity. Qed.

(** ** Printing *)

Fixpoint print_uint (u : uint) (rest : string) : string :=
  match u with
  | Nil => rest
  | D0 u => String.String Byte.x30 (print_uint u rest)
  | D1 u => String.String Byte.x31 (print_uint u rest)
  | D2 u => String.String Byte.x32 (print_uint u rest)
  | D3 u => String.String Byte.x33 (print_uint u rest)
  | D4 u => String.String Byte.x34 (print_uint u rest)
  | D5 u => String.String Byte.x35 (print_uint u rest)
  | D6 u => String.String Byte.x36 (print_uint u rest)
  | D7 u => String.String Byte.x37 (print_uint u rest)
  | D8 u => String.String Byte.x38 (print_uint u rest)
  | D9 u => String.String Byte.x39 (print_uint u rest)
  end.

Definition print_N (n : N) (rest : string) : string := print_uint (N.to_uint n) rest.

(** The elements of an array after the first: [,v] each, then [\]]. *)
Fixpoint print_elems (p : json -> string -> string) (l : list json) (rest : string) : string :=
  match l with
  | [] => String.String Byte.x5d rest
  | j :: l => String.String Byte.x2c (p j (print_elems p l rest))
  end.

(** The members of an object after the first: [,"k":v] each, then [}]. *)
Fixpoint print_members (p : json -> string -> string) (kvs : list (string * json)) (rest : string) :
  string :=
  match kvs with
  | [] => String.String Byte.x7d rest
  | (k, j) :: kvs =>
    String.String Byte.x2c (escape_string_spec k (String.String Byte.x3a (p j (print_members p kvs rest))))
  end.

(** The specification of the printer: [j] in front of [rest]. *)
Fixpoint print_json_spec (j : json) (rest : string) : string :=
  match j with
  | JNull => "null" ++ rest
  | JBool true => "true" ++ rest
  | JBool false => "false" ++ rest
  | JNum n => print_N n rest
  | JStr s => escape_string_spec s rest
  | JArr [] => "[]" ++ rest
  | JArr (j :: l) =>
    (* [print_elems print_json_spec l rest], inlined: the guard checker
       rejects the recursive function as an argument here; see
       [print_json_spec_arr] and [print_json_spec_obj]. *)
    String.String Byte.x5b (print_json_spec j
      ((fix go l :=
          match l with
          | [] => String.String Byte.x5d rest
          | j :: l => String.String Byte.x2c (print_json_spec j (go l))
          end) l))
  | JObj [] => "{}" ++ rest
  | JObj ((k, j) :: kvs) =>
    String.String Byte.x7b (escape_string_spec k
      (String.String Byte.x3a (print_json_spec j
        ((fix go kvs :=
            match kvs with
            | [] => String.String Byte.x7d rest
            | (k, j) :: kvs =>
              String.String Byte.x2c (escape_string_spec k (String.String Byte.x3a (print_json_spec j (go kvs))))
            end) kvs))))
  end.

Lemma print_json_spec_arr j l rest :
  print_json_spec (JArr (j :: l)) rest =
  String.String Byte.x5b (print_json_spec j (print_elems print_json_spec l rest)).
Proof.
  cbn [print_json_spec]. do 2 f_equal.
  induction l as [|j' l ih]; [reflexivity|]. cbn [print_elems]. now rewrite <- ih.
Qed.

Lemma print_json_spec_obj k j kvs rest :
  print_json_spec (JObj ((k, j) :: kvs)) rest =
  String.String Byte.x7b (escape_string_spec k
    (String.String Byte.x3a (print_json_spec j (print_members print_json_spec kvs rest)))).
Proof.
  cbn [print_json_spec]. do 4 f_equal.
  induction kvs as [|[k' j'] kvs ih]; [reflexivity|]. cbn [print_members]. now rewrite <- ih.
Qed.

(** The implementation: [pj j acc] pushes [j] onto the reversed
    accumulator [acc]. *)
Fixpoint pj_elems (p : json -> string -> string) (l : list json) (acc : string) : string :=
  match l with
  | [] => acc
  | j :: l => pj_elems p l (p j (String.String Byte.x2c acc))
  end.

Fixpoint pj_members (p : json -> string -> string) (kvs : list (string * json)) (acc : string) : string :=
  match kvs with
  | [] => acc
  | (k, j) :: kvs =>
    pj_members p kvs (p j (String.String Byte.x3a (String.String Byte.x22
      (escape_rev k (String.String Byte.x22 (String.String Byte.x2c acc))))))
  end.

Fixpoint pj (j : json) (acc : string) : string :=
  match j with
  | JNull => String.rev acc "null"
  | JBool true => String.rev acc "true"
  | JBool false => String.rev acc "false"
  | JNum n => String.rev acc (print_N n String.EmptyString)
  | JStr s => String.String Byte.x22 (escape_rev s (String.String Byte.x22 acc))
  | JArr [] => String.rev acc "[]"
  | JArr (j :: l) => String.String Byte.x5d (pj_elems pj l (pj j (String.String Byte.x5b acc)))
  | JObj [] => String.rev acc "{}"
  | JObj ((k, j) :: kvs) =>
    String.String Byte.x7d (pj_members pj kvs (pj j (String.String Byte.x3a (String.String Byte.x22
      (escape_rev k (String.String Byte.x22 (String.String Byte.x7b acc)))))))
  end.

Definition print_json (j : json) (rest : string) : string := String.rev rest (pj j String.EmptyString).

Definition print_line (j : json) (rest : string) : string := print_json j (String.String Byte.x0a rest).

(** One line per value; tail recursive in the number of lines. *)
Definition print_lines (js : list json) : string :=
  fold_left (fun acc j => print_line j acc) (List.rev' js) String.EmptyString.

(** *** The printer agrees with its specification *)

Lemma print_uint_app u rest : print_uint u rest = print_uint u String.EmptyString ++ rest.
Proof. induction u; cbn; try rewrite IHu; reflexivity. Qed.

Lemma pj_spec j : forall rest acc, String.rev rest (pj j acc) = String.rev (print_json_spec j rest) acc.
Proof.
  induction j as [| [] | n | s | l hl | kvs hkvs] using json_ind'; intros rest acc.
  1-3: cbn [pj print_json_spec]; apply rev_push.
  - cbn [pj print_json_spec]. rewrite rev_push. unfold print_N. now rewrite <- print_uint_app.
  - cbn [pj print_json_spec String.rev]. rewrite escape_rev_spec. reflexivity.
  - destruct l as [|j l]; [cbn [pj print_json_spec]; apply rev_push|].
    rewrite print_json_spec_arr. inversion hl as [|? ? hj hl']; subst. cbn [pj].
    enough (forall l acc rest, Forall (fun j => forall rest acc,
              String.rev rest (pj j acc) = String.rev (print_json_spec j rest) acc) l ->
              String.rev rest (String.String Byte.x5d (pj_elems pj l acc)) =
              String.rev (print_elems print_json_spec l rest) acc) as h.
    { rewrite h by exact hl'. rewrite hj. reflexivity. }
    clear. induction l as [|j l ih]; intros acc rest h; [reflexivity|].
    inversion h as [|? ? hj hl]; subst. cbn [pj_elems print_elems].
    rewrite ih by exact hl. rewrite hj. reflexivity.
  - destruct kvs as [|[k j] kvs]; [cbn [pj print_json_spec]; apply rev_push|].
    rewrite print_json_spec_obj. inversion hkvs as [|? ? hj hkvs']; subst. cbn [pj snd] in *.
    enough (forall kvs acc rest, Forall (fun kv => forall rest acc,
              String.rev rest (pj (snd kv) acc) = String.rev (print_json_spec (snd kv) rest) acc) kvs ->
              String.rev rest (String.String Byte.x7d (pj_members pj kvs acc)) =
              String.rev (print_members print_json_spec kvs rest) acc)
      as h.
    { rewrite h by exact hkvs'. rewrite hj. cbn [String.rev]. rewrite escape_rev_spec. reflexivity. }
    clear. induction kvs as [|[k j] kvs ih]; intros acc rest h; [reflexivity|].
    inversion h as [|? ? hj hkvs]; subst. cbn [snd] in hj. cbn [pj_members print_members].
    rewrite ih by exact hkvs. rewrite hj. cbn [String.rev]. rewrite escape_rev_spec. reflexivity.
Qed.

Lemma print_json_eq j rest : print_json j rest = print_json_spec j rest.
Proof. unfold print_json. rewrite pj_spec. reflexivity. Qed.

(** Printers only prepend, so a line can be printed once and appended. *)
Lemma print_json_app j l rest : print_json j (l ++ rest) = print_json j l ++ rest.
Proof. unfold print_json. apply rev_app_rest. Qed.

Lemma print_line_app j l rest : print_line j (l ++ rest) = print_line j l ++ rest.
Proof. unfold print_line. apply (print_json_app j (String.String Byte.x0a l)). Qed.

Lemma print_lines_spec js : print_lines js = fold_right print_line String.EmptyString js.
Proof.
  unfold print_lines, List.rev'. rewrite <- List.rev_alt.
  rewrite <- List.fold_left_rev_right, List.rev_involutive. reflexivity.
Qed.

Lemma print_json_spec_app j l rest : print_json_spec j (l ++ rest) = print_json_spec j l ++ rest.
Proof. rewrite <- !print_json_eq. apply print_json_app. Qed.

(** ** Parsing *)

Fixpoint skip_ws (s : string) : string :=
  match s with
  | String.String b s' => if is_ws b then skip_ws s' else s
  | String.EmptyString => s
  end.

Fixpoint skip_blank (s : string) : string :=
  match s with
  | String.String b s' => if is_blank b then skip_blank s' else s
  | String.EmptyString => s
  end.

(** [lit] in front of [s]: the rest. *)
Fixpoint expect_lit (lit : string) (s : string) : option string :=
  match lit with
  | String.EmptyString => Some s
  | String.String c lit =>
    match s with
    | String.String c' s => if ByteCompare.eqb c c' then expect_lit lit s else None
    | String.EmptyString => None
    end
  end.

(** Digits, collected in reverse into [r]. *)
Fixpoint lex_digits (s : string) (r : uint) : uint * string :=
  match s with
  | String.String b s' =>
    match digit_of_byte b with
    | Some d => lex_digits s' (d r)
    | None => (r, s)
    end
  | String.EmptyString => (r, s)
  end.

Definition parse_number (s : string) : json * string :=
  let '(r, s) := lex_digits s Nil in (JNum (N.of_uint (Decimal.rev r)), s).

(** *** Strings *)

Definition hex4 (h1 h2 h3 h4 : Byte.byte) : option N :=
  match hex_val h1, hex_val h2, hex_val h3, hex_val h4 with
  | Some a, Some b, Some c, Some d => Some (a * 4096 + b * 256 + c * 16 + d)%N
  | _, _, _, _ => None
  end.

(** The UTF-8 encoding of the code point [c] pushed onto [acc]. *)
Definition push_utf8 (c : N) (acc : string) : string :=
  if (c <? 128)%N then String.String (byte_of_N c) acc
  else if (c <? 2048)%N then
    String.String (byte_of_N (128 + c mod 64)) (String.String (byte_of_N (192 + c / 64)) acc)
  else if (c <? 65536)%N then
    String.String (byte_of_N (128 + c mod 64)) (String.String (byte_of_N (128 + (c / 64) mod 64))
      (String.String (byte_of_N (224 + c / 4096)) acc))
  else
    String.String (byte_of_N (128 + c mod 64)) (String.String (byte_of_N (128 + (c / 64) mod 64))
      (String.String (byte_of_N (128 + (c / 4096) mod 64)) (String.String (byte_of_N (240 + c / 262144)) acc))).

(** The byte of a one-letter escape [\e]. *)
Definition simple_escape (e : Byte.byte) : option Byte.byte :=
  if ByteCompare.eqb e Byte.x22 then Some Byte.x22
  else if ByteCompare.eqb e Byte.x5c then Some Byte.x5c
  else if ByteCompare.eqb e Byte.x2f then Some Byte.x2f
  else if ByteCompare.eqb e Byte.x62 then Some Byte.x08
  else if ByteCompare.eqb e Byte.x66 then Some Byte.x0c
  else if ByteCompare.eqb e Byte.x6e then Some Byte.x0a
  else if ByteCompare.eqb e Byte.x72 then Some Byte.x0d
  else if ByteCompare.eqb e Byte.x74 then Some Byte.x09
  else None.

(** The body of a string literal, up to and including the closing quote;
    the bytes read so far are reversed in [acc].  Structural (and tail
    recursive) on [s]. *)
Fixpoint unescape_aux (s : string) (acc : string) : option (string * string) :=
  match s with
  | String.EmptyString => None
  | String.String b s =>
    if ByteCompare.eqb b Byte.x22 then Some (String.rev String.EmptyString acc, s)
    else if ByteCompare.eqb b Byte.x5c then
      match s with
      | String.String e s =>
        if ByteCompare.eqb e Byte.x75 then
          match s with
          | String.String h1 (String.String h2 (String.String h3 (String.String h4 s))) =>
            match hex4 h1 h2 h3 h4 with
            | Some c =>
              if (c <? 55296)%N || (57343 <? c)%N then unescape_aux s (push_utf8 c acc)
              else if (c <? 56320)%N then
                (* a high surrogate, which must be followed by a low one *)
                match s with
                | String.String b1 (String.String b2
                    (String.String k1 (String.String k2 (String.String k3 (String.String k4 s))))) =>
                  if ByteCompare.eqb b1 Byte.x5c && ByteCompare.eqb b2 Byte.x75 then
                    match hex4 k1 k2 k3 k4 with
                    | Some d =>
                      if (56320 <=? d)%N && (d <=? 57343)%N then
                        unescape_aux s (push_utf8 (65536 + (c - 55296) * 1024 + (d - 56320)) acc)
                      else None
                    | None => None
                    end
                  else None
                | _ => None
                end
              else None
            | None => None
            end
          | _ => None
          end
        else
          match simple_escape e with
          | Some b => unescape_aux s (String.String b acc)
          | None => None
          end
      | String.EmptyString => None
      end
    else if (Byte.to_N b <? 32)%N then None
    else unescape_aux s (String.String b acc)
  end.

(** A string literal: the string and the rest after the closing quote. *)
Definition unescape (s : string) : option (string * string) :=
  match s with
  | String.String b s => if ByteCompare.eqb b Byte.x22 then unescape_aux s String.EmptyString else None
  | String.EmptyString => None
  end.

(** *** Values

    The first argument is fuel: every call peels one byte off it, and
    [parse_json] starts with the input itself, which is enough because
    every call consumes at least one byte of the input before the next one
    on the same branch.  The elements of arrays and objects are read by
    tail calls of [parse_elems] and [parse_members]. *)
Fixpoint parse_value (fuel s : string) {struct fuel} : option (json * string) :=
  match fuel with
  | String.EmptyString => None
  | String.String _ fuel =>
    match skip_ws s with
    | String.EmptyString => None
    | String.String b s' as s =>
      match digit_of_byte b with
      | Some _ => Some (parse_number s)
      | None =>
        if ByteCompare.eqb b Byte.x22 then
          match unescape s with
          | Some (str, s) => Some (JStr str, s)
          | None => None
          end
        else if ByteCompare.eqb b Byte.x5b then
          match skip_ws s' with
          | String.String c s'' =>
            if ByteCompare.eqb c Byte.x5d then Some (JArr [], s'') else parse_elems fuel s' []
          | String.EmptyString => None
          end
        else if ByteCompare.eqb b Byte.x7b then
          match skip_ws s' with
          | String.String c s'' =>
            if ByteCompare.eqb c Byte.x7d then Some (JObj [], s'') else parse_members fuel s' []
          | String.EmptyString => None
          end
        else if ByteCompare.eqb b Byte.x6e then
          option_map (fun s => (JNull, s)) (expect_lit "ull" s')
        else if ByteCompare.eqb b Byte.x74 then
          option_map (fun s => (JBool true, s)) (expect_lit "rue" s')
        else if ByteCompare.eqb b Byte.x66 then
          option_map (fun s => (JBool false, s)) (expect_lit "alse" s')
        else None
      end
    end
  end

(** [v (, v)* \]]; the elements read so far are reversed in [acc]. *)
with parse_elems (fuel s : string) (acc : list json) {struct fuel} : option (json * string) :=
  match fuel with
  | String.EmptyString => None
  | String.String _ fuel =>
    match parse_value fuel s with
    | Some (v, s) =>
      match skip_ws s with
      | String.String c s =>
        if ByteCompare.eqb c Byte.x2c then parse_elems fuel s (v :: acc)
        else if ByteCompare.eqb c Byte.x5d then Some (JArr (List.rev' (v :: acc)), s)
        else None
      | String.EmptyString => None
      end
    | None => None
    end
  end

(** ["k" : v (, "k" : v)* }]; the members read so far are reversed in [acc]. *)
with parse_members (fuel s : string) (acc : list (string * json)) {struct fuel} :
  option (json * string) :=
  match fuel with
  | String.EmptyString => None
  | String.String _ fuel =>
    match unescape (skip_ws s) with
    | Some (k, s) =>
      match skip_ws s with
      | String.String c s =>
        if ByteCompare.eqb c Byte.x3a then
          match parse_value fuel s with
          | Some (v, s) =>
            match skip_ws s with
            | String.String c s =>
              if ByteCompare.eqb c Byte.x2c then parse_members fuel s ((k, v) :: acc)
              else if ByteCompare.eqb c Byte.x7d then Some (JObj (List.rev' ((k, v) :: acc)), s)
              else None
            | String.EmptyString => None
            end
          | None => None
          end
        else None
      | String.EmptyString => None
      end
    | None => None
    end
  end.

(** A value after optional whitespace; the rest starts right after it. *)
Definition parse_json (s : string) : option (json * string) := parse_value s s.

(** A value, optional blanks, and a newline or the end of the input. *)
Definition parse_line (s : string) : option (json * string) :=
  match parse_json s with
  | Some (j, s) =>
    match skip_blank s with
    | String.String c s => if ByteCompare.eqb c Byte.x0a then Some (j, s) else None
    | String.EmptyString => Some (j, String.EmptyString)
    end
  | None => None
  end.

(** Lines up to the end of the input, skipping blank lines; [ticks] is
    fuel, one byte per line. *)
Fixpoint parse_lines_aux (ticks s : string) (acc : list json) {struct ticks} : option (list json) :=
  match skip_ws s with
  | String.EmptyString => Some (List.rev' acc)
  | s =>
    match ticks with
    | String.EmptyString => None
    | String.String _ ticks =>
      match parse_line s with
      | Some (j, s) => parse_lines_aux ticks s (j :: acc)
      | None => None
      end
    end
  end.

Definition parse_lines (s : string) : option (list json) := parse_lines_aux s s [].

(** ** Round trip *)

(** *** Strings *)

Lemma unescape_aux_escape_byte b rest acc :
  unescape_aux (escape_byte b rest) acc = unescape_aux rest (String.String b acc).
Proof. destruct b; reflexivity. Qed.

Lemma unescape_aux_escape_chars s rest acc :
  unescape_aux (escape_chars s (String.String Byte.x22 rest)) acc = Some (String.rev s acc, rest).
Proof.
  induction s as [|b s ih] in acc |- *; cbn [escape_chars]; [reflexivity|].
  rewrite unescape_aux_escape_byte, ih. reflexivity.
Qed.

Lemma unescape_escape s rest : unescape (escape_string s rest) = Some (s, rest).
Proof.
  rewrite escape_string_eq. unfold escape_string_spec. cbn [unescape].
  rewrite byte_eqb_refl, unescape_aux_escape_chars. reflexivity.
Qed.

Lemma unescape_escape_spec s rest : unescape (escape_string_spec s rest) = Some (s, rest).
Proof. rewrite <- escape_string_eq. apply unescape_escape. Qed.

(** *** Numbers *)

(** A string that does not start with a digit. *)
Definition no_digit_head (s : string) : Prop :=
  match s with
  | String.String b _ => digit_of_byte b = None
  | String.EmptyString => True
  end.

Lemma lex_digits_print_uint u rest r :
  no_digit_head rest -> lex_digits (print_uint u rest) r = (Decimal.revapp u r, rest).
Proof.
  intros hr. induction u in r |- *; cbn; try apply IHu.
  destruct rest as [|b rest]; [reflexivity|]. cbn in hr |- *. now rewrite hr.
Qed.

Lemma revapp_revapp u r : Decimal.revapp (Decimal.revapp u r) Nil = Decimal.revapp r u.
Proof. induction u in r |- *; cbn; try apply IHu; reflexivity. Qed.

Lemma print_N_head n rest :
  exists b s d, print_N n rest = String.String b s /\ digit_of_byte b = Some d.
Proof.
  unfold print_N.
  assert (N.to_uint n <> Nil) as hne.
  { intros e. pose proof (DecimalN.Unsigned.of_to n) as h. rewrite e in h.
    cbn in h. destruct n as [|p]; [discriminate|].
    unfold N.to_uint in e. pose proof (DecimalPos.Unsigned.to_uint_nonnil p).
    congruence. }
  destruct (N.to_uint n); [contradiction|..]; cbn; eexists _, _, _; split; reflexivity.
Qed.

Lemma parse_number_print_N n rest :
  no_digit_head rest -> parse_number (print_N n rest) = (JNum n, rest).
Proof.
  intros hr. unfold parse_number, print_N. rewrite lex_digits_print_uint by exact hr.
  unfold Decimal.rev. rewrite revapp_revapp. cbn. now rewrite DecimalN.Unsigned.of_to.
Qed.

(** *** Values *)

(** The first byte of a printed value. *)
Definition value_head (b : Byte.byte) : bool :=
  match digit_of_byte b with
  | Some _ => true
  | None =>
    ByteCompare.eqb b Byte.x22 || ByteCompare.eqb b Byte.x5b || ByteCompare.eqb b Byte.x7b ||
    ByteCompare.eqb b Byte.x6e || ByteCompare.eqb b Byte.x74 || ByteCompare.eqb b Byte.x66
  end.

Lemma print_json_spec_head j rest :
  exists b s, print_json_spec j rest = String.String b s /\ value_head b = true.
Proof.
  destruct j as [|[]|n|s|[]|[|[]]]; cbn [print_json_spec]; try (eexists _, _; split; reflexivity).
  destruct (print_N_head n rest) as (b & s & d & -> & hd). exists b, s. split; [reflexivity|].
  unfold value_head. now rewrite hd.
Qed.

Lemma value_head_not_ws b : value_head b = true -> is_ws b = false.
Proof. destruct b; first [discriminate | reflexivity]. Qed.

Lemma value_head_not_close b :
  value_head b = true -> ByteCompare.eqb b Byte.x5d = false /\ ByteCompare.eqb b Byte.x7d = false.
Proof. destruct b; first [discriminate | split; reflexivity]. Qed.

Lemma skip_ws_value_head b s : value_head b = true -> skip_ws (String.String b s) = String.String b s.
Proof. intros h. cbn. now rewrite (value_head_not_ws b h). Qed.

Definition size (j : json) : nat := String.length (print_json_spec j String.EmptyString).

Lemma length_print_json_spec j rest :
  String.length (print_json_spec j rest) = size j + String.length rest.
Proof. unfold size. rewrite <- length_app, <- print_json_spec_app. reflexivity. Qed.

Lemma size_pos j : 1 <= size j.
Proof.
  unfold size. destruct (print_json_spec_head j String.EmptyString) as (b & s & -> & _). cbn. lia.
Qed.

Lemma print_elems_app p l (hp : forall j l rest, p j (l ++ rest) = p j l ++ rest) l' rest :
  print_elems p l (l' ++ rest) = print_elems p l l' ++ rest.
Proof. induction l as [|j l ih]; cbn; [reflexivity|]. now rewrite ih, hp. Qed.

Lemma print_members_app p kvs (hp : forall j l rest, p j (l ++ rest) = p j l ++ rest) l' rest :
  print_members p kvs (l' ++ rest) = print_members p kvs l' ++ rest.
Proof.
  induction kvs as [|[k j] kvs ih]; cbn; [reflexivity|].
  rewrite ih, hp. unfold escape_string_spec.
  enough (forall s l r, escape_chars s (l ++ r) = escape_chars s l ++ r) as he.
  { now rewrite <- he. }
  clear. induction s as [|b s ih]; intros l r; cbn; [reflexivity|].
  rewrite ih, (escape_byte_app b (escape_chars s l ++ r)), (escape_byte_app b (escape_chars s l)).
  induction (escape_byte b String.EmptyString); cbn; congruence.
Qed.

(** The round trip of a value with enough fuel. *)
Definition parses_back (j : json) : Prop :=
  forall fuel rest, no_digit_head rest -> size j <= String.length fuel ->
  parse_value fuel (print_json_spec j rest) = Some (j, rest).

Lemma rev'_rev {A} (l : list A) : List.rev' l = List.rev l.
Proof. unfold List.rev'. now rewrite <- List.rev_alt. Qed.

Lemma parse_elems_print l :
  Forall parses_back l ->
  forall j0 acc fuel rest, parses_back j0 ->
  String.length (print_json_spec j0 (print_elems print_json_spec l String.EmptyString)) <= String.length fuel ->
  parse_elems fuel (print_json_spec j0 (print_elems print_json_spec l rest)) acc =
  Some (JArr (List.rev acc ++ j0 :: l), rest).
Proof.
  induction 1 as [|j1 l hj1 hl ih]; intros j0 acc fuel rest hj0 hlen;
    rewrite length_print_json_spec in hlen; cbn [print_elems String.length] in hlen |- *;
    (destruct fuel as [|x fuel]; [cbn in hlen; lia|]); cbn [parse_elems String.length] in hlen |- *.
  - rewrite hj0 by (cbn; reflexivity || lia). cbn -[List.rev'].
    rewrite rev'_rev. reflexivity.
  - rewrite hj0 by (cbn; reflexivity || lia). cbn -[parse_elems print_json_spec].
    rewrite ih; [|exact hj1|].
    + cbn. now rewrite <- List.app_assoc.
    + rewrite length_print_json_spec in hlen |- *. lia.
Qed.

Lemma skip_ws_escape s rest : skip_ws (escape_string_spec s rest) = escape_string_spec s rest.
Proof. reflexivity. Qed.

Lemma parse_members_print kvs :
  Forall (fun kv => parses_back (snd kv)) kvs ->
  forall k0 j0 acc fuel rest, parses_back j0 ->
  String.length (escape_string_spec k0 (String.String Byte.x3a
    (print_json_spec j0 (print_members print_json_spec kvs String.EmptyString)))) <= String.length fuel ->
  parse_members fuel (escape_string_spec k0 (String.String Byte.x3a
    (print_json_spec j0 (print_members print_json_spec kvs rest)))) acc =
  Some (JObj (List.rev acc ++ (k0, j0) :: kvs), rest).
Proof.
  assert (forall s r, String.length r <= String.length (escape_string_spec s r)) as hesc.
  { intros s r. unfold escape_string_spec. cbn.
    enough (forall s r, String.length r <= String.length (escape_chars s r)) as h.
    { specialize (h s (String.String Byte.x22 r)). cbn in h. lia. }
    clear. induction s as [|b s ih]; intros r; cbn; [lia|].
    rewrite escape_byte_app, length_app. specialize (ih r). lia. }
  induction 1 as [|[k1 j1] kvs hj1 hkvs ih]; intros k0 j0 acc fuel rest hj0 hlen;
    cbn [print_members] in hlen |- *;
    (destruct fuel as [|x fuel]; [unfold escape_string_spec in hlen; cbn in hlen; lia|]);
    cbn [parse_members]; rewrite skip_ws_escape, unescape_escape_spec;
    cbn -[parse_value parse_members print_json_spec escape_string_spec print_members List.rev'];
    (rewrite hj0; [|cbn; reflexivity|]).
  all: try (match goal with hlen : String.length (escape_string_spec ?k ?r) <= _ |- _ =>
               pose proof (hesc k r) end;
             cbn [String.length] in *; rewrite ?length_print_json_spec in *; cbn [String.length] in *; lia).
  - cbn -[List.rev']. rewrite rev'_rev. reflexivity.
  - cbn -[parse_members escape_string_spec print_json_spec print_members].
    rewrite ih; [cbn; now rewrite <- List.app_assoc|exact hj1|].
    match goal with hlen : String.length (escape_string_spec ?k ?r) <= _ |- _ =>
      pose proof (hesc k r) end.
    cbn [String.length] in *; rewrite ?length_print_json_spec in *; cbn [String.length] in *; lia.
Qed.

Lemma parse_value_print j : parses_back j.
Proof.
  induction j as [| [] | n | s | l hl | kvs hkvs] using json_ind'; intros fuel rest hrest hlen;
    (destruct fuel as [|x fuel]; [match goal with h : size ?j <= _ |- _ => pose proof (size_pos j) end; cbn [String.length] in hlen; lia|]);
    cbn [parse_value].
  1-2: unfold print_json_spec; cbn; destruct rest; reflexivity.
  - cbn [print_json_spec]. unfold print_json_spec; cbn; destruct rest; reflexivity.
  - cbn [print_json_spec]. destruct (print_N_head n rest) as (b & s & d & e & hd).
    rewrite e. cbn [skip_ws].
    replace (is_ws b) with false by (symmetry; apply value_head_not_ws; unfold value_head; now rewrite hd).
    rewrite hd, <- e, parse_number_print_N by exact hrest. reflexivity.
  - cbn [print_json_spec]. unfold escape_string_spec at 1. cbn [skip_ws is_ws]. cbn -[unescape escape_chars].
    fold (escape_string_spec s rest). rewrite unescape_escape_spec. reflexivity.
  - destruct l as [|j0 l].
    + cbn. reflexivity.
    + inversion hl as [|? ? hj0 hl']; subst. rewrite print_json_spec_arr.
      rewrite (skip_ws_value_head Byte.x5b _ eq_refl). cbn -[parse_elems skip_ws].
      destruct (print_json_spec_head j0 (print_elems print_json_spec l rest)) as (b & s & e & hb).
      rewrite e, (skip_ws_value_head b s hb). destruct (value_head_not_close b hb) as [-> _].
      rewrite <- e, parse_elems_print; [reflexivity|exact hl'|exact hj0|].
      unfold size in hlen. rewrite print_json_spec_arr in hlen. cbn [String.length] in hlen. lia.
  - destruct kvs as [|[k0 j0] kvs].
    + cbn. reflexivity.
    + inversion hkvs as [|? ? hj0 hkvs']; subst. cbn [snd] in hj0. rewrite print_json_spec_obj.
      rewrite (skip_ws_value_head Byte.x7b _ eq_refl). cbn -[parse_members skip_ws escape_string_spec].
      rewrite skip_ws_escape. unfold escape_string_spec at 1. cbn -[parse_members].
      fold (escape_string_spec k0 (String.String Byte.x3a (print_json_spec j0
        (print_members print_json_spec kvs rest)))).
      rewrite parse_members_print; [reflexivity|exact hkvs'|exact hj0|].
      unfold size in hlen. rewrite print_json_spec_obj in hlen. cbn [String.length] in hlen. lia.
Qed.

(** *** Main results *)

Definition starts_with_ws_or_newline (s : string) : Prop :=
  match s with
  | String.String b _ => is_ws b = true
  | String.EmptyString => False
  end.

Theorem parse_print_json j rest :
  rest = String.EmptyString \/ starts_with_ws_or_newline rest ->
  parse_json (print_json j rest) = Some (j, rest).
Proof.
  intros hrest. rewrite print_json_eq. unfold parse_json. apply parse_value_print.
  - destruct hrest as [->|h]; [exact I|]. destruct rest as [|b rest]; [contradiction|].
    cbn in h |- *. destruct b; first [discriminate | reflexivity].
  - rewrite length_print_json_spec. lia.
Qed.

Theorem parse_print_line j rest : parse_line (print_line j rest) = Some (j, rest).
Proof.
  unfold parse_line, print_line. rewrite parse_print_json by (right; reflexivity).
  reflexivity.
Qed.

Lemma print_line_head j rest :
  exists b s, print_line j rest = String.String b s /\ is_ws b = false.
Proof.
  unfold print_line. rewrite print_json_eq.
  destruct (print_json_spec_head j (String.String Byte.x0a rest)) as (b & s & -> & hb).
  exists b, s. split; [reflexivity|]. now apply value_head_not_ws.
Qed.

Lemma length_print_line j rest : String.length rest < String.length (print_line j rest).
Proof.
  unfold print_line. rewrite print_json_eq, length_print_json_spec. cbn. lia.
Qed.

Lemma parse_lines_aux_print js ticks acc :
  String.length (fold_right print_line String.EmptyString js) <= String.length ticks ->
  parse_lines_aux ticks (fold_right print_line String.EmptyString js) acc = Some (List.rev acc ++ js)%list.
Proof.
  induction js as [|j js ih] in ticks, acc |- *; intros hlen; cbn [fold_right] in *.
  - destruct ticks; cbn -[List.rev']; rewrite rev'_rev, List.app_nil_r; reflexivity.
  - set (rest := fold_right print_line String.EmptyString js) in *.
    pose proof (length_print_line j rest) as hl.
    destruct ticks as [|x ticks]; [cbn in hlen; lia|].
    destruct (print_line_head j rest) as (b & s & e & hb).
    cbn [parse_lines_aux]. rewrite e. cbn [skip_ws]. rewrite hb, <- e, parse_print_line.
    rewrite ih by (cbn in hlen; lia). cbn. now rewrite <- List.app_assoc.
Qed.

Theorem parse_print_lines js : parse_lines (print_lines js) = Some js.
Proof.
  unfold parse_lines. rewrite print_lines_spec, parse_lines_aux_print; reflexivity.
Qed.

Theorem parse_lines_print_lines_parse s js :
  parse_lines s = Some js -> parse_lines (print_lines js) = Some js.
Proof. intros _. apply parse_print_lines. Qed.

(** ** Examples *)

Local Abbreviation bytes l := (String.parse l).

(** Golden cases: the expected strings are the output of
    [Lean.Json.compress (Json.str s)] with Lean 4 v4.34.1. *)
Example escape_quote : print_json (JStr "a""b") "" = """a\""b""".
Proof. vm_compute. reflexivity. Qed.
Example escape_backslash : print_json (JStr "a\b") "" = """a\\b""".
Proof. vm_compute. reflexivity. Qed.
Example escape_lf : print_json (JStr (bytes [Byte.x61; Byte.x0a; Byte.x62])) "" = """a\nb""".
Proof. vm_compute. reflexivity. Qed.
Example escape_cr : print_json (JStr (bytes [Byte.x61; Byte.x0d; Byte.x62])) "" = """a\rb""".
Proof. vm_compute. reflexivity. Qed.
Example escape_01 : print_json (JStr (bytes [Byte.x61; Byte.x01; Byte.x62])) "" = """a\u0001b""".
Proof. vm_compute. reflexivity. Qed.
Example escape_1f : print_json (JStr (bytes [Byte.x61; Byte.x1f; Byte.x62])) "" = """a\u001fb""".
Proof. vm_compute. reflexivity. Qed.
Example escape_tab : print_json (JStr (bytes [Byte.x09; Byte.x7a])) "" = """\u0009z""".
Proof. vm_compute. reflexivity. Qed.
Example escape_7f :
  print_json (JStr (bytes [Byte.x61; Byte.x7f; Byte.x62])) "" = bytes [Byte.x22; Byte.x61; Byte.x7f; Byte.x62; Byte.x22].
Proof. vm_compute. reflexivity. Qed.
(** "λ" is U+03BB, UTF-8 CE BB, printed raw. *)
Example escape_lambda :
  print_json (JStr (bytes [Byte.xce; Byte.xbb])) "" = bytes [Byte.x22; Byte.xce; Byte.xbb; Byte.x22].
Proof. vm_compute. reflexivity. Qed.
Example print_object :
  print_json (JObj [("a", JNull); ("b", JArr [JNum 1; JNum 2]); ("c", JBool true)]) "" =
  "{""a"":null,""b"":[1,2],""c"":true}".
Proof. vm_compute. reflexivity. Qed.

(** Python's [json.dumps] style: whitespace after separators. *)
Example parse_python :
  parse_json "{""a"": 1, ""b"": [2, 3]}" = Some (JObj [("a", JNum 1); ("b", JArr [JNum 2; JNum 3])], "").
Proof. vm_compute. reflexivity. Qed.
Example parse_spaces :
  parse_lines (bytes (String.print " { ""a"" : [ ] , ""b"":{ } }" ++ [Byte.x0d; Byte.x0a; Byte.x0a] ++
    String.print "[true,false, null]")) =
  Some [JObj [("a", JArr []); ("b", JObj [])]; JArr [JBool true; JBool false; JNull]].
Proof. vm_compute. reflexivity. Qed.
(** The escape of U+00E9 decodes to its UTF-8 bytes C3 A9. *)
Example parse_e_acute : parse_json """\u00e9""" = Some (JStr (bytes [Byte.xc3; Byte.xa9]), "").
Proof. vm_compute. reflexivity. Qed.
(** A surrogate pair: U+1F600, UTF-8 F0 9F 98 80. *)
Example parse_surrogates :
  parse_json """\ud83d\uDE00""" = Some (JStr (bytes [Byte.xf0; Byte.x9f; Byte.x98; Byte.x80]), "").
Proof. vm_compute. reflexivity. Qed.
Example parse_lone_surrogate : parse_json """\ud83d""" = None.
Proof. vm_compute. reflexivity. Qed.
Example parse_simple_escapes :
  parse_json """\/\b\f\t""" = Some (JStr (bytes [Byte.x2f; Byte.x08; Byte.x0c; Byte.x09]), "").
Proof. vm_compute. reflexivity. Qed.
Example parse_raw_control : parse_json (bytes [Byte.x22; Byte.x01; Byte.x22]) = None.
Proof. vm_compute. reflexivity. Qed.
Example parse_line_fraction : parse_line "1.5" = None.
Proof. vm_compute. reflexivity. Qed.
Example parse_line_negative : parse_line "-1" = None.
Proof. vm_compute. reflexivity. Qed.
Example parse_line_two_values : parse_line "1 2" = None.
Proof. vm_compute. reflexivity. Qed.
Example parse_duplicate_keys :
  parse_json "{""a"":1,""a"":2}" = Some (JObj [("a", JNum 1); ("a", JNum 2)], "").
Proof. vm_compute. reflexivity. Qed.
