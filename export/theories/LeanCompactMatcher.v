(* Distributed under the terms of the MIT license. *)
(** Byte matchers for the expression record lines of a Lean export.

    [match_expr_line] recognises the canonical printed form of the record
    shapes [app], [bvar], [const], [forallE], [lam] and [sort], and returns
    the decoded line with the input that follows its newline.  An accepted
    input is exactly [print_line (jenc_line l) rest]
    ([match_expr_line_sound]), hence the general route [parse_line] then
    [jdec_line] gives the same line and the same rest
    ([match_expr_line_reference]).  Nothing is claimed about rejected
    inputs: those go to the general route.

    The readers are written for extraction: literals are nested byte
    matches, numbers are accumulated in binary, and the only list built is
    the level list of a [const] record. *)
From Stdlib Require Import List NArith Decimal DecimalN DecimalPos DecimalFacts Bool Lia.
From MetaRocq.Utils Require Import bytestring ByteCompare.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec LeanAst LeanFormat.
Import ListNotations.
Local Open Scope bs_scope.

(** ** Literals through [expect_lit] *)

Lemma byte_eqb_eq b c : ByteCompare.eqb b c = true -> b = c.
Proof.
  unfold ByteCompare.eqb. intros h. apply N.eqb_eq in h.
  assert (forall x, ByteN.to_N x = Byte.to_N x) as hn by (intros []; reflexivity).
  rewrite !hn in h.
  pose proof (Byte.of_to_N b) as hb. rewrite h, Byte.of_to_N in hb. now inversion hb.
Qed.

Lemma expect_lit_sound lit s rest : expect_lit lit s = Some rest -> s = lit ++ rest.
Proof.
  induction lit as [|c lit ih] in s |- *; cbn [expect_lit].
  - now intros [= ->].
  - destruct s as [|c' s]; [discriminate|].
    destruct (ByteCompare.eqb c c') eqn:e; [|discriminate].
    intros h. apply byte_eqb_eq in e. subst c'. cbn. f_equal. now apply ih.
Qed.

(** ** Numbers

    The accumulator is the binary value itself, with the very operations of
    [Pos.of_uint_acc]: no digit list is built. *)

Fixpoint digits (s : string) (acc : positive) {struct s} : positive * string :=
  match s with
  | String.String b s' =>
    match b with
    | Byte.x30 => digits s' (Pos.mul 10 acc)
    | Byte.x31 => digits s' (Pos.add 1 (Pos.mul 10 acc))
    | Byte.x32 => digits s' (Pos.add 2 (Pos.mul 10 acc))
    | Byte.x33 => digits s' (Pos.add 3 (Pos.mul 10 acc))
    | Byte.x34 => digits s' (Pos.add 4 (Pos.mul 10 acc))
    | Byte.x35 => digits s' (Pos.add 5 (Pos.mul 10 acc))
    | Byte.x36 => digits s' (Pos.add 6 (Pos.mul 10 acc))
    | Byte.x37 => digits s' (Pos.add 7 (Pos.mul 10 acc))
    | Byte.x38 => digits s' (Pos.add 8 (Pos.mul 10 acc))
    | Byte.x39 => digits s' (Pos.add 9 (Pos.mul 10 acc))
    | _ => (acc, s)
    end
  | String.EmptyString => (acc, s)
  end.

(** A canonical decimal: ["0"], or a digit run that does not start with 0.
    After a lone 0 the rest is returned as is: a following digit makes the
    next literal fail, so a number with a leading zero is never accepted. *)
Definition number (s : string) : option (N * string) :=
  match s with
  | String.String b s' =>
    match b with
    | Byte.x30 => Some (N0, s')
    | Byte.x31 => let '(p, r) := digits s' 1 in Some (Npos p, r)
    | Byte.x32 => let '(p, r) := digits s' 2 in Some (Npos p, r)
    | Byte.x33 => let '(p, r) := digits s' 3 in Some (Npos p, r)
    | Byte.x34 => let '(p, r) := digits s' 4 in Some (Npos p, r)
    | Byte.x35 => let '(p, r) := digits s' 5 in Some (Npos p, r)
    | Byte.x36 => let '(p, r) := digits s' 6 in Some (Npos p, r)
    | Byte.x37 => let '(p, r) := digits s' 7 in Some (Npos p, r)
    | Byte.x38 => let '(p, r) := digits s' 8 in Some (Npos p, r)
    | Byte.x39 => let '(p, r) := digits s' 9 in Some (Npos p, r)
    | _ => None
    end
  | String.EmptyString => None
  end.

Lemma digits_spec s acc p rest :
  digits s acc = (p, rest) -> exists u, s = print_uint u rest /\ p = Pos.of_uint_acc u acc.
Proof.
  induction s as [|b s ih] in acc |- *; cbn [digits].
  - intros [= <- <-]. now exists Nil.
  - destruct b;
      first [ intros [= <- <-]; now exists Nil
            | intros h; apply ih in h; destruct h as (u & -> & ->);
              first [ now exists (D0 u) | now exists (D1 u) | now exists (D2 u) | now exists (D3 u)
                    | now exists (D4 u) | now exists (D5 u) | now exists (D6 u) | now exists (D7 u)
                    | now exists (D8 u) | now exists (D9 u) ] ].
Qed.

(** An accepted digit run is the canonical printing of its value. *)
Lemma number_sound s n rest : number s = Some (n, rest) -> s = print_N n rest.
Proof.
  destruct s as [|b s]; [discriminate|]. unfold number.
  destruct b; try discriminate; try (intros [= <- <-]; reflexivity);
    (destruct (digits s _) as [p r] eqn:e; intros [= <- <-];
     apply digits_spec in e; destruct e as (u & -> & ->); unfold print_N;
     match goal with
     | |- String.String ?b _ = _ =>
       match b with
       | Byte.x31 => change (N.pos (Pos.of_uint_acc u 1)) with (N.of_uint (D1 u))
       | Byte.x32 => change (N.pos (Pos.of_uint_acc u 2)) with (N.of_uint (D2 u))
       | Byte.x33 => change (N.pos (Pos.of_uint_acc u 3)) with (N.of_uint (D3 u))
       | Byte.x34 => change (N.pos (Pos.of_uint_acc u 4)) with (N.of_uint (D4 u))
       | Byte.x35 => change (N.pos (Pos.of_uint_acc u 5)) with (N.of_uint (D5 u))
       | Byte.x36 => change (N.pos (Pos.of_uint_acc u 6)) with (N.of_uint (D6 u))
       | Byte.x37 => change (N.pos (Pos.of_uint_acc u 7)) with (N.of_uint (D7 u))
       | Byte.x38 => change (N.pos (Pos.of_uint_acc u 8)) with (N.of_uint (D8 u))
       | Byte.x39 => change (N.pos (Pos.of_uint_acc u 9)) with (N.of_uint (D9 u))
       end
     end; rewrite DecimalN.Unsigned.to_of; reflexivity).
Qed.

(** ** Literals as byte matches

    [expect_lit] compares bytes through [ByteCompare.eqb], which goes
    through [N] after extraction.  Each [eat_x] below is a nested match on
    the bytes of [lit_x]: a switch per byte.  Each is proved sound against
    its literal, so the literal is what the statements mention.  The first
    bytes of a line are read by the dispatching matches further down, hence
    most literals start in the middle of a key. *)

Ltac eat_tac s :=
  repeat (let b := fresh "b" in
          destruct s as [|b s]; [discriminate|]; destruct b; try discriminate);
  intros [= <-]; reflexivity.

Definition lit_app : string := "pp"":{""arg"":".
Definition eat_app (s : string) : option string :=
  match s with
  | String.String Byte.x70 (String.String Byte.x70 (String.String Byte.x22 (String.String Byte.x3a
      (String.String Byte.x7b (String.String Byte.x22 (String.String Byte.x61
      (String.String Byte.x72 (String.String Byte.x67 (String.String Byte.x22
      (String.String Byte.x3a r)))))))))) => Some r
  | _ => None
  end.
Lemma eat_app_sound s r : eat_app s = Some r -> s = lit_app ++ r.
Proof. unfold eat_app. eat_tac s. Qed.

Definition lit_fn : string := ",""fn"":".
Definition eat_fn (s : string) : option string :=
  match s with
  | String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x66 (String.String Byte.x6e
      (String.String Byte.x22 (String.String Byte.x3a r))))) => Some r
  | _ => None
  end.
Lemma eat_fn_sound s r : eat_fn s = Some r -> s = lit_fn ++ r.
Proof. unfold eat_fn. eat_tac s. Qed.

Definition lit_close_ie : string := "},""ie"":".
Definition eat_close_ie (s : string) : option string :=
  match s with
  | String.String Byte.x7d (String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x69
      (String.String Byte.x65 (String.String Byte.x22 (String.String Byte.x3a r)))))) => Some r
  | _ => None
  end.
Lemma eat_close_ie_sound s r : eat_close_ie s = Some r -> s = lit_close_ie ++ r.
Proof. unfold eat_close_ie. eat_tac s. Qed.

Definition lit_end : string := String.String Byte.x7d (String.String Byte.x0a (String.EmptyString)).
Definition eat_end (s : string) : option string :=
  match s with
  | String.String Byte.x7d (String.String Byte.x0a r) => Some r
  | _ => None
  end.
Lemma eat_end_sound s r : eat_end s = Some r -> s = lit_end ++ r.
Proof. unfold eat_end. eat_tac s. Qed.

Definition lit_end2 : string := String.String Byte.x7d (String.String Byte.x7d (String.String Byte.x0a (String.EmptyString))).
Definition eat_end2 (s : string) : option string :=
  match s with
  | String.String Byte.x7d (String.String Byte.x7d (String.String Byte.x0a r)) => Some r
  | _ => None
  end.
Lemma eat_end2_sound s r : eat_end2 s = Some r -> s = lit_end2 ++ r.
Proof. unfold eat_end2. eat_tac s. Qed.

Definition lit_bvar : string := "var"":".
Definition eat_bvar (s : string) : option string :=
  match s with
  | String.String Byte.x76 (String.String Byte.x61 (String.String Byte.x72 (String.String Byte.x22
      (String.String Byte.x3a r)))) => Some r
  | _ => None
  end.
Lemma eat_bvar_sound s r : eat_bvar s = Some r -> s = lit_bvar ++ r.
Proof. unfold eat_bvar. eat_tac s. Qed.

Definition lit_ie : string := ",""ie"":".
Definition eat_ie (s : string) : option string :=
  match s with
  | String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x69 (String.String Byte.x65
      (String.String Byte.x22 (String.String Byte.x3a r))))) => Some r
  | _ => None
  end.
Lemma eat_ie_sound s r : eat_ie s = Some r -> s = lit_ie ++ r.
Proof. unfold eat_ie. eat_tac s. Qed.

Definition lit_const : string := "onst"":{""name"":".
Definition eat_const (s : string) : option string :=
  match s with
  | String.String Byte.x6f (String.String Byte.x6e (String.String Byte.x73 (String.String Byte.x74
      (String.String Byte.x22 (String.String Byte.x3a (String.String Byte.x7b
      (String.String Byte.x22 (String.String Byte.x6e (String.String Byte.x61
      (String.String Byte.x6d (String.String Byte.x65 (String.String Byte.x22
      (String.String Byte.x3a r))))))))))))) => Some r
  | _ => None
  end.
Lemma eat_const_sound s r : eat_const s = Some r -> s = lit_const ++ r.
Proof. unfold eat_const. eat_tac s. Qed.

Definition lit_us : string := ",""us"":[".
Definition eat_us (s : string) : option string :=
  match s with
  | String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x75 (String.String Byte.x73
      (String.String Byte.x22 (String.String Byte.x3a (String.String Byte.x5b r)))))) => Some r
  | _ => None
  end.
Lemma eat_us_sound s r : eat_us s = Some r -> s = lit_us ++ r.
Proof. unfold eat_us. eat_tac s. Qed.

Definition lit_forall : string := "orallE"":{""binderInfo"":""".
Definition eat_forall (s : string) : option string :=
  match s with
  | String.String Byte.x6f (String.String Byte.x72 (String.String Byte.x61 (String.String Byte.x6c
      (String.String Byte.x6c (String.String Byte.x45 (String.String Byte.x22
      (String.String Byte.x3a (String.String Byte.x7b (String.String Byte.x22
      (String.String Byte.x62 (String.String Byte.x69 (String.String Byte.x6e
      (String.String Byte.x64 (String.String Byte.x65 (String.String Byte.x72
      (String.String Byte.x49 (String.String Byte.x6e (String.String Byte.x66
      (String.String Byte.x6f (String.String Byte.x22 (String.String Byte.x3a
      (String.String Byte.x22 r)))))))))))))))))))))) => Some r
  | _ => None
  end.
Lemma eat_forall_sound s r : eat_forall s = Some r -> s = lit_forall ++ r.
Proof. unfold eat_forall. eat_tac s. Qed.

Definition lit_ie0 : string := "e"":".
Definition eat_ie0 (s : string) : option string :=
  match s with
  | String.String Byte.x65 (String.String Byte.x22 (String.String Byte.x3a r)) => Some r
  | _ => None
  end.
Lemma eat_ie0_sound s r : eat_ie0 s = Some r -> s = lit_ie0 ++ r.
Proof. unfold eat_ie0. eat_tac s. Qed.

Definition lit_comma_q : string := ",""".
Definition eat_comma_q (s : string) : option string :=
  match s with
  | String.String Byte.x2c (String.String Byte.x22 r) => Some r
  | _ => None
  end.
Lemma eat_comma_q_sound s r : eat_comma_q s = Some r -> s = lit_comma_q ++ r.
Proof. unfold eat_comma_q. eat_tac s. Qed.

Definition lit_sort : string := "ort"":".
Definition eat_sort (s : string) : option string :=
  match s with
  | String.String Byte.x6f (String.String Byte.x72 (String.String Byte.x74 (String.String Byte.x22
      (String.String Byte.x3a r)))) => Some r
  | _ => None
  end.
Lemma eat_sort_sound s r : eat_sort s = Some r -> s = lit_sort ++ r.
Proof. unfold eat_sort. eat_tac s. Qed.

Definition lit_lam : string := "am"":{""binderInfo"":""".
Definition eat_lam (s : string) : option string :=
  match s with
  | String.String Byte.x61 (String.String Byte.x6d (String.String Byte.x22 (String.String Byte.x3a
      (String.String Byte.x7b (String.String Byte.x22 (String.String Byte.x62
      (String.String Byte.x69 (String.String Byte.x6e (String.String Byte.x64
      (String.String Byte.x65 (String.String Byte.x72 (String.String Byte.x49
      (String.String Byte.x6e (String.String Byte.x66 (String.String Byte.x6f
      (String.String Byte.x22 (String.String Byte.x3a (String.String Byte.x22 r)))))))))))))))))) => Some r
  | _ => None
  end.
Lemma eat_lam_sound s r : eat_lam s = Some r -> s = lit_lam ++ r.
Proof. unfold eat_lam. eat_tac s. Qed.

Definition lit_default : string := "efault"",""body"":".
Definition eat_default (s : string) : option string :=
  match s with
  | String.String Byte.x65 (String.String Byte.x66 (String.String Byte.x61 (String.String Byte.x75
      (String.String Byte.x6c (String.String Byte.x74 (String.String Byte.x22
      (String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x62
      (String.String Byte.x6f (String.String Byte.x64 (String.String Byte.x79
      (String.String Byte.x22 (String.String Byte.x3a r)))))))))))))) => Some r
  | _ => None
  end.
Lemma eat_default_sound s r : eat_default s = Some r -> s = lit_default ++ r.
Proof. unfold eat_default. eat_tac s. Qed.

Definition lit_strict : string := "trictImplicit"",""body"":".
Definition eat_strict (s : string) : option string :=
  match s with
  | String.String Byte.x74 (String.String Byte.x72 (String.String Byte.x69 (String.String Byte.x63
      (String.String Byte.x74 (String.String Byte.x49 (String.String Byte.x6d
      (String.String Byte.x70 (String.String Byte.x6c (String.String Byte.x69
      (String.String Byte.x63 (String.String Byte.x69 (String.String Byte.x74
      (String.String Byte.x22 (String.String Byte.x2c (String.String Byte.x22
      (String.String Byte.x62 (String.String Byte.x6f (String.String Byte.x64
      (String.String Byte.x79 (String.String Byte.x22 (String.String Byte.x3a r))))))))))))))))))))) => Some r
  | _ => None
  end.
Lemma eat_strict_sound s r : eat_strict s = Some r -> s = lit_strict ++ r.
Proof. unfold eat_strict. eat_tac s. Qed.

Definition lit_implicit : string := "plicit"",""body"":".
Definition eat_implicit (s : string) : option string :=
  match s with
  | String.String Byte.x70 (String.String Byte.x6c (String.String Byte.x69 (String.String Byte.x63
      (String.String Byte.x69 (String.String Byte.x74 (String.String Byte.x22
      (String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x62
      (String.String Byte.x6f (String.String Byte.x64 (String.String Byte.x79
      (String.String Byte.x22 (String.String Byte.x3a r)))))))))))))) => Some r
  | _ => None
  end.
Lemma eat_implicit_sound s r : eat_implicit s = Some r -> s = lit_implicit ++ r.
Proof. unfold eat_implicit. eat_tac s. Qed.

Definition lit_inst : string := "stImplicit"",""body"":".
Definition eat_inst (s : string) : option string :=
  match s with
  | String.String Byte.x73 (String.String Byte.x74 (String.String Byte.x49 (String.String Byte.x6d
      (String.String Byte.x70 (String.String Byte.x6c (String.String Byte.x69
      (String.String Byte.x63 (String.String Byte.x69 (String.String Byte.x74
      (String.String Byte.x22 (String.String Byte.x2c (String.String Byte.x22
      (String.String Byte.x62 (String.String Byte.x6f (String.String Byte.x64
      (String.String Byte.x79 (String.String Byte.x22 (String.String Byte.x3a r)))))))))))))))))) => Some r
  | _ => None
  end.
Lemma eat_inst_sound s r : eat_inst s = Some r -> s = lit_inst ++ r.
Proof. unfold eat_inst. eat_tac s. Qed.

Definition lit_name : string := ",""name"":".
Definition eat_name (s : string) : option string :=
  match s with
  | String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x6e (String.String Byte.x61
      (String.String Byte.x6d (String.String Byte.x65 (String.String Byte.x22
      (String.String Byte.x3a r))))))) => Some r
  | _ => None
  end.
Lemma eat_name_sound s r : eat_name s = Some r -> s = lit_name ++ r.
Proof. unfold eat_name. eat_tac s. Qed.

Definition lit_type : string := ",""type"":".
Definition eat_type (s : string) : option string :=
  match s with
  | String.String Byte.x2c (String.String Byte.x22 (String.String Byte.x74 (String.String Byte.x79
      (String.String Byte.x70 (String.String Byte.x65 (String.String Byte.x22
      (String.String Byte.x3a r))))))) => Some r
  | _ => None
  end.
Lemma eat_type_sound s r : eat_type s = Some r -> s = lit_type ++ r.
Proof. unfold eat_type. eat_tac s. Qed.

(** ** Binder information and binder fields

    After the opening quote of the [binderInfo] value: the spelling, the
    closing quote and the key of the next field, which the four [eat]
    functions take together. *)

Definition binfo_lit (bi : binfo) : string :=
  match bi with
  | BDefault => "default"
  | BImplicit => "implicit"
  | BStrictImplicit => "strictImplicit"
  | BInstImplicit => "instImplicit"
  end.

Definition lit_body : string := """,""body"":".

Definition read_binfo (s : string) : option (binfo * string) :=
  match s with
  | String.String b s =>
    match b with
    | Byte.x64 => match eat_default s with Some s => Some (BDefault, s) | None => None end
    | Byte.x73 => match eat_strict s with Some s => Some (BStrictImplicit, s) | None => None end
    | Byte.x69 =>
      match s with
      | String.String b s =>
        match b with
        | Byte.x6d => match eat_implicit s with Some s => Some (BImplicit, s) | None => None end
        | Byte.x6e => match eat_inst s with Some s => Some (BInstImplicit, s) | None => None end
        | _ => None
        end
      | String.EmptyString => None
      end
    | _ => None
    end
  | String.EmptyString => None
  end.

Lemma read_binfo_sound s bi rest :
  read_binfo s = Some (bi, rest) -> s = binfo_lit bi ++ lit_body ++ rest.
Proof.
  unfold read_binfo. destruct s as [|b s]; [discriminate|].
  destruct b; try discriminate.
  - destruct (eat_default s) as [s1|] eqn:e; [|discriminate]. intros [= <- <-].
    apply eat_default_sound in e. now subst.
  - destruct s as [|b s]; [discriminate|].
    destruct b; try discriminate.
    + destruct (eat_implicit s) as [s1|] eqn:e; [|discriminate]. intros [= <- <-].
      apply eat_implicit_sound in e. now subst.
    + destruct (eat_inst s) as [s1|] eqn:e; [|discriminate]. intros [= <- <-].
      apply eat_inst_sound in e. now subst.
  - destruct (eat_strict s) as [s1|] eqn:e; [|discriminate]. intros [= <- <-].
    apply eat_strict_sound in e. now subst.
Qed.

(** The fields of a binder record, after the opening quote of the
    [binderInfo] value and up to the closing brace of the payload,
    excluded. *)
Record binder_fields : Set :=
  { bf_info : binfo; bf_body : N; bf_name : N; bf_type : N }.

Definition read_binder (s : string) : option (binder_fields * string) :=
  match read_binfo s with
  | None => None
  | Some (bi, s) =>
    match number s with
    | None => None
    | Some (body, s) =>
      match eat_name s with
      | None => None
      | Some s =>
        match number s with
        | None => None
        | Some (n, s) =>
          match eat_type s with
          | None => None
          | Some s =>
            match number s with
            | None => None
            | Some (ty, s) =>
              Some ({| bf_info := bi; bf_body := body; bf_name := n; bf_type := ty |}, s)
            end
          end
        end
      end
    end
  end.

Definition print_binder (f : binder_fields) (rest : string) : string :=
  binfo_lit (bf_info f) ++ lit_body ++
  print_N (bf_body f) (lit_name ++ print_N (bf_name f) (lit_type ++ print_N (bf_type f) rest)).

Lemma read_binder_sound s f rest : read_binder s = Some (f, rest) -> s = print_binder f rest.
Proof.
  unfold read_binder.
  destruct (read_binfo s) as [[bi s1]|] eqn:e1; [|discriminate].
  destruct (number s1) as [[body s2]|] eqn:e2; [|discriminate].
  destruct (eat_name s2) as [s3|] eqn:e3; [|discriminate].
  destruct (number s3) as [[n s4]|] eqn:e4; [|discriminate].
  destruct (eat_type s4) as [s5|] eqn:e5; [|discriminate].
  destruct (number s5) as [[ty s6]|] eqn:e6; [|discriminate].
  intros [= <- <-]. unfold print_binder. cbn [bf_info bf_body bf_name bf_type].
  apply read_binfo_sound in e1. apply eat_name_sound in e3. apply eat_type_sound in e5.
  apply number_sound in e2, e4, e6. subst.
  reflexivity.
Qed.

(** ** Level lists

    After the opening bracket of the [us] array of a [const] record, through
    its closing bracket.  [ticks] is fuel, one unit per element: the callers
    pass the input itself.  The list is built directly, in order. *)

Fixpoint read_levels_tail (ticks s : string) {struct ticks} : option (list N * string) :=
  match ticks with
  | String.EmptyString => None
  | String.String _ ticks =>
    match number s with
    | None => None
    | Some (n, s) =>
      match s with
      | String.String b s =>
        match b with
        | Byte.x5d => Some ([n], s)
        | Byte.x2c =>
          match read_levels_tail ticks s with
          | Some (us, s) => Some (n :: us, s)
          | None => None
          end
        | _ => None
        end
      | String.EmptyString => None
      end
    end
  end.

Definition read_levels (s : string) : option (list N * string) :=
  match s with
  | String.String b s' =>
    match b with
    | Byte.x5d => Some ([], s')
    | _ => read_levels_tail s s
    end
  | String.EmptyString => None
  end.

(** The printed elements after the first one, then the bracket. *)
Fixpoint print_levels_tail (us : list N) (rest : string) : string :=
  match us with
  | [] => String.String Byte.x5d rest
  | n :: us => String.String Byte.x2c (print_N n (print_levels_tail us rest))
  end.

Definition print_levels (us : list N) (rest : string) : string :=
  match us with
  | [] => String.String Byte.x5d rest
  | n :: us => print_N n (print_levels_tail us rest)
  end.

Lemma read_levels_tail_sound ticks s n us rest :
  read_levels_tail ticks s = Some (n :: us, rest) -> s = print_N n (print_levels_tail us rest).
Proof.
  induction ticks as [|c ticks ih] in s, n, us, rest |- *; cbn [read_levels_tail]; [discriminate|].
  destruct (number s) as [[m s1]|] eqn:e1; [|discriminate].
  apply number_sound in e1. subst s.
  destruct s1 as [|b s1]; [discriminate|].
  destruct b; try discriminate.
  - destruct (read_levels_tail ticks s1) as [[[|k vs] s2]|] eqn:e2; [| |discriminate].
    + exfalso. clear - e2. destruct ticks as [|c' ticks]; [discriminate|]. cbn [read_levels_tail] in e2.
      destruct (number s1) as [[m' s3]|]; [|discriminate].
      destruct s3 as [|b s3]; [discriminate|].
      destruct b; try discriminate.
      destruct (read_levels_tail ticks s3) as [[vs s4]|]; discriminate.
    + intros [= <- <- <-]. apply ih in e2. subst s1. reflexivity.
  - intros [= <- <- <-]. reflexivity.
Qed.

Lemma read_levels_tail_nonempty ticks s rest : read_levels_tail ticks s <> Some ([], rest).
Proof.
  destruct ticks as [|c ticks]; [discriminate|]. cbn [read_levels_tail].
  destruct (number s) as [[m s1]|]; [|discriminate].
  destruct s1 as [|b s1]; [discriminate|].
  destruct b; try discriminate.
  destruct (read_levels_tail ticks s1) as [[vs s2]|]; discriminate.
Qed.

Lemma read_levels_sound s us rest : read_levels s = Some (us, rest) -> s = print_levels us rest.
Proof.
  unfold read_levels. destruct s as [|b s]; [discriminate|].
  assert (read_levels_tail (String.String b s) (String.String b s) = Some (us, rest) ->
          String.String b s = print_levels us rest) as h.
  { destruct us as [|n us]; [intros h; now apply read_levels_tail_nonempty in h|].
    apply read_levels_tail_sound. }
  destruct b; try exact h.
  intros [= <- <-]. reflexivity.
Qed.

Lemma print_levels_tail_spec us rest :
  print_elems print_json_spec (map JNum us) rest = print_levels_tail us rest.
Proof. induction us as [|n us ih]; [reflexivity|]. cbn [map print_elems print_levels_tail]. now rewrite ih. Qed.

Lemma print_levels_spec us rest :
  print_json_spec (jenc c_names us) rest = String.String Byte.x5b (print_levels us rest).
Proof.
  change (jenc c_names us) with (JArr (map_tr JNum us)). rewrite map_tr_spec.
  destruct us as [|n us]; [reflexivity|].
  cbn [map]. rewrite print_json_spec_arr, print_levels_tail_spec. reflexivity.
Qed.

(** ** The record shapes

    Each [match_x] reads a line from after its first three bytes, which
    [match_expr_line] has dispatched on. *)

Definition lit_open_app : string := "{""a".
Definition lit_open_bvar : string := "{""b".
Definition lit_open_const : string := "{""c".
Definition lit_open_forall : string := "{""f".
Definition lit_open_ie : string := "{""i".

(** [{"app":{"arg":A,"fn":F},"ie":I}] *)
Definition match_app (s : string) : option (lline * string) :=
  match eat_app s with
  | None => None
  | Some s =>
    match number s with
    | None => None
    | Some (a, s) =>
      match eat_fn s with
      | None => None
      | Some s =>
        match number s with
        | None => None
        | Some (f, s) =>
          match eat_close_ie s with
          | None => None
          | Some s =>
            match number s with
            | None => None
            | Some (id, s) =>
              match eat_end s with
              | None => None
              | Some s => Some (LExpr id (LEApp f a), s)
              end
            end
          end
        end
      end
    end
  end.

Lemma print_app_line id f a rest :
  print_line (jenc_line (LExpr id (LEApp f a))) rest =
  lit_open_app ++ lit_app ++
  print_N a (lit_fn ++ print_N f (lit_close_ie ++ print_N id (lit_end ++ rest))).
Proof. unfold print_line. rewrite print_json_eq. reflexivity. Qed.

Lemma match_app_sound s l rest :
  match_app s = Some (l, rest) -> lit_open_app ++ s = print_line (jenc_line l) rest.
Proof.
  unfold match_app.
  destruct (eat_app s) as [s1|] eqn:e1; [|discriminate].
  destruct (number s1) as [[a s2]|] eqn:e2; [|discriminate].
  destruct (eat_fn s2) as [s3|] eqn:e3; [|discriminate].
  destruct (number s3) as [[f s4]|] eqn:e4; [|discriminate].
  destruct (eat_close_ie s4) as [s5|] eqn:e5; [|discriminate].
  destruct (number s5) as [[id s6]|] eqn:e6; [|discriminate].
  destruct (eat_end s6) as [s7|] eqn:e7; [|discriminate].
  intros [= <- <-]. rewrite print_app_line.
  apply eat_app_sound in e1. apply eat_fn_sound in e3. apply eat_close_ie_sound in e5.
  apply eat_end_sound in e7. apply number_sound in e2, e4, e6.
  now subst.
Qed.

(** [{"bvar":V,"ie":I}] *)
Definition match_bvar (s : string) : option (lline * string) :=
  match eat_bvar s with
  | None => None
  | Some s =>
    match number s with
    | None => None
    | Some (v, s) =>
      match eat_ie s with
      | None => None
      | Some s =>
        match number s with
        | None => None
        | Some (id, s) =>
          match eat_end s with
          | None => None
          | Some s => Some (LExpr id (LEBVar v), s)
          end
        end
      end
    end
  end.

Lemma print_bvar_line id v rest :
  print_line (jenc_line (LExpr id (LEBVar v))) rest =
  lit_open_bvar ++ lit_bvar ++ print_N v (lit_ie ++ print_N id (lit_end ++ rest)).
Proof. unfold print_line. rewrite print_json_eq. reflexivity. Qed.

Lemma match_bvar_sound s l rest :
  match_bvar s = Some (l, rest) -> lit_open_bvar ++ s = print_line (jenc_line l) rest.
Proof.
  unfold match_bvar.
  destruct (eat_bvar s) as [s1|] eqn:e1; [|discriminate].
  destruct (number s1) as [[v s2]|] eqn:e2; [|discriminate].
  destruct (eat_ie s2) as [s3|] eqn:e3; [|discriminate].
  destruct (number s3) as [[id s4]|] eqn:e4; [|discriminate].
  destruct (eat_end s4) as [s5|] eqn:e5; [|discriminate].
  intros [= <- <-]. rewrite print_bvar_line.
  apply eat_bvar_sound in e1. apply eat_ie_sound in e3. apply eat_end_sound in e5.
  apply number_sound in e2, e4.
  now subst.
Qed.

(** [{"const":{"name":N,"us":[U,...]},"ie":I}] *)
Definition match_const (s : string) : option (lline * string) :=
  match eat_const s with
  | None => None
  | Some s =>
    match number s with
    | None => None
    | Some (n, s) =>
      match eat_us s with
      | None => None
      | Some s =>
        match read_levels s with
        | None => None
        | Some (us, s) =>
          match eat_close_ie s with
          | None => None
          | Some s =>
            match number s with
            | None => None
            | Some (id, s) =>
              match eat_end s with
              | None => None
              | Some s => Some (LExpr id (LEConst n us), s)
              end
            end
          end
        end
      end
    end
  end.

Lemma print_const_line id n us rest :
  print_line (jenc_line (LExpr id (LEConst n us))) rest =
  lit_open_const ++ lit_const ++
  print_N n (lit_us ++ print_levels us (lit_close_ie ++ print_N id (lit_end ++ rest))).
Proof.
  unfold print_line. rewrite print_json_eq.
  change (jenc_line (LExpr id (LEConst n us)))
    with (JObj [("const", JObj [("name", JNum n); ("us", jenc c_names us)]); ("ie", JNum id)]).
  rewrite !print_json_spec_obj. cbn [print_members]. rewrite print_levels_spec. reflexivity.
Qed.

Lemma match_const_sound s l rest :
  match_const s = Some (l, rest) -> lit_open_const ++ s = print_line (jenc_line l) rest.
Proof.
  unfold match_const.
  destruct (eat_const s) as [s1|] eqn:e1; [|discriminate].
  destruct (number s1) as [[n s2]|] eqn:e2; [|discriminate].
  destruct (eat_us s2) as [s3|] eqn:e3; [|discriminate].
  destruct (read_levels s3) as [[us s4]|] eqn:e4; [|discriminate].
  destruct (eat_close_ie s4) as [s5|] eqn:e5; [|discriminate].
  destruct (number s5) as [[id s6]|] eqn:e6; [|discriminate].
  destruct (eat_end s6) as [s7|] eqn:e7; [|discriminate].
  intros [= <- <-]. rewrite print_const_line.
  apply eat_const_sound in e1. apply eat_us_sound in e3. apply eat_close_ie_sound in e5.
  apply eat_end_sound in e7. apply number_sound in e2, e6. apply read_levels_sound in e4.
  now subst.
Qed.

(** [{"forallE":{"binderInfo":"B","body":B,"name":N,"type":T},"ie":I}] *)
Definition match_forall (s : string) : option (lline * string) :=
  match eat_forall s with
  | None => None
  | Some s =>
    match read_binder s with
    | None => None
    | Some (f, s) =>
      match eat_close_ie s with
      | None => None
      | Some s =>
        match number s with
        | None => None
        | Some (id, s) =>
          match eat_end s with
          | None => None
          | Some s => Some (LExpr id (LEPi (bf_name f) (bf_type f) (bf_body f) (bf_info f)), s)
          end
        end
      end
    end
  end.

Lemma print_forall_line id f rest :
  print_line (jenc_line (LExpr id (LEPi (bf_name f) (bf_type f) (bf_body f) (bf_info f)))) rest =
  lit_open_forall ++ lit_forall ++
  print_binder f (lit_close_ie ++ print_N id (lit_end ++ rest)).
Proof.
  destruct f as [bi body n ty]. unfold print_line, print_binder. rewrite print_json_eq.
  destruct bi; reflexivity.
Qed.

Lemma match_forall_sound s l rest :
  match_forall s = Some (l, rest) -> lit_open_forall ++ s = print_line (jenc_line l) rest.
Proof.
  unfold match_forall.
  destruct (eat_forall s) as [s1|] eqn:e1; [|discriminate].
  destruct (read_binder s1) as [[f s2]|] eqn:e2; [|discriminate].
  destruct (eat_close_ie s2) as [s3|] eqn:e3; [|discriminate].
  destruct (number s3) as [[id s4]|] eqn:e4; [|discriminate].
  destruct (eat_end s4) as [s5|] eqn:e5; [|discriminate].
  intros [= <- <-]. rewrite print_forall_line.
  apply eat_forall_sound in e1. apply eat_close_ie_sound in e3. apply eat_end_sound in e5.
  apply number_sound in e4. apply read_binder_sound in e2.
  now subst.
Qed.

(** The id comes first when the tag sorts after ["ie"]:
    [{"ie":I,"sort":L}] and
    [{"ie":I,"lam":{"binderInfo":"B","body":B,"name":N,"type":T}}] *)
Definition match_ie (s : string) : option (lline * string) :=
  match eat_ie0 s with
  | None => None
  | Some s =>
    match number s with
    | None => None
    | Some (id, s) =>
      match eat_comma_q s with
      | None => None
      | Some s =>
        match s with
        | String.String b s =>
          match b with
          | Byte.x73 =>
            match eat_sort s with
            | None => None
            | Some s =>
              match number s with
              | None => None
              | Some (l, s) =>
                match eat_end s with
                | None => None
                | Some s => Some (LExpr id (LESort l), s)
                end
              end
            end
          | Byte.x6c =>
            match eat_lam s with
            | None => None
            | Some s =>
              match read_binder s with
              | None => None
              | Some (f, s) =>
                match eat_end2 s with
                | None => None
                | Some s => Some (LExpr id (LELam (bf_name f) (bf_type f) (bf_body f) (bf_info f)), s)
                end
              end
            end
          | _ => None
          end
        | String.EmptyString => None
        end
      end
    end
  end.

Lemma print_sort_line id l rest :
  print_line (jenc_line (LExpr id (LESort l))) rest =
  lit_open_ie ++ lit_ie0 ++ print_N id (lit_comma_q ++ "s" ++ lit_sort ++ print_N l (lit_end ++ rest)).
Proof. unfold print_line. rewrite print_json_eq. reflexivity. Qed.

Lemma print_lam_line id f rest :
  print_line (jenc_line (LExpr id (LELam (bf_name f) (bf_type f) (bf_body f) (bf_info f)))) rest =
  lit_open_ie ++ lit_ie0 ++
  print_N id (lit_comma_q ++ "l" ++ lit_lam ++ print_binder f (lit_end2 ++ rest)).
Proof.
  destruct f as [bi body n ty]. unfold print_line, print_binder. rewrite print_json_eq.
  destruct bi; reflexivity.
Qed.

Lemma match_ie_sound s l rest :
  match_ie s = Some (l, rest) -> lit_open_ie ++ s = print_line (jenc_line l) rest.
Proof.
  unfold match_ie.
  destruct (eat_ie0 s) as [s1|] eqn:e1; [|discriminate].
  destruct (number s1) as [[id s2]|] eqn:e2; [|discriminate].
  destruct (eat_comma_q s2) as [s3|] eqn:e3; [|discriminate].
  apply eat_ie0_sound in e1. apply eat_comma_q_sound in e3. apply number_sound in e2.
  destruct s3 as [|b s3]; [discriminate|].
  destruct b; try discriminate.
  - destruct (eat_lam s3) as [s4|] eqn:e4; [|discriminate].
    destruct (read_binder s4) as [[f s5]|] eqn:e5; [|discriminate].
    destruct (eat_end2 s5) as [s6|] eqn:e6; [|discriminate].
    intros [= <- <-]. rewrite print_lam_line.
    apply eat_lam_sound in e4. apply eat_end2_sound in e6. apply read_binder_sound in e5.
    now subst.
  - destruct (eat_sort s3) as [s4|] eqn:e4; [|discriminate].
    destruct (number s4) as [[lv s5]|] eqn:e5; [|discriminate].
    destruct (eat_end s5) as [s6|] eqn:e6; [|discriminate].
    intros [= <- <-]. rewrite print_sort_line.
    apply eat_sort_sound in e4. apply eat_end_sound in e6. apply number_sound in e5.
    now subst.
Qed.

(** ** The entry point *)

Definition match_expr_line (s : string) : option (lline * string) :=
  match s with
  | String.String Byte.x7b (String.String Byte.x22 (String.String b s)) =>
    match b with
    | Byte.x61 => match_app s
    | Byte.x62 => match_bvar s
    | Byte.x63 => match_const s
    | Byte.x66 => match_forall s
    | Byte.x69 => match_ie s
    | _ => None
    end
  | _ => None
  end.

(** An accepted input is the canonical printing of the returned line, in
    front of the returned rest. *)
Theorem match_expr_line_sound s l rest :
  match_expr_line s = Some (l, rest) -> s = print_line (jenc_line l) rest.
Proof.
  unfold match_expr_line.
  destruct s as [|b0 s]; [discriminate|]. destruct b0; try discriminate.
  destruct s as [|b1 s]; [discriminate|]. destruct b1; try discriminate.
  destruct s as [|b2 s]; [discriminate|]. destruct b2; try discriminate.
  - apply match_app_sound.
  - apply match_bvar_sound.
  - apply match_const_sound.
  - apply match_forall_sound.
  - apply match_ie_sound.
Qed.

(** The general route: the JSON parser, then the line decoder. *)
Definition reference_line (s : string) : option (lline * string) :=
  match parse_line s with
  | Some (j, rest) => match jdec_line j with Some l => Some (l, rest) | None => None end
  | None => None
  end.

(** The matcher gives the line and the rest of the general route. *)
Corollary match_expr_line_reference s l rest :
  match_expr_line s = Some (l, rest) -> reference_line s = Some (l, rest).
Proof.
  intros h. apply match_expr_line_sound in h. subst s. unfold reference_line.
  now rewrite parse_print_line, jdec_jenc_line.
Qed.

(** ** Examples: one printed line per shape, and rejected inputs *)

Local Definition accepts (l : lline) : Prop :=
  match_expr_line (print_line (jenc_line l) "x") = Some (l, "x").

Example match_app_ex : accepts (LExpr 1203 (LEApp 70 0)).
Proof. vm_compute. reflexivity. Qed.
Example match_bvar_ex : accepts (LExpr 7 (LEBVar 0)).
Proof. vm_compute. reflexivity. Qed.
Example match_sort_ex : accepts (LExpr 10 (LESort 3)).
Proof. vm_compute. reflexivity. Qed.
Example match_const_nil_ex : accepts (LExpr 4096 (LEConst 12 [])).
Proof. vm_compute. reflexivity. Qed.
Example match_const_one_ex : accepts (LExpr 4096 (LEConst 12 [5%N])).
Proof. vm_compute. reflexivity. Qed.
Example match_const_ex : accepts (LExpr 4096 (LEConst 12 [5; 0; 100]%N)).
Proof. vm_compute. reflexivity. Qed.
Example match_forall_default_ex : accepts (LExpr 99 (LEPi 1 20 300 BDefault)).
Proof. vm_compute. reflexivity. Qed.
Example match_forall_implicit_ex : accepts (LExpr 99 (LEPi 1 20 300 BImplicit)).
Proof. vm_compute. reflexivity. Qed.
Example match_lam_strict_ex : accepts (LExpr 100 (LELam 1 20 300 BStrictImplicit)).
Proof. vm_compute. reflexivity. Qed.
Example match_lam_inst_ex : accepts (LExpr 100 (LELam 1 20 300 BInstImplicit)).
Proof. vm_compute. reflexivity. Qed.

(** The remaining input starts right after the newline. *)
Example match_two_lines_ex :
  match_expr_line (print_line (jenc_line (LExpr 1 (LEBVar 0)))
                     (print_line (jenc_line (LExpr 2 (LEApp 1 1))) "")) =
  Some (LExpr 1 (LEBVar 0), print_line (jenc_line (LExpr 2 (LEApp 1 1))) "").
Proof. vm_compute. reflexivity. Qed.

Definition nl : string := String.String Byte.x0a String.EmptyString.

(** The JSON parser accepts leading zeros; the matcher leaves such a line
    to it. *)
Example match_leading_zero_ex : match_expr_line ("{""app"":{""arg"":01,""fn"":2},""ie"":3}" ++ nl) = None.
Proof. vm_compute. reflexivity. Qed.
Example match_leading_zero_id_ex : match_expr_line ("{""bvar"":1,""ie"":03}" ++ nl) = None.
Proof. vm_compute. reflexivity. Qed.
Example match_leading_zero_level_ex :
  match_expr_line ("{""const"":{""name"":2,""us"":[1,00]},""ie"":3}" ++ nl) = None.
Proof. vm_compute. reflexivity. Qed.
Example match_canonical_zero_ex :
  match_expr_line ("{""app"":{""arg"":0,""fn"":2},""ie"":3}" ++ nl) = Some (LExpr 3 (LEApp 2 0), "").
Proof. vm_compute. reflexivity. Qed.
(** Blanks, a missing newline, a trailing comma and the other shapes are
    left to the general route as well. *)
Example match_blank_ex : match_expr_line ("{""bvar"": 1,""ie"":3}" ++ nl) = None.
Proof. vm_compute. reflexivity. Qed.
Example match_no_newline_ex : match_expr_line "{""bvar"":1,""ie"":3}" = None.
Proof. vm_compute. reflexivity. Qed.
Example match_trailing_comma_ex :
  match_expr_line ("{""const"":{""name"":2,""us"":[1,]},""ie"":3}" ++ nl) = None.
Proof. vm_compute. reflexivity. Qed.
Example match_other_shape_ex :
  match_expr_line (print_line (jenc_line (LExpr 5 (LEProj 1 0 2))) "") = None.
Proof. vm_compute. reflexivity. Qed.
