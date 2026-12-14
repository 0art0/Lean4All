(* Distributed under the terms of the MIT license. *)
(** Run 262, T1: cumulative containers.  A family container now registers
    when its non-family parameter sorts and the leaf sort of its family
    parameter are only BELOW the container's sort ([lvl_leb], syntactic,
    increment-aware), and when the products of the family type are only
    cumulative ([topsort B ≤ s2]).  The converse direction (container sort
    ≤ leaf) is the guard [cleaf] of [co_cc]; a use site discharges it under
    the constraints ([cuseb]).  Tests on the REAL quoted containers of the
    elaborated [typing] environment, each in the environment of its own
    declaration (plus [list] where a field mentions it).  For those that
    still do not register, the exact failing check is recorded. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShape.
Local Open Scope bs_scope.

Module ModelContCumulTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Set Default Goal Selector "!".
Local Infix "+++" := List.app (right associativity, at level 60).

Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

(** The declaration [n] of the real environment, followed by [m] if any. *)
Definition env2 (n m : ident) : global_declarations :=
  firstn 1 (from_name n el_rest_b) +++ (if m == "" then [] else firstn 1 (from_name m el_rest_b)).

Definition reg2 (n m : ident) : list ((ident × nat) × nat) :=
  map (fun c => (c.(ce_kn).2, c.(ce_p1), c.(ce_nq))) (cs_of (env2 n m)).

(** ** Containers that now register *)

Definition ral_env : global_declarations := Eval vm_compute in env2 "All" "list".
Lemma ral_env_eq : ral_env = env2 "All" "list".
Proof. vm_compute. reflexivity. Qed.

(** [All@{77 78} (A : Type@{77}) (P : A -> Type@{78}) : list A -> Type@{max(Set,77,78)}]:
    its parameter sort 77 and its leaf sort 78 are only below the container sort. *)
Lemma ral_reg : reg2 "All" "list" = [("All", 1, 0); ("list", 0, 0)].
Proof. vm_compute. reflexivity. Qed.

Lemma ral_cont : cont_okb ral_env.
Proof. vm_compute. reflexivity. Qed.

Lemma ral_cont_ok c cs : cs_of ral_env = c :: cs -> cont_ok (fun _ => True) (genv_of ral_env) c.
Proof. intros e. pose proof (cs_env ral_env ral_cont) as h. rw e in h. exact (fst h). Qed.

Lemma ra2_reg : reg2 "All2" "list" = [("All2", 2, 0); ("list", 0, 0)].
Proof. vm_compute. reflexivity. Qed.

(** [prod] registers at both parameters (run 266: every passing position;
    see also [ModelContNooccTests.rp_reg]). *)
Lemma rpr_reg : reg2 "prod" "" = [("prod", 0, 1); ("prod", 1, 0)].
Proof. vm_compute. reflexivity. Qed.

(** ** Containers that still do not register: the exact failing checks

    [detail env p1] returns, for the first block of [env] at family
    position [p1], with [ok := ce_okb (cs_of rest)]:
    the registered prefix containers, [fields_smallb], the heads of the
    constructor fields that are not [fsmallb] (the family field and the
    recursive ones are skipped by [skipF] in [fields_smallb]), the heads of
    the parameters failing [qsortsb], and the failing [pi_okb] items. *)
Definition hd (t : term) : string :=
  match t with
  | tRel _ => "rel" | tSort _ => "sort" | tProd _ _ _ _ _ => "prod" | tLambda _ _ _ _ _ _ => "lam"
  | tApp _ _ _ _ _ _ _ => "app" | tConst c _ => "const:" ++ c.2 | tInd i _ _ => "ind:" ++ i.(inductive_mind).2
  | _ => "other" end.

Fixpoint pi_why ok s0 (i : nat) (t : term) : list string :=
  match t with
  | tProd _ s1 s2 D B =>
    (if negb (Sort.is_propositional s2) then [] else ["s2-prop"]) +++
    (if lvl_leb (topsort B) s2 then [] else ["topsort(B)>s2"]) +++
    (if lift0 i (lowr i D) == D then [] else ["dom-dep"]) +++
    (if fsmallb ok (lowr i D) then [] else ["dom-notsmall:" ++ hd (lowr i D)]) +++ pi_why ok s0 (S i) B
  | tSort s => if negb (Sort.is_propositional s) && lvl_leb s s0 then [] else ["leaf>s0"]
  | _ => ["leaf-notsort:" ++ hd t] end.

Definition detail (decls : global_declarations) (p1 : nat) :=
  match decls with
  | (kn, InductiveDecl md) :: rest =>
    let s0 := blk_sort md in let ok := ce_okb (cs_of rest) s0 in let nq := md.(ind_npars) - S p1 in
    (map (fun c => c.(ce_kn).2) (cs_of rest),
     fields_smallb ok (skipF kn md p1) nq md,
     flat_map (fun idecl => flat_map (fun cdecl =>
        map (fun d => hd d.(decl_type)) (filter (fun d => negb (fsmallb ok d.(decl_type))) (ctel cdecl)))
        idecl.(ind_ctors)) md.(ind_bodies),
     map (fun d => hd d.(decl_type)) (filter (fun d => negb (qsortsb s0 [d])) (famQ1 md p1 +++ famQ2 md p1)),
     pi_why ok s0 0 (famdP md p1 s0).(decl_type))
  | _ => ([], false, [], [], []) end.

(** [All2i] fails only on its [nat] start index: a parameter and a family
    domain of type [nat], which [fsmallb] (registered containers and
    variables only) does not accept. *)
Lemma ra2i_detail : detail (env2 "All2i" "list") 2 =
  (["list"], true, ["app"; "ind:All2i"], ["ind:nat"], ["dom-notsmall:ind:nat"]).
Proof. vm_compute. reflexivity. Qed.

(** [All_local_env], [ctx_inst], [conv_ctx_inst], [All_local_env_c],
    [All_def_type_c] fail on fields, parameters and family domains of type
    [context], [term], [judgment], [aname], ... : earlier non-container
    inductives and constants, which need the environment oracle
    ([fsmall2b]) in registration. *)
Lemma rale_detail : detail (env2 "All_local_env" "") 0 =
  ([], false,
   ["const:context"; "ind:binder_annot"; "const:t"; "ind:term"; "ind:All_local_env"; "app";
    "const:context"; "ind:binder_annot"; "const:t"; "ind:term"; "ind:term"; "ind:All_local_env"; "app"],
   [], ["dom-notsmall:const:context"; "dom-notsmall:const:judgment"]).
Proof. vm_compute. reflexivity. Qed.

Lemma rci_detail : detail (env2 "ctx_inst" "") 0 =
  ([], false,
   ["const:aname"; "const:t"; "ind:term"; "ind:term"; "ind:list"; "const:context"; "app"; "ind:ctx_inst";
    "const:aname"; "const:t"; "ind:term"; "ind:term"; "ind:list"; "const:context"; "ind:ctx_inst"],
   ["const:context"],
   ["dom-notsmall:const:context"; "dom-notsmall:ind:term"; "dom-notsmall:ind:term"]).
Proof. vm_compute. reflexivity. Qed.

Lemma rcci_detail : detail (env2 "conv_ctx_inst" "") 0 =
  ([], false,
   ["const:aname"; "const:t"; "ind:term"; "ind:term"; "ind:term"; "ind:list"; "ind:list"; "const:context";
    "app"; "ind:conv_ctx_inst"; "const:aname"; "const:t"; "ind:term"; "ind:term"; "ind:list"; "ind:list";
    "const:context"; "ind:conv_ctx_inst"],
   ["const:context"],
   ["dom-notsmall:const:context"; "dom-notsmall:ind:term"; "dom-notsmall:ind:term"; "dom-notsmall:ind:term"]).
Proof. vm_compute. reflexivity. Qed.

Lemma ralec_detail : detail (env2 "All_local_env_c" "") 0 =
  ([], false,
   ["const:context"; "ind:binder_annot"; "ind:t_"; "ind:term"; "ind:t_"; "ind:Box"; "app";
    "ind:All_local_env_c"; "const:context"; "ind:binder_annot"; "ind:t_"; "ind:term"; "ind:term";
    "ind:t_"; "ind:Box"; "app"; "app"; "ind:All_local_env_c"],
   [], ["dom-notsmall:const:context"; "dom-notsmall:ind:term"; "dom-notsmall:ind:term"]).
Proof. vm_compute. reflexivity. Qed.

Lemma radt_detail : detail (env2 "All_def_type_c" "") 0 =
  ([], false, ["ind:def"; "ind:t_"; "app"; "ind:Box"; "app"; "ind:All_def_type_c"],
   ["const:context"], ["dom-notsmall:const:context"; "dom-notsmall:ind:term"; "dom-notsmall:ind:term"]).
Proof. vm_compute. reflexivity. Qed.

End ModelContCumulTests.
