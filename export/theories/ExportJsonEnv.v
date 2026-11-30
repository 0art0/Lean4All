(* Distributed under the terms of the MIT license. *)
(** * Export format: environments (JSON)

    An environment file of the [rocq4all] dialect is

<<
    {"meta":{"exporter":{..},"format":{"dialect":{"name":"rocq4all","version":"2"},"version":"3.1.0"},"rocq":{..}}}
    term lines                                              the levels and universes of the header
    {"univs":{"cstrs":[{"l":u,"r":v,"type":"le"|"eq"}],"levels":[l..]}}
    term lines                                              the names of the retroknowledge
    {"retro":{"array":n|null,"eq":n|null,"float":n|null,"int":n|null,"quot":n|null,"quotMk":n|null,"string":n|null}}
    (term lines, then {"rconst":{..}} or {"rinductive":{..}})*
>>

    with the declaration records

<<
    {"rconst":{"body":e|null,"name":n,"relevance":r,"type":e,"univs":U}}
    {"rinductive":{"bodies":[IB],"finite":"finite"|"cofinite"|"bifinite","name":n,"npars":p,
                   "params":CTX,"univs":U,"variance":null|[v..]}}
    U   = "mono" | {"poly":{"cstrs":[C..],"names":[n..]}}
    IB  = {"ctors":[CB],"indices":CTX,"kelim":"sprop"|"prop"|"any","name":s,"projs":[PB],
           "relevance":r,"sort":e,"type":e}
    CB  = {"args":CTX,"arity":k,"indices":[e..],"name":s,"type":e}
    PB  = {"name":s,"relevance":r,"type":e}
    CTX = [{"body":e|null,"name":n,"relevance":r,"type":e}..]        stored order
>>

    where [e] is an expression id, [n] a name id (a kername for the
    [name] of a declaration and the retroknowledge, a binder name in
    contexts and universe declarations), [l] a level id (a level of the
    context set: a leaf without [succ]), [u], [v] level ids of universes
    (the sides of a constraint), [s] a string, and [relevance] is absent
    for [Relevant].  The sort of an inductive body is the expression
    [tSort] of it.  Term lines are those of [ExportJsonTerm]; a record
    refers to earlier lines only.  Declarations are printed oldest first
    and the parser conses them, so the parsed list is in [Ast.Env] order
    (newest first).  The printer prints the terms, names and levels of a
    line right before it, memoizing names and levels across the whole
    file.

    The meta line is read by [ExportMeta]; the parser requires
    [format.dialect] to be the object [{"name":"rocq4all","version":"2"}]
    (other keys inside it are ignored, as in every inner object) and does
    not look at the other members ([parse_env_meta]).  The parser state
    has a header phase: the first non-term line must be [univs], the
    second [retro], then declarations.  Term lines are accepted in every
    phase, since the header refers to levels and names.

    The round trip is exact up to the universe sets, which are AVL trees
    and come back only up to [Equal] ([env_equiv]); concretely, the parser
    returns [canon_env Σ].  Conversely, every parsed environment is
    exportable ([parse_env_exportable]), so printing it again is again
    read back ([parse_print_parse]).

    Main results: [parse_print_env_canon], [parse_print_env],
    [print_env_injective], [env_equiv_dec_spec],
    [parse_print_env_checked], [parse_env_exportable],
    [parse_print_parse], [canon_env_idem], [print_env_canon], and
    [parse_env_meta] for the disjointness of the two dialects.  The
    specification of the format is [export/FORMAT.md]; [env_equiv_dec]
    compares the printed strings. *)
From Stdlib Require Import List NArith Lia MSetProperties SetoidList.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames UnivConstraintType Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Export ExportMeta ExportJsonTerm.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

(** ** Exportable declarations *)

Definition exportable_oterm (o : option term) : bool :=
  match o with None => true | Some t => exportable t end.

Definition exportable_cdecl (d : context_decl) : bool :=
  exportable_oterm (decl_body d) && exportable (decl_type d).

Definition exportable_ctx (Γ : context) : bool := forallb exportable_cdecl Γ.

Definition exportable_cbody (c : constructor_body) : bool :=
  exportable_ctx (cstr_args c) && forallb exportable (cstr_indices c) && exportable (cstr_type c).

Definition exportable_pbody (p : projection_body) : bool := exportable (proj_type p).

Definition exportable_ibody (b : one_inductive_body) : bool :=
  exportable_ctx (ind_indices b) && exportable (ind_type b) &&
  forallb exportable_cbody (ind_ctors b) && forallb exportable_pbody (ind_projs b).

Definition exportable_decl (d : global_decl) : bool :=
  match d with
  | ConstantDecl c => exportable (cst_type c) && exportable_oterm (cst_body c)
  | InductiveDecl m => exportable_ctx (ind_params m) && forallb exportable_ibody (ind_bodies m)
  end.

Definition exportable_env (Σ : global_env) : bool :=
  forallb (fun kd => exportable_decl (snd kd)) (declarations Σ).

(** ** References: ids resolved through the table *)

Definition jdec_ref {A} (lookup : N -> option A) (j : json) : option A :=
  match j with
  | JNum n => lookup n
  | _ => None
  end.

Definition c_ref {A} (lookup : N -> option A) : jcodec (fun i a => lookup i = Some a) :=
  mk_jcodec JNum (jdec_ref lookup) (fun b a h => h).

(** The sort of an inductive body is the expression [tSort] of it. *)
Definition sort_of (tb : table) (i : N) : option sort :=
  match expr_of tb i with
  | Some (tSort s) => Some s
  | _ => None
  end.

Definition bname_of (tb : table) (i : N) : option name := obind (name_of tb i) decode_binder.

(** A level of a context set is a leaf without [succ]. *)
Definition level_of (tb : table) (i : N) : option Level.t := obind (chain_of tb i) level_of_chain.

Definition universe_of (tb : table) (i : N) : option Universe.t := universe_step (chain_of tb) i.

Definition sort_rel (tb : table) (i : N) (s : sort) : Prop := sort_of tb i = Some s.
Definition bname_rel (tb : table) (i : N) (n : name) : Prop := bname_of tb i = Some n.
Definition lvl_rel (tb : table) (i : N) (l : Level.t) : Prop := level_of tb i = Some l.

(** ** Header and declaration codecs

    For a table [tb]: the printer side holds ids, the parser side the
    Template records.  The encoders do not depend on the table. *)

Definition udecl_rel_tb (tb : table) := udecl_rel (bname_rel tb) (cstr_rel (univ_rel tb)).

Definition c_udecl (tb : table) : jcodec (udecl_rel_tb tb) :=
  c_univdecl (c_ref (bname_of tb)) (c_cstr (c_ref (universe_of tb))).

Definition c_univs_line_tb (tb : table) : jcodec (ctxset_rel (lvl_rel tb) (cstr_rel (univ_rel tb))) :=
  c_univs_line (c_ref (level_of tb)) (c_cstr (c_ref (universe_of tb))).

Definition c_retro_line_tb (tb : table) : jcodec (retro_rel (kn_rel tb)) :=
  c_retro_line (c_ref (kn_of tb)) (fun _ => eq_refl).

(** [(body, (binder, type))]. *)
Definition cdecl_tuple (d : context_decl) := (decl_body d, (decl_name d, decl_type d)).

Definition cdecl_rel (tb : table) (b : option N * ((N * relevance) * N)) (d : context_decl) : Prop :=
  prod_rel (option_rel (expr_rel tb)) (prod_rel (aname_rel (bname_rel tb)) (expr_rel tb)) b (cdecl_tuple d).

Definition c_cdecl (tb : table) :=
  c_object
    (c_fiso (c_fpair (c_field "body" (c_option (c_ref (expr_of tb)) (fun _ => eq_refl)))
               (c_fpair (f_aname (c_ref (bname_of tb))) (c_field "type" (c_ref (expr_of tb))) eq_refl) eq_refl)
       (fun b => b) cdecl_tuple
       (fun x => {| decl_name := fst (snd x); decl_body := fst x; decl_type := snd (snd x) |})
       (fun d => match d with mkdecl _ _ _ => eq_refl end)).

(** [(args, (arity, (indices, (name, type))))]. *)
Definition cbody_tuple (c : constructor_body) :=
  (cstr_args c, (cstr_arity c, (cstr_indices c, (cstr_name c, cstr_type c)))).

Definition cbody_rel (tb : table)
  (b : list (option N * ((N * relevance) * N)) * (nat * (list N * (ident * N)))) (c : constructor_body) : Prop :=
  prod_rel (Forall2 (cdecl_rel tb)) (prod_rel eq (prod_rel (Forall2 (expr_rel tb)) (prod_rel eq (expr_rel tb))))
    b (cbody_tuple c).

Definition c_cbody (tb : table) :=
  c_object
    (c_fiso (c_fpair (c_field "args" (c_list (c_cdecl tb)))
               (c_fpair (c_field "arity" c_nat)
                  (c_fpair (c_field "indices" (c_list (c_ref (expr_of tb))))
                     (c_fpair (c_field "name" c_string) (c_field "type" (c_ref (expr_of tb))) eq_refl)
                     eq_refl) eq_refl) eq_refl)
       (fun b => b) cbody_tuple
       (fun x => {| cstr_name := fst (snd (snd (snd x))); cstr_args := fst x; cstr_indices := fst (snd (snd x));
                    cstr_type := snd (snd (snd (snd x))); cstr_arity := fst (snd x) |})
       (fun c => match c with Build_constructor_body _ _ _ _ _ => eq_refl end)).

(** [(name, (relevance, type))]. *)
Definition pbody_tuple (p : projection_body) := (proj_name p, (proj_relevance p, proj_type p)).

Definition pbody_rel (tb : table) (b : ident * (relevance * N)) (p : projection_body) : Prop :=
  prod_rel eq (prod_rel eq (expr_rel tb)) b (pbody_tuple p).

Definition c_pbody (tb : table) :=
  c_object
    (c_fiso (c_fpair (c_field "name" c_string) (c_fpair f_relevance (c_field "type" (c_ref (expr_of tb))) eq_refl)
               eq_refl)
       (fun b => b) pbody_tuple
       (fun x => {| proj_name := fst x; proj_relevance := fst (snd x); proj_type := snd (snd x) |})
       (fun p => match p with Build_projection_body _ _ _ => eq_refl end)).

(** [(ctors, (indices, (kelim, (name, (projs, (relevance, (sort, type)))))))]. *)
Definition ibody_tuple (b : one_inductive_body) :=
  (ind_ctors b, (ind_indices b, (ind_kelim b, (ind_name b, (ind_projs b, (ind_relevance b,
    (ind_sort b, ind_type b))))))).

Definition ibody_rel (tb : table)
  (b : list (list (option N * ((N * relevance) * N)) * (nat * (list N * (ident * N)))) *
       (list (option N * ((N * relevance) * N)) * (allowed_eliminations * (ident *
       (list (ident * (relevance * N)) * (relevance * (N * N)))))))
  (x : one_inductive_body) : Prop :=
  prod_rel (Forall2 (cbody_rel tb)) (prod_rel (Forall2 (cdecl_rel tb)) (prod_rel eq (prod_rel eq
    (prod_rel (Forall2 (pbody_rel tb)) (prod_rel eq (prod_rel (sort_rel tb) (expr_rel tb)))))))
    b (ibody_tuple x).

Definition c_ibody (tb : table) :=
  c_object
    (c_fiso (c_fpair (c_field "ctors" (c_list (c_cbody tb)))
               (c_fpair (c_field "indices" (c_list (c_cdecl tb)))
                  (c_fpair (c_field "kelim" c_kelim)
                     (c_fpair (c_field "name" c_string)
                        (c_fpair (c_field "projs" (c_list (c_pbody tb)))
                           (c_fpair f_relevance
                              (c_fpair (c_field "sort" (c_ref (sort_of tb))) (c_field "type" (c_ref (expr_of tb)))
                                 eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl)
       (fun b => b) ibody_tuple
       (fun x => {| ind_name := fst (snd (snd (snd x))); ind_indices := fst (snd x);
                    ind_sort := fst (snd (snd (snd (snd (snd (snd x))))));
                    ind_type := snd (snd (snd (snd (snd (snd (snd x))))));
                    ind_kelim := fst (snd (snd x)); ind_ctors := fst x;
                    ind_projs := fst (snd (snd (snd (snd x))));
                    ind_relevance := fst (snd (snd (snd (snd (snd x))))) |})
       (fun b => match b with Build_one_inductive_body _ _ _ _ _ _ _ _ => eq_refl end)).

(** [(bodies, (finite, (name, (npars, (params, (univs, variance))))))]. *)
Definition rind_tuple (km : kername * mutual_inductive_body) :=
  let m := snd km in
  (ind_bodies m, (ind_finite m, (fst km, (ind_npars m, (ind_params m, (ind_universes m, (ind_variance m, ind_npars_rec m))))))).

Definition rind_rel (tb : table) b (km : kername * mutual_inductive_body) : Prop :=
  prod_rel (Forall2 (ibody_rel tb)) (prod_rel eq (prod_rel (kn_rel tb) (prod_rel eq
    (prod_rel (Forall2 (cdecl_rel tb)) (prod_rel (udecl_rel_tb tb) (prod_rel eq eq)))))) b (rind_tuple km).

Definition c_rind (tb : table) :=
  c_object
    (c_fiso (c_fpair (c_field "bodies" (c_list (c_ibody tb)))
               (c_fpair (c_field "finite" c_finite)
                  (c_fpair (c_field "name" (c_ref (kn_of tb)))
                     (c_fpair (c_field "npars" c_nat)
                        (c_fpair (c_field "params" (c_list (c_cdecl tb)))
                           (c_fpair (c_field "univs" (c_udecl tb))
                             (c_fpair (c_field "variance" c_ovariance) (c_field "npars_rec" c_nat) eq_refl) eq_refl)
                           eq_refl) eq_refl) eq_refl) eq_refl) eq_refl)
       (fun b => b) rind_tuple
       (fun x => (fst (snd (snd x)),
                  {| ind_finite := fst (snd x); ind_npars := fst (snd (snd (snd x))); ind_npars_rec := snd (snd (snd (snd (snd (snd (snd x))))));
                     ind_params := fst (snd (snd (snd (snd x)))); ind_bodies := fst x;
                     ind_universes := fst (snd (snd (snd (snd (snd x)))));
                     ind_variance := fst (snd (snd (snd (snd (snd (snd x)))))) |}))
       (fun km => match km with (_, Build_mutual_inductive_body _ _ _ _ _ _ _) => eq_refl end)).

(** [(((abbrev, height), opaque), (body, (name, (quot, (relevance, (type, univs))))))]. *)
Definition rconst_tuple (kc : kername * constant_body) :=
  let c := snd kc in (((cst_abbrev c, cst_height c), cst_opaque c), (cst_body c, (fst kc, (cst_quot c, (cst_relevance c, (cst_type c, cst_universes c)))))).

Definition rconst_rel (tb : table) b (kc : kername * constant_body) : Prop :=
  prod_rel (prod_rel (prod_rel eq eq) eq) (prod_rel (option_rel (expr_rel tb)) (prod_rel (kn_rel tb) (prod_rel eq (prod_rel eq (prod_rel (expr_rel tb) (udecl_rel_tb tb))))))
    b (rconst_tuple kc).

Definition c_rconst (tb : table) :=
  c_object
    (c_fiso (c_fpair (c_fpair (c_fpair (c_lofield "abbrev" c_bool negb false ltac:(intros []; cbn; congruence))
      (c_lofield "height" c_nat (Nat.eqb 0) 0 (fun a h => eq_sym (proj1 (Nat.eqb_eq 0 a) h))) eq_refl)
      (c_lofield "opaque" c_bool negb false ltac:(intros []; cbn; congruence)) eq_refl)
      (c_fpair (c_field "body" (c_option (c_ref (expr_of tb)) (fun _ => eq_refl)))
               (c_fpair (c_field "name" (c_ref (kn_of tb)))
                  (c_fpair f_quot
                     (c_fpair f_relevance (c_fpair (c_field "type" (c_ref (expr_of tb))) (c_field "univs" (c_udecl tb))
                                             eq_refl) eq_refl) eq_refl) eq_refl) eq_refl)
       eq_refl)
       (fun b => b) rconst_tuple
       (fun hx => let '(height, x) := hx in (fst (snd x),
                  {| cst_type := fst (snd (snd (snd (snd x)))); cst_body := fst x;
                     cst_universes := snd (snd (snd (snd (snd x)))); cst_relevance := fst (snd (snd (snd x)));
                     cst_quot := fst (snd (snd x)) ; cst_height := snd (fst height); cst_abbrev := fst (fst height); cst_opaque := snd height  |}))
       (fun kc => match kc with (_, Build_constant_body _ _ _ _ _ _ _ _) => eq_refl end)).

Definition c_rconst_line (tb : table) := c_tagged "rconst" (c_rconst tb).
Definition c_rind_line (tb : table) := c_tagged "rinductive" (c_rind tb).

(** The printer prints references as numbers: the encoders do not depend
    on the table. *)
Lemma jenc_univs_line_tb tb b : jenc (c_univs_line_tb tb) b = jenc (c_univs_line_tb empty_table) b.
Proof. reflexivity. Qed.

Lemma jenc_retro_line_tb tb b : jenc (c_retro_line_tb tb) b = jenc (c_retro_line_tb empty_table) b.
Proof. reflexivity. Qed.

Lemma jenc_rconst_line tb b : jenc (c_rconst_line tb) b = jenc (c_rconst_line empty_table) b.
Proof. reflexivity. Qed.

Lemma jenc_rind_line tb b : jenc (c_rind_line tb) b = jenc (c_rind_line empty_table) b.
Proof. reflexivity. Qed.

(** ** The meta line *)

Definition c_dialect : ljcodec (string * string) :=
  c_object (c_lfpair (c_field "name" c_string) (c_field "version" c_string) eq_refl).

(** [{"name":"rocq4all","version":"2"}]. *)
Definition rocq_dialect : json := jenc c_dialect ("rocq4all", "2").

Definition dialect_ok (d : json) : bool :=
  match jdec c_dialect d with
  | Some (n, v) => String.eqb n "rocq4all" && String.eqb v "2"
  | None => false
  end.

(** The meta members of a [rocq4all] file: [format.dialect] is the
    [rocq4all] dialect, version [2]. *)
Definition rocq_meta_wf (m : list (string * json)) : bool :=
  match meta_format m with
  | Some fmt =>
    match format_dialect fmt with
    | Some d => dialect_ok d
    | None => false
    end
  | None => false
  end.

Lemma rocq_meta_wf_dialect m : rocq_meta_wf m = true -> meta_has_dialect m = true.
Proof.
  unfold rocq_meta_wf, meta_has_dialect. destruct (meta_format m) as [fmt|]; [|discriminate].
  now destruct (format_dialect fmt).
Qed.

Definition rocq_meta : list (string * json) :=
  [("exporter", JObj [("name", JStr "rocq4all-export"); ("version", JStr "1.0.0")]);
   ("format", JObj [("dialect", rocq_dialect); ("version", JStr "3.1.0")]);
   ("rocq", JObj [("version", JStr "9.4")])].

Lemma rocq_meta_ok : rocq_meta_wf rocq_meta = true.
Proof. reflexivity. Qed.

(** ** The parser *)

Record rstate := mk_rstate {
  rs_table : table;
  rs_univs : option ContextSet.t;
  rs_retro : option Retroknowledge.t;
  rs_decls : global_declarations }.

Definition set_table (st : rstate) (tb : table) : rstate :=
  mk_rstate tb (rs_univs st) (rs_retro st) (rs_decls st).

Definition decl_line (tb : table) (j : json) : option (kername * global_decl) :=
  match jdec (c_rconst_line tb) j with
  | Some (kn, c) => Some (kn, ConstantDecl c)
  | None =>
    match jdec (c_rind_line tb) j with
    | Some (kn, m) => Some (kn, InductiveDecl m)
    | None => None
    end
  end.

(** The header phase: [univs], then [retro], then declarations. *)
Definition header_or_decl (st : rstate) (j : json) : option rstate :=
  let tb := rs_table st in
  match rs_univs st, rs_retro st with
  | None, _ =>
    option_map (fun u => mk_rstate tb (Some u) (rs_retro st) (rs_decls st)) (jdec (c_univs_line_tb tb) j)
  | Some _, None =>
    option_map (fun r => mk_rstate tb (rs_univs st) (Some r) (rs_decls st)) (jdec (c_retro_line_tb tb) j)
  | Some _, Some _ =>
    option_map (fun kd => mk_rstate tb (rs_univs st) (rs_retro st) (kd :: rs_decls st)) (decl_line tb j)
  end.

Definition is_term_line (j : json) : bool :=
  match j with
  | JObj kvs => has_key "ie" kvs || has_key "il" kvs || has_key "in" kvs
  | _ => false
  end.

(** Term lines in every phase; a line of a term table that does not
    resolve is an error. *)
Definition env_step (st : rstate) (j : json) : option rstate :=
  match parse_term_line (rs_table st) j with
  | Some tb => Some (set_table st tb)
  | None => if is_term_line j then None else header_or_decl st j
  end.

Lemma rstate_eta st : set_table st (rs_table st) = st.
Proof. now destruct st. Qed.

#[export] Instance env_line_state : LineState rstate :=
  {| ls_table := rs_table; ls_update := set_table; ls_step := env_step;
     ls_table_update _ _ := eq_refl; ls_update_update _ _ _ := eq_refl;
     ls_update_table := rstate_eta;
     ls_step_term st j tb h := ltac:(unfold env_step; now rewrite h) |}.

Definition init_rstate : rstate := mk_rstate empty_table None None [].

Definition env_of_state (st : rstate) : option global_env :=
  match rs_univs st, rs_retro st with
  | Some u, Some r => Some {| universes := u; declarations := rs_decls st; retroknowledge := r |}
  | _, _ => None
  end.

(** The meta line, then the lines one at a time. *)
Definition parse_env (s : string) : option global_env :=
  match parse_line s with
  | Some (j, rest) =>
    match jdec_meta j with
    | Some m =>
      if rocq_meta_wf m then
        match run env_step rest init_rstate rest with
        | Some st => env_of_state st
        | None => None
        end
      else None
    | None => None
    end
  | None => None
  end.

(** The first line of a [rocq4all] file is its meta line, as
    [ExportMeta] decodes it, and it carries the dialect. *)
Lemma parse_env_meta s Σ :
  parse_env s = Some Σ -> exists m rest, parse_line s = Some (jenc_meta m, rest) /\ rocq_meta_wf m = true.
Proof.
  unfold parse_env. destruct (parse_line s) as [[j rest]|]; [|discriminate].
  destruct (jdec_meta j) as [m|] eqn:hm; [|discriminate].
  destruct (rocq_meta_wf m) eqn:hw; [|discriminate]. intros _.
  apply jdec_meta_inv in hm. subst. now exists m, rest.
Qed.

Corollary parse_env_has_dialect s Σ :
  parse_env s = Some Σ -> exists m rest, parse_line s = Some (jenc_meta m, rest) /\ meta_has_dialect m = true.
Proof.
  intros h. destruct (parse_env_meta s Σ h) as (m & rest & e & hw).
  exists m, rest. split; [exact e|]. now apply rocq_meta_wf_dialect.
Qed.

(** ** The printer

    One printer state for the whole file: header and declaration lines
    leave the memo tables and the next ids alone. *)

Definition push (j : json) (ws : wstate) : wstate :=
  mk_wstate (w_names ws) (w_next_name ws) (w_levels ws) (w_next_level ws) (w_next_expr ws) (j :: w_out ws).

(** The lines of the references, then the line itself. *)
Definition lineW {B} (enc : B -> json) (f : W B) (ws : wstate) : wstate :=
  let '(ws, b) := f ws in push (enc b) ws.

Definition levelW (l : Level.t) : W N := emit_ltree (ltree_of_level l).

Definition bnameW (n : name) : W N := emit_name (encode_binder n).

Definition cstrW (c : UnivConstraint.t) : W (N * ConstraintType.t * N) :=
  mapW (fun x => (fst x, snd (snd x), fst (snd x)))
    (pairW (universeW (fst (fst c))) (pairW (universeW (snd c)) (retW (snd (fst c))))).

Definition ctxsetW (cs : ContextSet.t) : W (list N * list (N * ConstraintType.t * N)) :=
  pairW (listW levelW (LevelSet.elements (fst cs))) (listW cstrW (UnivConstraintSet.elements (snd cs))).

Definition udeclW (d : universes_decl) : W (option (list N * list (N * ConstraintType.t * N))) :=
  match d with
  | Monomorphic_ctx => retW None
  | Polymorphic_ctx (ns, cs) => mapW Some (pairW (listW bnameW ns) (listW cstrW (UnivConstraintSet.elements cs)))
  end.

Definition retroW (r : Retroknowledge.t) : W (retro_tuple_ty N) :=
  pairW (optW knW (Retroknowledge.retro_array r)) (pairW (optW knW (Retroknowledge.retro_eq r))
    (pairW (optW knW (Retroknowledge.retro_float64 r)) (pairW (optW knW (Retroknowledge.retro_int63 r))
      (pairW (optW knW (Retroknowledge.retro_quot r)) (pairW (optW knW (Retroknowledge.retro_quot_mk r))
        (optW knW (Retroknowledge.retro_string r))))))).

Definition cdeclW (d : context_decl) :=
  pairW (optW print_term (decl_body d)) (pairW (binderW (decl_name d)) (print_term (decl_type d))).

Definition ctxW (Γ : context) := listW cdeclW Γ.

Definition cbodyW (c : constructor_body) :=
  pairW (ctxW (cstr_args c)) (pairW (retW (cstr_arity c)) (pairW (listW print_term (cstr_indices c))
    (pairW (retW (cstr_name c)) (print_term (cstr_type c))))).

Definition pbodyW (p : projection_body) :=
  pairW (retW (proj_name p)) (pairW (retW (proj_relevance p)) (print_term (proj_type p))).

Definition ibodyW (b : one_inductive_body) :=
  pairW (listW cbodyW (ind_ctors b)) (pairW (ctxW (ind_indices b)) (pairW (retW (ind_kelim b))
    (pairW (retW (ind_name b)) (pairW (listW pbodyW (ind_projs b)) (pairW (retW (ind_relevance b))
      (pairW (print_term (tSort (ind_sort b))) (print_term (ind_type b)))))))).

Definition rindW (kn : kername) (m : mutual_inductive_body) :=
  pairW (listW ibodyW (ind_bodies m)) (pairW (retW (ind_finite m)) (pairW (knW kn)
    (pairW (retW (ind_npars m)) (pairW (ctxW (ind_params m))
      (pairW (udeclW (ind_universes m)) (pairW (retW (ind_variance m)) (retW (ind_npars_rec m)))))))).

Definition rconstW (kn : kername) (c : constant_body) :=
  pairW (retW ((cst_abbrev c, cst_height c), cst_opaque c)) (pairW (optW print_term (cst_body c)) (pairW (knW kn) (pairW (retW (cst_quot c)) (pairW (retW (cst_relevance c))
    (pairW (print_term (cst_type c)) (udeclW (cst_universes c))))))).

Definition print_decl (kd : kername * global_decl) (ws : wstate) : wstate :=
  match snd kd with
  | ConstantDecl c => lineW (jenc (c_rconst_line empty_table)) (rconstW (fst kd) c) ws
  | InductiveDecl m => lineW (jenc (c_rind_line empty_table)) (rindW (fst kd) m) ws
  end.

Definition print_header (Σ : global_env) (ws : wstate) : wstate :=
  lineW (jenc (c_retro_line_tb empty_table)) (retroW (retroknowledge Σ))
    (lineW (jenc (c_univs_line_tb empty_table)) (ctxsetW (universes Σ)) ws).

Definition print_decls (decls : global_declarations) (ws : wstate) : wstate :=
  fold_left (fun ws kd => print_decl kd ws) (List.rev' decls) ws.

Definition print_env_lines (Σ : global_env) : list json :=
  List.rev' (w_out (print_decls (declarations Σ) (print_header Σ empty_wstate))).

Definition print_env (Σ : global_env) : string := print_lines (jenc_meta rocq_meta :: print_env_lines Σ).

(** Printing refuses environments outside the format. *)
Definition print_env_checked (Σ : global_env) : option string :=
  if exportable_env Σ then Some (print_env Σ) else None.

(** ** Canonical forms: what the parser returns *)

Definition canon_cst (c : constant_body) : constant_body :=
  {| cst_type := cst_type c; cst_body := cst_body c;
     cst_universes := canon_univdecl (cst_universes c); cst_relevance := cst_relevance c;
     cst_quot := cst_quot c ; cst_height := cst_height c; cst_abbrev := cst_abbrev c; cst_opaque := cst_opaque c  |}.

Definition canon_mib (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := ind_finite m; ind_npars := ind_npars m; ind_npars_rec := ind_npars_rec m; ind_params := ind_params m;
     ind_bodies := ind_bodies m; ind_universes := canon_univdecl (ind_universes m);
     ind_variance := ind_variance m |}.

Definition canon_decl (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl c => ConstantDecl (canon_cst c)
  | InductiveDecl m => InductiveDecl (canon_mib m)
  end.

Definition canon_env (Σ : global_env) : global_env :=
  {| universes := canon_contextset (universes Σ);
     declarations := map (fun kd => (fst kd, canon_decl (snd kd))) (declarations Σ);
     retroknowledge := retroknowledge Σ |}.

(** ** Printing runs the parser *)

Local Abbreviation rprints := (@prints rstate env_line_state).

Section EnvPrints.
  Lemma prints_term t : exportable t = true -> rprints expr_rel (print_term t) t.
  Proof. apply print_term_prints. Qed.

  Lemma prints_oterm o :
    exportable_oterm o = true -> rprints (fun tb => option_rel (expr_rel tb)) (optW print_term o) o.
  Proof. intros h. apply prints_option. destruct o; [now apply prints_term|exact I]. Qed.

  Lemma prints_list_forallb {X B} (g : X -> bool) (R : table -> B -> X -> Prop) f l :
    (forall x, g x = true -> rprints R (f x) x) -> forallb g l = true ->
    rprints (fun tb => Forall2 (R tb)) (listW f l) l.
  Proof.
    intros hx h. apply prints_list. induction l as [|x l ih]; [constructor|].
    cbn in h. apply andb_prop in h as [h1 h2]. constructor; auto.
  Qed.

  Lemma prints_eq {X} (x : X) : rprints (fun _ => eq) (retW x) x.
  Proof. now apply prints_ret. Qed.

  Lemma prints_all {X B} (R : table -> B -> X -> Prop) f l :
    (forall x, rprints R (f x) x) -> rprints (fun tb => Forall2 (R tb)) (listW f l) l.
  Proof. intros hx. apply prints_list, Forall_forall. intros x _. apply hx. Qed.

  Lemma prints_level l : rprints lvl_rel (levelW l) l.
  Proof.
    eapply prints_weaken; [apply prints_ltree; now rewrite chain_of_ltree_level|].
    intros tb i [e _]. unfold lvl_rel, level_of. rewrite e, chain_of_ltree_level. reflexivity.
  Qed.

  Lemma prints_bname n : rprints bname_rel (bnameW n) n.
  Proof.
    eapply prints_weaken; [apply prints_name|].
    intros tb i e. unfold bname_rel, bname_of. unfold name_rel in e. rewrite e. apply decode_binder_encode_binder.
  Qed.

  Lemma prints_cstr c : rprints (fun tb => cstr_rel (univ_rel tb)) (cstrW c) c.
  Proof.
    unfold cstrW. eapply (prints_map _ _ _ _ (cstr_tuple c)).
    - apply prints_pair; [apply prints_universe|]. apply prints_pair; [apply prints_universe|].
      apply prints_eq.
    - intros tb [i [j k]] [hi [hj hk]]. cbn [fst snd] in *. split; [exact hi|]. split; [exact hj|exact hk].
  Qed.

  Lemma prints_ctxset cs :
    rprints (fun tb => ctxset_rel (lvl_rel tb) (cstr_rel (univ_rel tb))) (ctxsetW cs) (canon_contextset cs).
  Proof.
    eapply (prints_weaken _ _ _ (LevelSet.elements (fst cs), UnivConstraintSet.elements (snd cs))).
    - apply prints_pair; apply prints_all; [apply prints_level|apply prints_cstr].
    - intros tb [bls bcs] [hl hc]. now apply ctxset_rel_canon.
  Qed.

  Lemma prints_udecl d : rprints udecl_rel_tb (udeclW d) (canon_univdecl d).
  Proof.
    destruct d as [|[ns cs]]; cbn [udeclW].
    - apply prints_ret. intros tb. exact I.
    - eapply (prints_map _ _ _ _ (ns, UnivConstraintSet.elements cs)).
      + apply prints_pair; apply prints_all; [apply prints_bname|apply prints_cstr].
      + intros tb [bn bc] [hn hc]. apply (udecl_rel_canon _ _ (Polymorphic_ctx (ns, cs)) (Some (bn, bc))).
        split; assumption.
  Qed.

  Lemma prints_retro r : rprints (fun tb => retro_rel (kn_rel tb)) (retroW r) r.
  Proof.
    apply (prints_weaken (fun tb => prod_rel (option_rel (kn_rel tb)) (prod_rel (option_rel (kn_rel tb))
             (prod_rel (option_rel (kn_rel tb)) (prod_rel (option_rel (kn_rel tb)) (prod_rel (option_rel (kn_rel tb))
               (prod_rel (option_rel (kn_rel tb)) (option_rel (kn_rel tb)))))))) _ _ (retro_tuple r)); [|now intros].
    unfold retroW, retro_tuple.
    apply prints_pair; [|apply prints_pair; [|apply prints_pair; [|apply prints_pair; [|apply prints_pair;
      [|apply prints_pair]]]]]; apply prints_option;
      match goal with |- match ?o with _ => _ end => destruct o end; first [exact I|apply prints_kn].
  Qed.

  Lemma binder_aname tb b na : binder_rel tb b na -> aname_rel (bname_rel tb) b na.
  Proof.
    unfold binder_rel, binder_of, aname_rel, bname_rel, bname_of.
    destruct (name_of tb (fst b)) as [nm|]; cbn; [|discriminate].
    destruct (decode_binder nm) as [n|]; cbn; [|discriminate].
    intros [= <-]. split; reflexivity.
  Qed.

  Lemma prints_aname na : rprints (fun tb => aname_rel (bname_rel tb)) (binderW na) na.
  Proof. eapply prints_weaken; [apply prints_binder|]. intros tb b hb. now apply binder_aname. Qed.

  Lemma prints_cdecl d : exportable_cdecl d = true -> rprints cdecl_rel (cdeclW d) d.
  Proof.
    intros h. apply andb_prop in h as [h1 h2].
    eapply (prints_weaken _ _ _ (cdecl_tuple d)).
    apply prints_pair; [now apply prints_oterm|].
    apply prints_pair; [apply prints_aname|now apply prints_term].
    now intros.
  Qed.

  Lemma prints_ctx Γ : exportable_ctx Γ = true -> rprints (fun tb => Forall2 (cdecl_rel tb)) (ctxW Γ) Γ.
  Proof. intros h. apply (prints_list_forallb exportable_cdecl); [apply prints_cdecl|exact h]. Qed.

  Lemma prints_terms l :
    forallb exportable l = true -> rprints (fun tb => Forall2 (expr_rel tb)) (listW print_term l) l.
  Proof. intros h. apply (prints_list_forallb exportable); [apply prints_term|exact h]. Qed.

  Lemma prints_cbody c : exportable_cbody c = true -> rprints cbody_rel (cbodyW c) c.
  Proof.
    intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
    eapply (prints_weaken _ _ _ (cbody_tuple c)).
    apply prints_pair; [now apply prints_ctx|].
    apply prints_pair; [apply prints_eq|].
    apply prints_pair; [now apply prints_terms|].
    apply prints_pair; [apply prints_eq|now apply prints_term].
    now intros.
  Qed.

  Lemma prints_pbody p : exportable_pbody p = true -> rprints pbody_rel (pbodyW p) p.
  Proof.
    intros h. eapply (prints_weaken _ _ _ (pbody_tuple p)).
    apply prints_pair; [apply prints_eq|].
    apply prints_pair; [apply prints_eq|now apply prints_term].
    now intros.
  Qed.

  Lemma prints_isort s : rprints sort_rel (print_term (tSort s)) s.
  Proof.
    eapply prints_weaken; [now apply prints_term|].
    intros tb i e. unfold sort_rel, sort_of. unfold expr_rel in e. now rewrite e.
  Qed.

  Lemma prints_ibody b : exportable_ibody b = true -> rprints ibody_rel (ibodyW b) b.
  Proof.
    intros h. apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3].
    apply andb_prop in h as [h1 h2].
    eapply (prints_weaken _ _ _ (ibody_tuple b)).
    apply prints_pair; [apply (prints_list_forallb exportable_cbody); [apply prints_cbody|exact h3]|].
    apply prints_pair; [now apply prints_ctx|].
    apply prints_pair; [apply prints_eq|].
    apply prints_pair; [apply prints_eq|].
    apply prints_pair; [apply (prints_list_forallb exportable_pbody); [apply prints_pbody|exact h4]|].
    apply prints_pair; [apply prints_eq|].
    apply prints_pair; [apply prints_isort|now apply prints_term].
    now intros.
  Qed.

  Lemma prints_rind kn m :
    exportable_decl (InductiveDecl m) = true -> rprints rind_rel (rindW kn m) (kn, canon_mib m).
  Proof.
    intros h. apply andb_prop in h as [h1 h2].
    eapply (prints_weaken _ _ _ (rind_tuple (kn, canon_mib m))).
    unfold rind_tuple. cbn [fst snd canon_mib ind_bodies ind_finite ind_npars ind_npars_rec ind_params ind_universes ind_variance].
    apply prints_pair; [apply (prints_list_forallb exportable_ibody); [apply prints_ibody|exact h2]|].
    apply prints_pair; [apply prints_eq|].
    apply prints_pair; [apply prints_kn|].
    apply prints_pair; [apply prints_eq|].
    apply prints_pair; [now apply prints_ctx|].
    apply prints_pair; [apply prints_udecl|].
    apply prints_pair; apply prints_eq.
    now intros.
  Qed.

  Lemma prints_rconst kn c :
    exportable_decl (ConstantDecl c) = true -> rprints rconst_rel (rconstW kn c) (kn, canon_cst c).
  Proof.
    intros h. apply andb_prop in h as [h1 h2].
    eapply (prints_weaken _ _ _ (rconst_tuple (kn, canon_cst c))).
    { unfold rconst_tuple. cbn [fst snd canon_cst cst_abbrev cst_opaque cst_height cst_body cst_quot cst_relevance cst_type cst_universes].
      apply prints_pair.
      - eapply (prints_weaken (fun _ => eq) (fun _ => prod_rel (prod_rel (@eq bool) (@eq nat)) (@eq bool)) _ _ _).
        + apply prints_eq.
        + intros tb b same. cbn in same. subst b. repeat split.
      - apply prints_pair; [now apply prints_oterm|].
        apply prints_pair; [apply prints_kn|].
        apply prints_pair; [apply prints_eq|].
        apply prints_pair; [apply prints_eq|].
        apply prints_pair; [now apply prints_term|apply prints_udecl]. }
    now intros.
  Qed.
End EnvPrints.

(** *** One line: the lines of its references, then itself *)

Lemma wf_push j ws tb : wf ws tb -> wf (push j ws) tb.
Proof. intros h. exact h. Qed.

Lemma lineW_spec {B A} (R : table -> B -> A -> Prop) f a (enc : B -> json) (g : rstate -> rstate) ws st :
  rprints R f a -> wf ws (rs_table st) ->
  (forall tb b, R tb b a -> env_step (set_table st tb) (enc b) = Some (set_table (g st) tb)) ->
  exists L tb',
    w_out (lineW enc f ws) = List.rev_append L (w_out ws) /\
    Runs env_step st (lines L) (set_table (g st) tb') /\ wf (lineW enc f ws) tb'.
Proof.
  intros hf hwf hstep.
  destruct (hf ws st hwf) as (L & ws1 & b & tb1 & e & o & r & w & x & hb).
  exists (L ++ [enc b]), tb1. unfold lineW. rewrite e. split; [|split].
  - cbn [push w_out]. now rewrite rev_append_app, o.
  - rewrite lines_app, lines_one. apply Runs_app with (set_table st tb1); [exact r|].
    apply Runs_line. apply hstep, hb, table_ext_refl.
  - now apply wf_push.
Qed.

(** A line that is not a term line. *)
Lemma parse_term_line_tagged tb k p :
  String.eqb k "ie" = false -> String.eqb k "il" = false -> String.eqb k "in" = false ->
  parse_term_line tb (JObj [(k, p)]) = None /\ is_term_line (JObj [(k, p)]) = false.
Proof.
  intros h1 h2 h3. unfold parse_term_line, is_term_line. cbn [jdec c_term_line jdec_term_line has_key existsb fst].
  now rewrite h1, h2, h3.
Qed.

Lemma env_step_tagged st k p :
  String.eqb k "ie" = false -> String.eqb k "il" = false -> String.eqb k "in" = false ->
  env_step st (JObj [(k, p)]) = header_or_decl st (JObj [(k, p)]).
Proof.
  intros h1 h2 h3. destruct (parse_term_line_tagged (rs_table st) k p h1 h2 h3) as [e1 e2].
  unfold env_step. now rewrite e1, e2.
Qed.

Lemma decl_line_rconst tb b kc :
  rconst_rel tb b kc -> decl_line tb (jenc (c_rconst_line empty_table) b) = Some (fst kc, ConstantDecl (snd kc)).
Proof.
  intros h. unfold decl_line. rewrite <- (jenc_rconst_line tb), (jenc_dec (c_rconst_line tb) b kc h).
  now destruct kc.
Qed.

Lemma decl_line_rind tb b km :
  rind_rel tb b km -> decl_line tb (jenc (c_rind_line empty_table) b) = Some (fst km, InductiveDecl (snd km)).
Proof.
  intros h. unfold decl_line.
  assert (jdec (c_rconst_line tb) (jenc (c_rind_line empty_table) b) = None) as -> by reflexivity.
  rewrite <- (jenc_rind_line tb), (jenc_dec (c_rind_line tb) b km h). now destruct km.
Qed.

Lemma step_decl st tb j kd u r :
  is_term_line j = false -> parse_term_line tb j = None ->
  rs_univs st = Some u -> rs_retro st = Some r -> decl_line tb j = Some kd ->
  env_step (set_table st tb) j = Some (mk_rstate tb (rs_univs st) (rs_retro st) (kd :: rs_decls st)).
Proof.
  intros h1 h2 hu hr hd. unfold env_step, header_or_decl. cbn [set_table rs_table rs_univs rs_retro rs_decls].
  now rewrite h2, h1, hu, hr, hd.
Qed.

Lemma print_decl_spec kn d ws st u r :
  wf ws (rs_table st) -> rs_univs st = Some u -> rs_retro st = Some r -> exportable_decl d = true ->
  exists L tb',
    w_out (print_decl (kn, d) ws) = List.rev_append L (w_out ws) /\
    Runs env_step st (lines L) (mk_rstate tb' (rs_univs st) (rs_retro st) ((kn, canon_decl d) :: rs_decls st)) /\
    wf (print_decl (kn, d) ws) tb'.
Proof.
  intros hwf hu hr hex. destruct d as [c|m]; cbn [print_decl snd fst canon_decl].
  - refine (lineW_spec rconst_rel _ _ _
              (fun st => mk_rstate (rs_table st) (rs_univs st) (rs_retro st) ((kn, ConstantDecl (canon_cst c)) :: rs_decls st))
              ws st (prints_rconst kn c hex) hwf _).
    intros tb b hb. destruct (parse_term_line_tagged tb "rconst" (jenc (c_rconst empty_table) b) eq_refl eq_refl eq_refl)
      as [e1 e2].
    exact (step_decl st tb _ _ u r e2 e1 hu hr (decl_line_rconst tb b (kn, canon_cst c) hb)).
  - refine (lineW_spec rind_rel _ _ _
              (fun st => mk_rstate (rs_table st) (rs_univs st) (rs_retro st) ((kn, InductiveDecl (canon_mib m)) :: rs_decls st))
              ws st (prints_rind kn m hex) hwf _).
    intros tb b hb. destruct (parse_term_line_tagged tb "rinductive" (jenc (c_rind empty_table) b) eq_refl eq_refl eq_refl)
      as [e1 e2].
    exact (step_decl st tb _ _ u r e2 e1 hu hr (decl_line_rind tb b (kn, canon_mib m) hb)).
Qed.

Definition canon_kd (kd : kername * global_decl) := (fst kd, canon_decl (snd kd)).

Lemma print_decls_fold_spec l ws st u r :
  wf ws (rs_table st) -> rs_univs st = Some u -> rs_retro st = Some r ->
  forallb (fun kd => exportable_decl (snd kd)) l = true ->
  exists L tb',
    w_out (fold_left (fun ws kd => print_decl kd ws) l ws) = List.rev_append L (w_out ws) /\
    Runs env_step st (lines L) (mk_rstate tb' (rs_univs st) (rs_retro st) (List.rev (map canon_kd l) ++ rs_decls st)).
Proof.
  induction l as [|[kn d] l ih] in ws, st |- *; intros hwf hu hr hex.
  - exists [], (rs_table st). split; [reflexivity|]. cbn. destruct st. apply Runs_nil.
  - cbn in hex. apply andb_prop in hex as [h1 h2].
    destruct (print_decl_spec kn d ws st u r hwf hu hr h1) as (L1 & tb1 & o1 & r1 & w1).
    destruct (ih (print_decl (kn, d) ws) (mk_rstate tb1 (rs_univs st) (rs_retro st) ((kn, canon_decl d) :: rs_decls st)))
      as (L2 & tb2 & o2 & r2); [exact w1|exact hu|exact hr|exact h2|].
    exists (L1 ++ L2), tb2. cbn [fold_left]. split.
    + now rewrite o2, o1, rev_append_app.
    + rewrite lines_app. eapply Runs_app; [exact r1|]. cbn [map List.rev rs_decls rs_univs rs_retro] in *.
      now rewrite <- List.app_assoc.
Qed.

Lemma step_univs st tb b cs :
  rs_univs st = None -> ctxset_rel (lvl_rel tb) (cstr_rel (univ_rel tb)) b cs ->
  env_step (set_table st tb) (jenc (c_univs_line_tb empty_table) b) =
  Some (mk_rstate tb (Some cs) (rs_retro st) (rs_decls st)).
Proof.
  intros hu h.
  assert (parse_term_line tb (jenc (c_univs_line_tb empty_table) b) = None /\
          is_term_line (jenc (c_univs_line_tb empty_table) b) = false) as [e1 e2]
    by exact (parse_term_line_tagged tb "univs" _ eq_refl eq_refl eq_refl).
  unfold env_step, header_or_decl. cbn [set_table rs_table rs_univs rs_retro rs_decls].
  rewrite e1, e2, hu, <- (jenc_univs_line_tb tb), (jenc_dec (c_univs_line_tb tb) b cs h). reflexivity.
Qed.

Lemma step_retro st tb b re u :
  rs_univs st = Some u -> rs_retro st = None -> retro_rel (kn_rel tb) b re ->
  env_step (set_table st tb) (jenc (c_retro_line_tb empty_table) b) =
  Some (mk_rstate tb (rs_univs st) (Some re) (rs_decls st)).
Proof.
  intros hu hr h.
  assert (parse_term_line tb (jenc (c_retro_line_tb empty_table) b) = None /\
          is_term_line (jenc (c_retro_line_tb empty_table) b) = false) as [e1 e2]
    by exact (parse_term_line_tagged tb "retro" _ eq_refl eq_refl eq_refl).
  unfold env_step, header_or_decl. cbn [set_table rs_table rs_univs rs_retro rs_decls].
  rewrite e1, e2, hu, hr, <- (jenc_retro_line_tb tb), (jenc_dec (c_retro_line_tb tb) b re h). reflexivity.
Qed.

Lemma print_header_spec Σ :
  exists L tb,
    w_out (print_header Σ empty_wstate) = List.rev_append L [] /\
    Runs env_step init_rstate (lines L)
      (mk_rstate tb (Some (canon_contextset (universes Σ))) (Some (retroknowledge Σ)) []) /\
    wf (print_header Σ empty_wstate) tb.
Proof.
  set (u := canon_contextset (universes Σ)).
  destruct (lineW_spec _ _ _ (jenc (c_univs_line_tb empty_table))
              (fun st => mk_rstate (rs_table st) (Some u) (rs_retro st) (rs_decls st))
              empty_wstate init_rstate (prints_ctxset (universes Σ)) empty_wf) as (L1 & tb1 & o1 & r1 & w1).
  { intros tb b hb. exact (step_univs init_rstate tb b _ eq_refl hb). }
  set (st1 := mk_rstate tb1 (Some u) None []).
  destruct (lineW_spec _ _ _ (jenc (c_retro_line_tb empty_table))
              (fun st => mk_rstate (rs_table st) (rs_univs st) (Some (retroknowledge Σ)) (rs_decls st))
              (lineW (jenc (c_univs_line_tb empty_table)) (ctxsetW (universes Σ)) empty_wstate) st1
              (prints_retro (retroknowledge Σ)) w1) as (L2 & tb2 & o2 & r2 & w2).
  { intros tb b hb. exact (step_retro st1 tb b _ u eq_refl eq_refl hb). }
  exists (L1 ++ L2), tb2. split; [|split].
  - unfold print_header. rewrite o2, o1. now rewrite rev_append_app.
  - rewrite lines_app. apply Runs_app with st1; [exact r1|exact r2].
  - exact w2.
Qed.

(** ** T1': the environment round trip *)

Lemma forallb_rev {X} (g : X -> bool) l : forallb g (List.rev l) = forallb g l.
Proof.
  induction l as [|x l ih]; [reflexivity|]. cbn [List.rev forallb].
  rewrite forallb_app, ih. cbn [forallb]. now rewrite andb_true_r, andb_comm.
Qed.

Theorem parse_print_env_canon Σ :
  exportable_env Σ = true -> parse_env (print_env Σ) = Some (canon_env Σ).
Proof.
  intros hex.
  destruct (print_header_spec Σ) as (L1 & tb1 & o1 & r1 & w1).
  assert (forallb (fun kd => exportable_decl (snd kd)) (List.rev' (declarations Σ)) = true) as hex'.
  { unfold List.rev'. rewrite <- List.rev_alt, forallb_rev. exact hex. }
  destruct (print_decls_fold_spec (List.rev' (declarations Σ)) (print_header Σ empty_wstate)
              (mk_rstate tb1 (Some (canon_contextset (universes Σ))) (Some (retroknowledge Σ)) [])
              _ _ w1 eq_refl eq_refl hex') as (L2 & tb2 & o2 & r2).
  assert (print_env_lines Σ = L1 ++ L2) as hl.
  { unfold print_env_lines, print_decls. rewrite o2, o1. cbn [rs_decls].
    rewrite <- rev_append_app, rev'_rev, List.rev_append_rev, List.app_nil_r. apply List.rev_involutive. }
  unfold print_env. rewrite print_lines_spec. cbn [fold_right]. fold (lines (print_env_lines Σ)).
  unfold parse_env. rewrite parse_print_line, jdec_jenc_meta, rocq_meta_ok, hl, lines_app.
  rewrite (Runs_run _ _ _ _ (Runs_app _ _ _ _ _ _ r1 r2)). cbn [env_of_state rs_univs rs_retro rs_decls].
  rewrite List.app_nil_r. unfold List.rev'. rewrite <- List.rev_alt, List.map_rev, List.rev_involutive. reflexivity.
Qed.

(** ** Equivalence of environments

    Leibniz equality everywhere except for the universe sets, which are
    compared with [Equal]. *)

Definition univdecl_equiv (u v : universes_decl) : Prop :=
  match u, v with
  | Monomorphic_ctx, Monomorphic_ctx => True
  | Polymorphic_ctx (ns, cs), Polymorphic_ctx (ns', cs') => ns = ns' /\ UnivConstraintSet.Equal cs cs'
  | _, _ => False
  end.

Definition constant_equiv (c c' : constant_body) : Prop :=
  cst_type c = cst_type c' /\ cst_body c = cst_body c' /\
  univdecl_equiv (cst_universes c) (cst_universes c') /\ cst_relevance c = cst_relevance c' /\
  cst_quot c = cst_quot c' /\ cst_height c = cst_height c' /\ cst_abbrev c = cst_abbrev c' /\ cst_opaque c = cst_opaque c'.

Definition mib_equiv (m m' : mutual_inductive_body) : Prop :=
  ind_finite m = ind_finite m' /\ ind_npars m = ind_npars m' /\
  ind_params m = ind_params m' /\ ind_bodies m = ind_bodies m' /\
  univdecl_equiv (ind_universes m) (ind_universes m') /\ ind_variance m = ind_variance m' /\ ind_npars_rec m = ind_npars_rec m'.

Definition decl_equiv (d d' : global_decl) : Prop :=
  match d, d' with
  | ConstantDecl c, ConstantDecl c' => constant_equiv c c'
  | InductiveDecl m, InductiveDecl m' => mib_equiv m m'
  | _, _ => False
  end.

Definition kdecl_equiv (kd kd' : kername * global_decl) : Prop :=
  fst kd = fst kd' /\ decl_equiv (snd kd) (snd kd').

Definition env_equiv (Σ Σ' : global_env) : Prop :=
  LevelSet.Equal (fst (universes Σ)) (fst (universes Σ')) /\
  UnivConstraintSet.Equal (snd (universes Σ)) (snd (universes Σ')) /\
  Forall2 kdecl_equiv (declarations Σ) (declarations Σ') /\
  retroknowledge Σ = retroknowledge Σ'.

Lemma univdecl_equiv_refl u : univdecl_equiv u u.
Proof. destruct u as [|[]]; cbn; split; reflexivity. Qed.
Lemma univdecl_equiv_sym u v : univdecl_equiv u v -> univdecl_equiv v u.
Proof. destruct u as [|[]], v as [|[]]; cbn; intuition (subst; auto; now symmetry). Qed.
Lemma univdecl_equiv_trans u v w : univdecl_equiv u v -> univdecl_equiv v w -> univdecl_equiv u w.
Proof.
  destruct u as [|[]], v as [|[]], w as [|[]]; cbn; intuition (subst; auto; etransitivity; eassumption).
Qed.

Lemma decl_equiv_refl d : decl_equiv d d.
Proof. destruct d; repeat split; auto using univdecl_equiv_refl. Qed.
Lemma decl_equiv_sym d d' : decl_equiv d d' -> decl_equiv d' d.
Proof.
  destruct d, d'; cbn; try contradiction; unfold constant_equiv, mib_equiv;
    intuition auto using univdecl_equiv_sym.
Qed.
Lemma decl_equiv_trans d1 d2 d3 : decl_equiv d1 d2 -> decl_equiv d2 d3 -> decl_equiv d1 d3.
Proof.
  destruct d1, d2, d3; cbn; try contradiction; unfold constant_equiv, mib_equiv;
    intuition (try congruence; eauto using univdecl_equiv_trans).
Qed.

#[export] Instance env_equiv_equivalence : Equivalence env_equiv.
Proof.
  split.
  - intros Σ. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
    apply Forall2_same. intros kd. split; [reflexivity|apply decl_equiv_refl].
  - intros Σ Σ' (h1 & h2 & h3 & h4). split; [now symmetry|]. split; [now symmetry|]. split; [|now symmetry].
    eapply Forall2_symP; [|exact h3]. intros kd kd' [e d]. split; [now symmetry|now apply decl_equiv_sym].
  - intros Σ1 Σ2 Σ3 (h1 & h2 & h3 & h4) (h1' & h2' & h3' & h4').
    split; [etransitivity; eassumption|]. split; [etransitivity; eassumption|]. split; [|congruence].
    eapply Forall2_trans; [|exact h3|exact h3'].
    intros kd1 kd2 kd3 [e d] [e' d']. split; [congruence|eapply decl_equiv_trans; eassumption].
Qed.

Lemma canon_univdecl_equiv u : univdecl_equiv u (canon_univdecl u).
Proof. destruct u as [|[]]; cbn; auto using canon_cstrs_equal. Qed.

Lemma env_equiv_canon Σ : env_equiv Σ (canon_env Σ).
Proof.
  destruct Σ as [[ls cs] decls retro]. cbn.
  split; [apply canon_levels_equal|]. split; [apply canon_cstrs_equal|]. split; [|reflexivity].
  induction decls as [|[kn d] decls ih]; constructor; [|exact ih].
  split; [reflexivity|]. destruct d as [c|m]; cbn.
  - repeat split. apply canon_univdecl_equiv.
  - repeat split. apply canon_univdecl_equiv.
Qed.

(** T1': printing and parsing an exportable environment gives back an
    equivalent one. *)
Theorem parse_print_env Σ :
  exportable_env Σ = true -> exists Σ', parse_env (print_env Σ) = Some Σ' /\ env_equiv Σ Σ'.
Proof.
  intros hex. exists (canon_env Σ). split; [now apply parse_print_env_canon|apply env_equiv_canon].
Qed.

(** T2: the printed file determines the environment up to [env_equiv]. *)
Corollary print_env_injective Σ1 Σ2 :
  exportable_env Σ1 = true -> exportable_env Σ2 = true ->
  print_env Σ1 = print_env Σ2 -> env_equiv Σ1 Σ2.
Proof.
  intros h1 h2 e.
  pose proof (parse_print_env_canon Σ1 h1) as p1. pose proof (parse_print_env_canon Σ2 h2) as p2.
  rewrite e, p2 in p1. assert (canon_env Σ1 = canon_env Σ2) as e' by congruence.
  transitivity (canon_env Σ2); [rewrite <- e'; apply env_equiv_canon|symmetry; apply env_equiv_canon].
Qed.

(** ** Deciding [env_equiv] by printing

    Conversely to T2, equivalent environments print to the same string:
    the printer reads the universe sets only through their (sorted)
    [elements].  So comparing printed strings decides [env_equiv] on
    exportable environments. *)

Lemma eqlistA_eq {A} (l l' : list A) : eqlistA eq l l' -> l = l'.
Proof. induction 1; congruence. Qed.

Lemma levels_elements_equal ls ls' : LevelSet.Equal ls ls' -> LevelSet.elements ls = LevelSet.elements ls'.
Proof.
  intros h. apply eqlistA_eq, LevelSetOrdProp.sort_equivlistA_eqlistA; try apply LevelSet.elements_spec2.
  intros x. rewrite !LevelSet.elements_spec1. apply h.
Qed.

Lemma cstrs_elements_equal cs cs' :
  UnivConstraintSet.Equal cs cs' -> UnivConstraintSet.elements cs = UnivConstraintSet.elements cs'.
Proof.
  intros h. apply eqlistA_eq, UnivConstraintSetOrdProp.sort_equivlistA_eqlistA;
    try apply UnivConstraintSet.elements_spec2.
  intros x. rewrite !UnivConstraintSet.elements_spec1. apply h.
Qed.

Lemma pairW_ext {X Y} (f f' : W X) (g g' : W Y) :
  (forall ws, f ws = f' ws) -> (forall ws, g ws = g' ws) -> forall ws, pairW f g ws = pairW f' g' ws.
Proof. intros hf hg ws. unfold pairW. rewrite hf. destruct (f' ws) as [ws1 x]. now rewrite hg. Qed.

Lemma udeclW_ext u u' : univdecl_equiv u u' -> forall ws, udeclW u ws = udeclW u' ws.
Proof.
  destruct u as [|[ns cs]], u' as [|[ns' cs']]; cbn; try contradiction; [reflexivity|].
  intros [<- h] ws. now rewrite (cstrs_elements_equal cs cs' h).
Qed.

Lemma print_decl_ext kd kd' ws : kdecl_equiv kd kd' -> print_decl kd ws = print_decl kd' ws.
Proof.
  destruct kd as [kn d], kd' as [kn' d']. intros [e h]; cbn in e, h; subst kn'.
  destruct d as [c|m], d' as [c'|m']; cbn in h; try contradiction; cbn [print_decl snd fst]; unfold lineW.
  - destruct c as [ty b u r q height abbrev op], c' as [ty' b' u' r' q' height' abbrev' op'].
    destruct h as (e1 & e2 & h & e4 & e5 & eheight & eabbrev & eop); cbn in e1, e2, h, e4, e5, eheight, eabbrev, eop; subst.
    unfold rconstW; cbn [cst_height cst_abbrev cst_opaque cst_type cst_body cst_universes cst_relevance cst_quot].
    rewrite (pairW_ext _ _ _ _ (fun _ => eq_refl)
      (pairW_ext _ _ _ _ (fun _ => eq_refl)
               (pairW_ext _ _ _ _ (fun _ => eq_refl) (pairW_ext _ _ _ _ (fun _ => eq_refl)
                  (pairW_ext _ _ _ _ (fun _ => eq_refl)
                     (pairW_ext _ _ _ _ (fun _ => eq_refl) (udeclW_ext u u' h)))))) ws).
    reflexivity.
  - destruct m as [fin np nr ps bs u var], m' as [fin' np' nr' ps' bs' u' var'].
    destruct h as (e1 & e2 & e3 & e4 & h & e6 & e7); cbn in e1, e2, e3, e4, h, e6, e7; subst.
    unfold rindW; cbn [ind_finite ind_npars ind_npars_rec ind_params ind_bodies ind_universes ind_variance].
    rewrite (pairW_ext _ _ _ _ (fun _ => eq_refl)
               (pairW_ext _ _ _ _ (fun _ => eq_refl) (pairW_ext _ _ _ _ (fun _ => eq_refl)
                  (pairW_ext _ _ _ _ (fun _ => eq_refl) (pairW_ext _ _ _ _ (fun _ => eq_refl)
                     (pairW_ext _ _ _ _ (udeclW_ext u u' h) (fun _ => eq_refl)))))) ws).
    reflexivity.
Qed.

Lemma print_decls_ext decls decls' ws :
  Forall2 kdecl_equiv decls decls' -> print_decls decls ws = print_decls decls' ws.
Proof.
  intros h. unfold print_decls, List.rev'. rewrite <- !List.rev_alt.
  apply Forall2_rev in h. induction h in ws |- *; cbn; [reflexivity|].
  rewrite (print_decl_ext x y ws H). apply IHh.
Qed.

Lemma print_env_ext Σ Σ' : env_equiv Σ Σ' -> print_env Σ = print_env Σ'.
Proof.
  intros (h1 & h2 & h3 & h4). unfold print_env, print_env_lines.
  rewrite (print_decls_ext _ _ _ h3). unfold print_header. rewrite h4.
  destruct Σ as [[ls cs] decls retro], Σ' as [[ls' cs'] decls' retro']; cbn in *.
  unfold ctxsetW; cbn [fst snd].
  now rewrite (levels_elements_equal _ _ h1), (cstrs_elements_equal _ _ h2).
Qed.

Definition env_equiv_dec (Σ Σ' : global_env) : bool := String.eqb (print_env Σ) (print_env Σ').

Theorem env_equiv_dec_spec Σ Σ' :
  exportable_env Σ = true -> exportable_env Σ' = true ->
  env_equiv_dec Σ Σ' = true <-> env_equiv Σ Σ'.
Proof.
  intros h h'. unfold env_equiv_dec. rewrite string_eqb_spec. split.
  - now apply print_env_injective.
  - apply print_env_ext.
Qed.

Theorem parse_print_env_checked Σ s :
  print_env_checked Σ = Some s -> parse_env s = Some (canon_env Σ).
Proof.
  unfold print_env_checked. destruct (exportable_env Σ) eqn:hex; [|discriminate].
  intros [= <-]. now apply parse_print_env_canon.
Qed.

(** ** The canonical form is idempotent

    [canon_levels]/[canon_cstrs] rebuild a set from its [elements], which
    are the same for [Equal] sets; so a canonical form is its own
    canonical form.  [canon_env] touches no term and prints like its
    argument. *)

Lemma canon_levels_idem ls : canon_levels (canon_levels ls) = canon_levels ls.
Proof.
  unfold canon_levels at 1.
  now rewrite <- (levels_elements_equal _ _ (canon_levels_equal ls)).
Qed.

Lemma canon_cstrs_idem cs : canon_cstrs (canon_cstrs cs) = canon_cstrs cs.
Proof.
  unfold canon_cstrs at 1.
  now rewrite <- (cstrs_elements_equal _ _ (canon_cstrs_equal cs)).
Qed.

Lemma canon_univdecl_idem u : canon_univdecl (canon_univdecl u) = canon_univdecl u.
Proof. destruct u as [|[ns cs]]; cbn; [reflexivity|]. now rewrite canon_cstrs_idem. Qed.

Lemma canon_decl_idem d : canon_decl (canon_decl d) = canon_decl d.
Proof.
  destruct d as [c|m]; cbn; unfold canon_cst, canon_mib; cbn; now rewrite canon_univdecl_idem.
Qed.

Theorem canon_env_idem Σ : canon_env (canon_env Σ) = canon_env Σ.
Proof.
  destruct Σ as [[ls cs] decls retro]. unfold canon_env, canon_contextset; cbn.
  rewrite canon_levels_idem, canon_cstrs_idem, map_map. f_equal.
  apply map_ext. intros [kn d]. cbn. now rewrite canon_decl_idem.
Qed.

Lemma exportable_decl_canon d : exportable_decl (canon_decl d) = exportable_decl d.
Proof. now destruct d. Qed.

Lemma exportable_env_canon Σ : exportable_env (canon_env Σ) = exportable_env Σ.
Proof.
  unfold exportable_env, canon_env; cbn [declarations].
  rewrite forallb_map. apply forallb_ext. intros [kn d]. apply exportable_decl_canon.
Qed.

Theorem print_env_canon Σ : print_env (canon_env Σ) = print_env Σ.
Proof. symmetry. apply print_env_ext, env_equiv_canon. Qed.

(** ** The converse: every parsed environment is exportable

    [dinv P d]: everything the decoder [d] returns satisfies [P]; the
    terms of a declaration come from the table. *)

Definition dinv {X A} (P : A -> Prop) (d : X -> option A) : Prop := forall x a, d x = Some a -> P a.

Lemma dinv_true {X A} (d : X -> option A) : dinv (fun _ => True) d.
Proof. now intros. Qed.

Lemma dinv_ref {A} (P : A -> Prop) (lookup : N -> option A) :
  (forall i a, lookup i = Some a -> P a) -> dinv P (jdec (c_ref lookup)).
Proof. intros h [| | n | | |] a e; try discriminate. exact (h n a e). Qed.

Lemma dinv_option {B A} {R : B -> A -> Prop} (c : jcodec R) h (P : A -> Prop) :
  dinv P (jdec c) -> dinv (fun o => match o with Some a => P a | None => True end) (jdec (c_option c h)).
Proof.
  intros hc j o. cbn [jdec c_option]. unfold jdec_option.
  destruct j; cbn; try (intros [= <-]; exact I);
    destruct (jdec c _) as [a|] eqn:e'; cbn; try discriminate; intros [= <-]; exact (hc _ _ e').
Qed.

Lemma dinv_dec_all {A} (d : json -> option A) (P : A -> Prop) js acc l :
  dinv P d -> Forall P acc -> dec_all d js acc = Some l -> Forall P l.
Proof.
  intros hd. induction js as [|j js ih] in acc |- *; intros hacc e; cbn [dec_all] in e.
  - injection e as <-. rewrite rev'_rev. now apply Forall_rev.
  - destruct (d j) as [a|] eqn:ea; [|discriminate]. apply (ih (a :: acc)); [|exact e].
    constructor; [exact (hd _ _ ea)|exact hacc].
Qed.

Lemma dinv_list {B A} {R : B -> A -> Prop} (c : jcodec R) (P : A -> Prop) :
  dinv P (jdec c) -> dinv (Forall P) (jdec (c_list c)).
Proof.
  intros hc [| | | | js |] l e; try discriminate. exact (dinv_dec_all _ _ js [] l hc (Forall_nil _) e).
Qed.

Lemma dinv_field {B A} {R : B -> A -> Prop} k (c : jcodec R) (P : A -> Prop) :
  dinv P (jdec c) -> dinv P (fdec (c_field k c)).
Proof. intros hc kvs a. cbn [fdec c_field]. unfold fdec_field. destruct (assoc k kvs); [exact (hc _ a)|discriminate]. Qed.

Lemma dinv_fpair {B1 A1 B2 A2} {R1 : B1 -> A1 -> Prop} {R2 : B2 -> A2 -> Prop}
  (c1 : fcodec R1) (c2 : fcodec R2) h (P1 : A1 -> Prop) (P2 : A2 -> Prop) :
  dinv P1 (fdec c1) -> dinv P2 (fdec c2) -> dinv (fun a => P1 (fst a) /\ P2 (snd a)) (fdec (c_fpair c1 c2 h)).
Proof.
  intros h1 h2 kvs a. cbn [fdec c_fpair]. unfold fdec_pair.
  destruct (fdec c1 kvs) eqn:e1; [|discriminate]. destruct (fdec c2 kvs) eqn:e2; [|discriminate].
  intros [= <-]. split; [exact (h1 _ _ e1)|exact (h2 _ _ e2)].
Qed.

Lemma dinv_fiso {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : fcodec R0) (fB : B -> B0) (fA : A -> A0) gA h
  (P0 : A0 -> Prop) (P : A -> Prop) :
  dinv P0 (fdec c) -> (forall a0, P0 a0 -> P (gA a0)) -> dinv P (fdec (c_fiso c fB fA gA h)).
Proof.
  intros hc hg kvs a. cbn [fdec c_fiso c_fweaken c_fview]. unfold dec_view.
  destruct (fdec c kvs) eqn:e; [|discriminate]. intros [= <-]. exact (hg _ (hc _ _ e)).
Qed.

Lemma dinv_object {B A} {R : B -> A -> Prop} (c : fcodec R) (P : A -> Prop) :
  dinv P (fdec c) -> dinv P (jdec (c_object c)).
Proof. intros hc [| | | | | kvs] a e; try discriminate. exact (hc _ _ e). Qed.

Lemma dinv_tagged {B A} {R : B -> A -> Prop} tag (c : jcodec R) (P : A -> Prop) :
  dinv P (jdec c) -> dinv P (jdec (c_tagged tag c)).
Proof.
  intros hc [| | | | | [|[k p] [|]]] a e; try discriminate. cbn in e.
  destruct (String.eqb k tag); [exact (hc _ _ e)|discriminate].
Qed.

Section DeclInv.
  Context (tb : table) (htb : table_exportable tb).

  Lemma dinv_expr : dinv (fun t => exportable t = true) (jdec (c_ref (expr_of tb))).
  Proof. apply dinv_ref. exact htb. Qed.

  Lemma dinv_cdecl : dinv (fun d => exportable_cdecl d = true) (jdec (c_cdecl tb)).
  Proof.
    unfold c_cdecl. apply dinv_object. eapply dinv_fiso.
    - apply dinv_fpair; [apply dinv_field, dinv_option, dinv_expr|].
      apply dinv_fpair; [apply dinv_true|apply dinv_field, dinv_expr].
    - intros [[t|] [na ty]] [h1 [_ h2]]; cbn in *; unfold exportable_cdecl; cbn; now rewrite ?h1, h2.
  Qed.

  Lemma dinv_cbody : dinv (fun c => exportable_cbody c = true) (jdec (c_cbody tb)).
  Proof.
    unfold c_cbody. apply dinv_object. eapply dinv_fiso.
    - apply dinv_fpair; [apply dinv_field, dinv_list, dinv_cdecl|].
      apply dinv_fpair; [apply dinv_true|].
      apply dinv_fpair; [apply dinv_field, dinv_list, dinv_expr|].
      apply dinv_fpair; [apply dinv_true|apply dinv_field, dinv_expr].
    - intros [args [k [ids [nm ty]]]] [h1 [_ [h3 [_ h5]]]]; cbn in *.
      unfold exportable_cbody, exportable_ctx; cbn.
      now rewrite (forallb_Forall _ _ h1), (forallb_Forall _ _ h3), h5.
  Qed.

  Lemma dinv_pbody : dinv (fun p => exportable_pbody p = true) (jdec (c_pbody tb)).
  Proof.
    unfold c_pbody. apply dinv_object. eapply dinv_fiso.
    - apply dinv_fpair; [apply dinv_true|]. apply dinv_fpair; [apply dinv_true|apply dinv_field, dinv_expr].
    - intros [nm [r ty]] [_ [_ h]]; cbn in *. exact h.
  Qed.

  Lemma dinv_ibody : dinv (fun b => exportable_ibody b = true) (jdec (c_ibody tb)).
  Proof.
    unfold c_ibody. apply dinv_object. eapply dinv_fiso.
    - apply dinv_fpair; [apply dinv_field, dinv_list, dinv_cbody|].
      apply dinv_fpair; [apply dinv_field, dinv_list, dinv_cdecl|].
      apply dinv_fpair; [apply dinv_true|]. apply dinv_fpair; [apply dinv_true|].
      apply dinv_fpair; [apply dinv_field, dinv_list, dinv_pbody|].
      apply dinv_fpair; [apply dinv_true|]. apply dinv_fpair; [apply dinv_true|apply dinv_field, dinv_expr].
    - intros [cs [ids [k [nm [ps [r [s ty]]]]]]] [h1 [h2 [_ [_ [h5 [_ [_ h8]]]]]]]; cbn in *.
      unfold exportable_ibody, exportable_ctx; cbn.
      now rewrite (forallb_Forall _ _ h1), (forallb_Forall _ _ h2), (forallb_Forall _ _ h5), h8.
  Qed.

  Lemma dinv_rconst : dinv (fun kc => exportable_decl (ConstantDecl (snd kc)) = true) (jdec (c_rconst_line tb)).
  Proof.
    unfold c_rconst_line, c_rconst. apply dinv_tagged, dinv_object. eapply dinv_fiso.
    - apply dinv_fpair; [apply dinv_true|].
      apply dinv_fpair; [apply dinv_field, dinv_option, dinv_expr|].
      apply dinv_fpair; [apply dinv_true|]. apply dinv_fpair; [apply dinv_true|].
      apply dinv_fpair; [apply dinv_true|].
      apply dinv_fpair; [apply dinv_field, dinv_expr|apply dinv_true].
    - intros [height [[t|] [kn [q [r [ty u]]]]]] [_ [h1 [_ [_ [_ [h5 _]]]]]]; cbn in *; now rewrite ?h1, h5.
  Qed.

  Lemma dinv_rind : dinv (fun km => exportable_decl (InductiveDecl (snd km)) = true) (jdec (c_rind_line tb)).
  Proof.
    unfold c_rind_line, c_rind. apply dinv_tagged, dinv_object. eapply dinv_fiso.
    - apply dinv_fpair; [apply dinv_field, dinv_list, dinv_ibody|].
      apply dinv_fpair; [apply dinv_true|]. apply dinv_fpair; [apply dinv_true|].
      apply dinv_fpair; [apply dinv_true|].
      apply dinv_fpair; [apply dinv_field, dinv_list, dinv_cdecl|apply dinv_true].
    - intros [bs [fin [kn [np [ps [u var]]]]]] [h1 [_ [_ [_ [h5 _]]]]]; cbn in *.
      unfold exportable_ctx. now rewrite (forallb_Forall _ _ h1), (forallb_Forall _ _ h5).
  Qed.

  Lemma decl_line_exportable j kd : decl_line tb j = Some kd -> exportable_decl (snd kd) = true.
  Proof.
    unfold decl_line. destruct (jdec (c_rconst_line tb) j) as [[kn c]|] eqn:e1.
    - intros [= <-]. exact (dinv_rconst _ _ e1).
    - destruct (jdec (c_rind_line tb) j) as [[kn m]|] eqn:e2; [|discriminate].
      intros [= <-]. exact (dinv_rind _ _ e2).
  Qed.
End DeclInv.

Definition rstate_exportable (st : rstate) : Prop :=
  table_exportable (rs_table st) /\ forallb (fun kd => exportable_decl (snd kd)) (rs_decls st) = true.

Lemma env_step_exportable st j st' : rstate_exportable st -> env_step st j = Some st' -> rstate_exportable st'.
Proof.
  intros [htb hds] e. unfold env_step in e.
  destruct (parse_term_line (rs_table st) j) as [tb|] eqn:el.
  - injection e as <-. split; [|exact hds]. eapply parse_term_line_exportable; eassumption.
  - destruct (is_term_line j); [discriminate|]. unfold header_or_decl in e.
    destruct (rs_univs st), (rs_retro st); cbn in e; decompose_some; split; cbn; try assumption.
    all: rewrite hds, andb_true_r; eapply decl_line_exportable; eassumption.
Qed.

Theorem parse_env_exportable s Σ : parse_env s = Some Σ -> exportable_env Σ = true.
Proof.
  unfold parse_env. destruct (parse_line s) as [[j rest]|]; [|discriminate].
  destruct (jdec_meta j) as [m|]; [|discriminate]. destruct (rocq_meta_wf m); [|discriminate].
  destruct (run env_step rest init_rstate rest) as [st|] eqn:er; [|discriminate].
  unfold env_of_state. destruct (rs_univs st), (rs_retro st); try discriminate. intros [= <-].
  unfold exportable_env. cbn [declarations].
  refine (proj2 (run_inv env_step rstate_exportable env_step_exportable _ _ _ _ _ er)).
  split; [apply empty_table_exportable|reflexivity].
Qed.

(** Every parsed environment prints and parses back to itself, up to the
    canonical form of its universe sets. *)
Corollary parse_print_parse s Σ : parse_env s = Some Σ -> parse_env (print_env Σ) = Some (canon_env Σ).
Proof. intros e. apply parse_print_env_canon, (parse_env_exportable s), e. Qed.

(** ** Examples *)

Module Examples.
  Import ExportJsonTerm.Examples.

  Definition kn_c : kername := (MPfile ["M"], "c").
  Definition kn_unit : kername := (MPfile ["M"], "unit").

  (** A polymorphic constant and an inductive with one constructor, a
      context set with one level and a constraint, and retroknowledge. *)
  Definition unit_body : one_inductive_body :=
    {| ind_name := "unit"; ind_indices := []; ind_sort := Sort.type0; ind_type := tSort Sort.type0;
       ind_kelim := IntoAny;
       ind_ctors := [{| cstr_name := "tt"; cstr_args := []; cstr_indices := []; cstr_type := tRel 0;
                        cstr_arity := 0 |}];
       ind_projs := []; ind_relevance := Relevant |}.

  Definition small_env : global_env :=
    {| universes := (LevelSet.singleton (Level.level "u"),
                     UnivConstraintSet.singleton (Universe.of_level (Level.level "u"), ConstraintType.Le,
                                                  Universe.of_level (Level.level "u")));
       declarations :=
         [(kn_c, ConstantDecl {| cst_type := tSort Sort.type0;
                                 cst_body := Some (tLambda (named "x") (tInd {| inductive_mind := kn_unit; inductive_ind := 0 |} [])
                                                     (tRel 0));
                                 cst_universes := Polymorphic_ctx ([nNamed "v"], UnivConstraintSet.empty);
                                 cst_relevance := Irrelevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |});
          (kn_unit, InductiveDecl {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := []; ind_bodies := [unit_body];
                                     ind_universes := Monomorphic_ctx; ind_variance := None |})];
       retroknowledge := {| Retroknowledge.retro_int63 := Some kn_c; Retroknowledge.retro_float64 := None;
                            Retroknowledge.retro_string := None; Retroknowledge.retro_array := None;
                            Retroknowledge.retro_quot := None; Retroknowledge.retro_quot_mk := None;
                            Retroknowledge.retro_eq := None |} |}.

  (** The file reprints to itself, and [env_equiv_dec] sees it. *)
  Example small_env_roundtrip :
    exportable_env small_env = true /\
    option_map print_env (parse_env (print_env small_env)) = Some (print_env small_env) /\
    env_equiv_dec small_env small_env = true.
  Proof. vm_compute. repeat split. Qed.

  (** The meta line ([export/FORMAT.md], section 3). *)
  Example meta_line :
    option_map (fun x => print_json (fst x) "") (parse_line (print_env small_env)) =
    Some "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""2""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}".
  Proof. vm_compute. reflexivity. Qed.

  Definition parses (s : string) : option nat :=
    match parse_env s with
    | Some Σ => Some (List.length (declarations Σ))
    | None => None
    end.

  Definition meta := "{""meta"":{""format"":{""dialect"":{""name"":""rocq4all"",""version"":""2""},""version"":""3.1.0""}}}".
  Definition univs := "{""univs"":{""cstrs"":[],""levels"":[]}}".
  Definition retro := "{""retro"":{""array"":null,""eq"":null,""float"":null,""int"":null,""quot"":null,""quotMk"":null,""string"":null}}".

  (** The smallest file; term lines in the header; the dialect object is
      lenient inside, like every inner object. *)
  Example accepted :
    map parses
      [file [meta; univs; retro];
       file [meta; "{""ie"":0,""prop"":null}"; univs; "{""in"":1,""str"":{""pre"":0,""str"":""a""}}"; retro];
       file ["{""meta"":{""format"":{""dialect"":{""version"":""2"",""x"":0,""name"":""rocq4all""}}}}"; univs; retro]] =
    [Some 0; Some 0; Some 0].
  Proof. vm_compute. reflexivity. Qed.

  (** Refused: no dialect (a Lean meta line), another dialect version, no
      meta line, the header out of order or twice, no [retro], a Lean
      declaration, an unresolved reference, a term line that does not
      resolve. *)
  Example refused :
    map parses
      [file ["{""meta"":{""format"":{""version"":""3.1.0""}}}"; univs; retro];
       file ["{""meta"":{""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""}}}";
             univs; retro];
       file [univs; retro];
       file [meta; retro; univs];
       file [meta; univs; univs; retro];
       file [meta; univs];
       file [meta; univs; retro; "{""def"":{""name"":1}}"];
       file [meta; univs; retro;
             "{""rconst"":{""body"":null,""name"":1,""type"":0,""univs"":""mono""}}"];
       file [meta; univs; retro; "{""ie"":0,""app"":{""arg"":0,""fn"":0}}"]] =
    [None; None; None; None; None; None; None; None; None].
  Proof. vm_compute. reflexivity. Qed.
End Examples.
