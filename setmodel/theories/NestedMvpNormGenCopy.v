(** * Run 88 (decision D87-1 (a)): certified normalisation of born copy fields

    The born compile [mvp_bshare_bixk_u] reads a fixed copy field at its
    born reduct [mvp_born_red] = [mvp_fix_red_b] of the key-specialised
    field [subst (rev k.2) q (subst_instance k.1.2 tc)].  When the key
    arguments are λ-abstractions (the moved predicates of the real
    environment, e.g. [fun Σ Γ => All_local_env_c (.. target ..) Γ]),
    the substitution creates β-redexes; the plain reduct leaves them, so the
    field is classified as a constant mentioning the target and the copy is
    invalid.

    [mvp_fix_red] already consults the certificate table of the class
    [mvp_ftab] ([mvp_ftcert]) and replays the certificate with the certified
    reducer [mvp_nred] (soundness [mvp_nred_sound], used for the old keys in
    [mvp_copy_field_m_sh_conv]); the born compile and its typing lemmas are
    parametric in the table.  So the normalisation of copy fields needs no
    new compile code: it is the born compile at a table whose entries are
    the key-specialised copy fields, with certificates produced by the
    UNTRUSTED generator [mvp_ngen_full] of [NestedMvpNormGen].  Nothing in
    this file is trusted or proved: a wrong certificate fails its replay
    ([mvp_nred] returns [None]) and the field is read as before.

    The table is keyed on the fields of the keys of the born table, and the
    born table itself is computed from the reduced fields (a normalised field
    can become a born container reference), so the table is built in two
    explicit rounds (no iteration bound): round 1 on the table of the empty
    certificate table, round 2 on the table of round 1. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpNorm
  NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxK NestedMvpBornIxW.

(** The head of a field is a λ (a β-redex created by the substitution). *)
Definition mvp_ncp_hdlam (t : term) : bool :=
  match mvp_head t with tLambda _ _ _ _ _ _ => true | _ => false end.

(** The candidate entries for the fixed copy fields of the keys of [T]:
    the key-specialised field [t] (the term [mvp_fix_red] looks up) with the
    generated certificate, when the β recogniser does not already read it
    and (with [lamonly]) when its head is a λ. *)
Definition mvp_ngen_copy_ents (lamonly : bool) (Σ : global_declarations) (target : kername)
  (ks : list kername) (T : mvp_btab) : list (term × mvp_nc) :=
  flat_map (fun k => match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) || (lamonly && negb (mvp_ncp_hdlam t))
           then [] else
           match mvp_ngen_full (lookup_global Σ) (nfl := mvp_nfl_on) target ks t with
           | nc_id => [] | cc => [(t, cc)] end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

(** A certificate table in the irrelevance mode of the generator. *)
Definition mvp_ft_of_list (l : list (term × mvp_nc)) : mvp_ftab := {| mvp_ftl := l ; mvp_ftx := true |}.

(** The two rounds. *)
Definition mvp_ngen_copy_ft {orc : mvp_orc} {hxf : mvp_hxf} (lamonly : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_ftab :=
  let ks := mvp_env_consts Σ in
  let T0 := mvp_btab_bixk (ft := mvp_ft_nil) Σ kn target md in
  let e1 := mvp_ngen_copy_ents lamonly Σ target ks T0 in
  let T1 := mvp_btab_bixk (ft := mvp_ft_of_list e1) Σ kn target md in
  mvp_ft_of_list (List.app (mvp_ngen_copy_ents lamonly Σ target ks T1) e1).

(** The born compile with normalised copy fields: [mvp_bshare_bixk_u] at the
    generated table.  It is literally an instance of the born compile, so
    every lemma about [mvp_bshare_bixk_u] (parametric in [ft]) applies. *)
Definition mvp_bshare_bixk_n {orc : mvp_orc} {hxf : mvp_hxf} (lamonly : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  mvp_bshare_bixk_u (ft := mvp_ngen_copy_ft lamonly Σ kn target md) Σ kn target md.

Lemma mvp_bshare_bixk_n_eq {orc : mvp_orc} {hxf : mvp_hxf} lamonly Σ kn target md :
  mvp_bshare_bixk_n lamonly Σ kn target md =
  @mvp_bshare_bixk_u orc hxf (mvp_ngen_copy_ft lamonly Σ kn target md) Σ kn target md.
Proof. reflexivity. Qed.
