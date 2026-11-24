import sys
p=sys.argv[1]; s=open(p).read()
a="    Nothing here is called by a gate. *)"
assert s.count(a)==1 and 'mvp_born_leadb_x2' not in s
s=s.replace(a,"""    The last section splits the born lead check [mvp_born_leadb_x]
    (NestedMvpBornLeadX.v): its first conjunct (no born field before a
    β-field) is what the born-aware list makes unnecessary; the rest is
    [mvp_born_leadb_x2], with the check over a table [mvp_born_ctorsb_xb].

    Nothing here is called by a gate. *)""")
s+='''
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornLeadX.

(** The born lead check without its first conjunct. *)
Section BornLead2.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Section Key.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Definition mvp_born_leadb_x2 (bc : one_inductive_body) (c : constructor_body) : bool :=
  let gb := mvp_born_first Σ target md T C cmd k kc Tc 0 Tc in
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (mvp_born_at Σ target md T C cmd k kc Tc i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc.

Lemma mvp_born_leadb_x_eq bc c : mvp_born_leadb_x lic lsc Σ target md T C cmd k kc Tc bc c =
  alli (fun i d => (i <=? mvp_born_first Σ target md T C cmd k kc Tc 0 Tc) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  mvp_born_leadb_x2 bc c.
Proof. reflexivity. Qed.

Lemma mvp_born_leadb_x2_of bc c : mvp_born_leadb_x lic lsc Σ target md T C cmd k kc Tc bc c -> mvp_born_leadb_x2 bc c.
Proof. rw mvp_born_leadb_x_eq. by move/andP => [_ h]. Qed.
End Key.

Definition mvp_born_ctorsb_xb (keys : list mvp_key) (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in
        mvp_born_leadb_x2 T k.1.1 cmd k kc Tc b c &&
        (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb Σ target md T k.1.1 cmd k kc Tc) 0 Tc))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_ctorsb_xb_of keys T : mvp_born_ctorsb_x lic lsc Σ target md keys T -> mvp_born_ctorsb_xb keys T.
Proof.
  rw /mvp_born_ctorsb_x /mvp_born_ctorsb_xb. move/forallb_forall => h. apply forallb_forall => k hk.
  have := h k hk. destruct (mvp_container Σ k) as [cmd|]; [|reflexivity]. cbv zeta.
  move/forallb_forall => h1. apply forallb_forall => b hb. move: (h1 b hb) => /forallb_forall h2.
  apply forallb_forall => c hc. move: (h2 c hc) => /andP [h3 ->]. by rw (mvp_born_leadb_x2_of _ _ _ _ _ _ _ _ h3).
Qed.
End BornLead2.
'''
open(p,'w').write(s)
