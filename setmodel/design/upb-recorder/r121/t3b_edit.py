import sys
p=sys.argv[1]
s=open(p,encoding='utf8').read()
a=s.index("Lemma copy_fields_typed_gb (wfΣt")
b=s.index("Proof.",a)
e=s.index("Qed.",b)+len("Qed.")
stmt=s[a:b]
assert stmt.count("mvp_beta_fdl target k 0 Ξ1 []")==3, stmt.count("mvp_beta_fdl target k 0 Ξ1 []")
st=stmt.replace("Lemma copy_fields_typed_gb (wfΣt","Lemma copy_fields_typed_gbb (wfΣt")
assert " (hbnb : copy_born_beta A fb)" in st
st=st.replace(" (hbnb : copy_born_beta A fb)","")
st=st.replace("mvp_beta_fdl target k 0 Ξ1 []","mvp_beta_fdl_b fb 0 Ξ1 []")
assert "(copy_nb fb Ξ1 -> forall i A0, nth_error" in st
st=st.replace("(copy_nb fb Ξ1 -> forall i A0, nth_error","(forall i A0, nth_error")
new = r"""

(** Run 121 (T3, D120-3, first part of step b): the born-aware field-domain
    list.  At a born position the entry is the non closed dummy [tRel 0] (as
    [mvp_fdom] does for a recursive or β field), so it is never used by
    [mvp_beta_okb]; elsewhere it is [mvp_beta_fdom].  It satisfies the
    hypotheses of [copy_fields_typed_gbl] with the trivial guard:
    [copy_fields_typed_gbb] is [copy_fields_typed_gb] without
    [copy_born_beta], i.e. a β-field may follow a born field. *)
Definition mvp_beta_fdom_b (fb : nat -> term -> option nested_field_view) (q : nat) (dc : context_decl) : term :=
  match fb q dc.(decl_type) with Some _ => tRel 0 | None => mvp_beta_fdom target k q dc end.
Fixpoint mvp_beta_fdl_b (fb : nat -> term -> option nested_field_view) (q : nat) (Ξ : context) (l : list term) : list term :=
  match Ξ with [] => l | dc :: Ξ => mvp_beta_fdl_b fb (S q) Ξ (mvp_beta_fdom_b fb q dc :: l) end.

Lemma mvp_beta_fdl_b_snoc fb Ξ : forall q d l,
  mvp_beta_fdl_b fb q (Ξ ++ [d]) l = mvp_beta_fdom_b fb (q + #|Ξ|) d :: mvp_beta_fdl_b fb q Ξ l.
Proof.
  induction Ξ as [|e Ξ IH]; intros q d l; cbn [app mvp_beta_fdl_b length].
  - by rewrite Nat.add_0_r.
  - by rewrite IH -Nat.add_succ_comm.
Qed.

Lemma mvp_beta_fdl_b_length fb Ξ : forall q l, #|mvp_beta_fdl_b fb q Ξ l| = #|Ξ| + #|l|.
Proof.
  induction Ξ as [|e Ξ IH]; intros q l; cbn [mvp_beta_fdl_b length]; [done|]. rewrite IH /=. lia.
Qed.

(** Without a born field the two lists agree. *)
Lemma mvp_beta_fdl_b_nb fb Ξ : copy_nb fb Ξ -> mvp_beta_fdl_b fb 0 Ξ [] = mvp_beta_fdl target k 0 Ξ [].
Proof.
  induction Ξ as [|d Ξ IH] using rev_ind; [reflexivity|]. intros h.
  destruct (copy_nb_snoc fb Ξ d h) as [h1 h2].
  rewrite mvp_beta_fdl_b_snoc mvp_beta_fdl_snoc (IH h1) /mvp_beta_fdom_b /= h2. reflexivity.
Qed.

""" + st + r"""Proof.
  have hLlen : forall Ξ1 : context, #|mvp_beta_fdl_b fb 0 Ξ1 []| = #|Ξ1|
    by intros Ξ1; rewrite mvp_beta_fdl_b_length /=; lia.
  have hGL : forall (Ξ1 : context) d, True -> True × ∑ e, (mvp_beta_fdl_b fb 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl_b fb 0 Ξ1 []) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
  { intros Ξ1 d _. split; [exact I|].
    exists (mvp_beta_fdom_b fb #|Ξ1| d). split; [by rewrite mvp_beta_fdl_b_snoc|].
    rewrite /mvp_beta_fdom_b. destruct (fb #|Ξ1| d.(decl_type)) as [v|]; [discriminate|]. intros _. split; reflexivity. }
  intros T Ξ1 Ξc h1 h2 h3 h4 h5 h6 h7.
  exact (copy_fields_typed_gbl wfΣt A g g1 hg1 res ri s fb P (fun Ξ1 => mvp_beta_fdl_b fb 0 Ξ1 []) (fun _ => True) hLlen hGL
    hbg (fun _ _ _ _ _ _ => I) hne hcix hbody hT hgl hgb hgs hs2rel hlate hbeta hrec hborn hres T Ξ1 Ξc h1 h2 h3 h4 h5 (fun _ => h6) h7).
Qed.
"""
s=s[:e]+new+s[e:]
open(p,'w',encoding='utf8').write(s)
