import sys
p=sys.argv[1]
s=open(p,encoding='utf8').read()
def rep1(t,a,b):
    assert t.count(a)==1,(a,t.count(a)); return t.replace(a,b)
a=s.index("Theorem copy_ncc_typed_gen (wfΣt")
e=s.index("\nQed.\n",a)+len("\nQed.\n")
old=s[a:e]
pi=old.index("\nProof.\n")
stmt, proof = old[:pi+1], old[pi+1:]
HBK="  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)\n"
FBP="  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)\n"
HBNB=" (hbnb : copy_born_beta (List.rev c.(cstr_args)) fb)"
def HBC(L): return ("""  (hbc : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta_fieldb_w ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some (%s)) #|caps| (mvp_cap_doms caps) k #|Ξ1| d /\\
     (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
      negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue D target cmd k (List.rev c.(cstr_args)) #|Ξ1| d))
""" % L)
HFREE="  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \\/ mvp_blead_gb lic target k cmd = true)\n"
LG="""  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
"""
HGB="""
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)"""
# --- genl statement
sl=rep1(stmt,"Theorem copy_ncc_typed_gen (wfΣt","Theorem copy_ncc_typed_genl (wfΣt")
sl=rep1(sl,HBK,HFREE)
sl=rep1(sl,FBP,FBP+LG+HBC("L Ξ1"))
sl=rep1(sl,HBNB,HGB)
# --- genl proof = old proof, adapted
pl=proof
pl=rep1(pl,"  have [hbf hbfree0] := mvp_beta_key_okb_wylx_g_inv _ _ _ _ _ _ _ _ _ _ _ _ hbk.\n  have hbc := proj1 (mvp_ctors_allb_spec cmd _) hbf bc c hbI hcI.\n","")
SPEC="(mvp_beta_fieldsb_wl_spec ue D target md _ (mvp_beta_alt_mt ue D target md mtb caps k cmd) #|caps| (mvp_cap_doms caps) k _ (Some []) false 0 hbc Ξ1 d Ξ2 eA)"
assert pl.count(SPEC)==2
pl=pl.replace(SPEC,"(hbc Ξ1 d Ξ2 eA)")
pl=rep1(pl,"      rewrite Nat.add_0_l. move/(mvp_late_lt_g_spec","      move/(mvp_late_lt_g_spec")
pl=rep1(pl,"refine (copy_fields_typed_gb wfΣt","refine (copy_fields_typed_gbl wfΣt")
pl=rep1(pl,"fb P hbg hbnb hne hcixb","fb P L G hLlen hGL hbg hGb hne hcixb")
pl=rep1(pl,"  - intros _ i A0 h. destruct i; discriminate.\n","  - intros _ i A0 h. exfalso. have hl0 := hLlen []. destruct (L []) as [|x0 l0]; [by destruct i|discriminate hl0].\n")
# --- gen: same statement, new proof
pg="""Proof.
  have [hbf hbfree0] := mvp_beta_key_okb_wylx_g_inv _ _ _ _ _ _ _ _ _ _ _ _ hbk.
  have hbc := proj1 (mvp_ctors_allb_spec cmd _) hbf bc c (nth_error_In _ _ hb) (nth_error_In _ _ hj).
  have hLlen : forall Ξ1 : context, #|mvp_beta_fdl target k 0 Ξ1 []| = #|Ξ1|
    by intros Ξ1; rewrite mvp_beta_fdl_length /=; lia.
  have hGL : forall (Ξ1 : context) d, copy_nb fb (Ξ1 ++ [d]) -> copy_nb fb Ξ1 × ∑ e, (mvp_beta_fdl target k 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl target k 0 Ξ1 []) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
  { intros Ξ1 d h. destruct (copy_nb_snoc fb Ξ1 d h) as [h1 h2]. split; [exact h1|].
    exists (mvp_beta_fdom target k #|Ξ1| d). split; [by rewrite mvp_beta_fdl_snoc|]. intros _. split; [exact h2|reflexivity]. }
  refine (copy_ncc_typed_genl wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj g fb P
    (fun Ξ1 => mvp_beta_fdl target k 0 Ξ1 []) (copy_nb fb) hLlen hGL _ hgs hglead hglate hrf hbg hbnb hborn).
  intros Ξ1 d Ξ2 eA.
  exact (mvp_beta_fieldsb_wl_spec ue D target md _ (mvp_beta_alt_mt ue D target md mtb caps k cmd) #|caps| (mvp_cap_doms caps) k _ (Some []) false 0 hbc Ξ1 d Ξ2 eA).
Qed.
"""
# --- genb
sb=rep1(stmt,"Theorem copy_ncc_typed_gen (wfΣt","Theorem copy_ncc_typed_genb (wfΣt")
sb=rep1(sb,HBK,HFREE)
sb=rep1(sb,FBP,FBP+HBC("mvp_beta_fdl_b fb 0 Ξ1 []"))
sb=rep1(sb,HBNB,"")
pb="""Proof.
  exact (copy_ncc_typed_genl wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj g fb P
    (fun Ξ1 => mvp_beta_fdl_b fb 0 Ξ1 []) (fun _ => True) (mvp_beta_fdl_b_len0 fb) (mvp_beta_fdl_b_gl fb) hbc
    hgs hglead hglate hrf hbg (fun _ _ _ _ _ _ => I) hborn).
Qed.
"""
c1="""(** Run 121 (T3, D120-3, step b): [copy_ncc_typed_gen] over an abstract
    field-domain list [L] and guard [G] (as [copy_fields_typed_gbl]).  The key
    check [hbk] is replaced by its two consequences: the lead alternative
    [hbfree0] and, for this constructor, the β-field test of every field read
    over [L] together with the late-field test ([hbc], the conclusion of
    [mvp_beta_fieldsb_wl_spec]).  [copy_ncc_typed_gen] below keeps its name
    and statement and is the instance [L := mvp_beta_fdl target k 0 · []],
    [G := copy_nb fb]; [copy_ncc_typed_genb] is the instance at the born-aware
    list [mvp_beta_fdl_b], without [copy_born_beta]. *)
"""
c2="""
Lemma mvp_beta_fdl_b_len0 fb (Ξ1 : context) : #|mvp_beta_fdl_b fb 0 Ξ1 []| = #|Ξ1|.
Proof. rewrite mvp_beta_fdl_b_length /=; lia. Qed.

Lemma mvp_beta_fdl_b_gl fb (Ξ1 : context) d : True -> True × ∑ e, (mvp_beta_fdl_b fb 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl_b fb 0 Ξ1 []) ×
  (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
Proof.
  intros _. split; [exact I|].
  exists (mvp_beta_fdom_b fb #|Ξ1| d). split; [by rewrite mvp_beta_fdl_b_snoc|].
  rewrite /mvp_beta_fdom_b. destruct (fb #|Ξ1| d.(decl_type)) as [v|]; [discriminate|]. intros _. split; reflexivity.
Qed.

(** The constructor theorem at the born-aware list: a β-field may follow a
    born field.  What remains for the checker side is a boolean test whose
    specification is [hbc]. *)
"""
new = c1 + sl + pl + "\n" + stmt + pg + c2 + sb + pb
s=s[:a]+new+s[e:]
open(p,'w',encoding='utf8').write(s)
