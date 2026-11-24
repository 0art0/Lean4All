import sys
p=sys.argv[1]; s=open(p).read()
def rep1(t,a,b):
    assert t.count(a)==1, (t.count(a), a[:70]); return t.replace(a,b)
s=rep1(s,'NestedMvpBornLeadX NestedMvpBornTyping.','NestedMvpBornLeadX NestedMvpBornTyping NestedMvpBornFields.')
st=s.index('Theorem born_ctor_typed_gb_mt (wfΣt : wf Σt.1)'); en=s.index('Qed.\n',st)+5
old=s[st:en]; stmt,proof=old.split('\nProof.\n'); stmt+='\n'
HCT='  (hctors : mvp_born_ctorsb_x lic lsc D target md keys T)\n'
HBK='  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) (Some []) #|kcT k|\n     (mvp_cap_doms (kcT k)) k cmd = true)\n'
HJ='(hj : nth_error bc.(ind_ctors) j = Some c) :\n'
# general statement
g=rep1(stmt,'Theorem born_ctor_typed_gb_mt (wfΣt','Theorem born_ctor_typed_gb_mtl (wfΣt')
g=rep1(g,HCT,''); g=rep1(g,HBK,'')
g=rep1(g,HJ,'''(hj : nth_error bc.(ind_ctors) j = Some c)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) #|Ξ1| d.(decl_type) = None) ×
        (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \\/ mvp_blead_gb lic target k cmd = true)
  (hbc : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta_fieldb_w ue D target md (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) (Some (L Ξ1)) #|kcT k|
       (mvp_cap_doms (kcT k)) k #|Ξ1| d /\\
     (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
      negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue D target cmd k (List.rev c.(cstr_args)) #|Ξ1| d))
  (hb2 : mvp_born_leadb_x2 lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) = Some t' -> G Ξ1) :
''')
# general proof
gp=proof
a=gp.index('  have hck :'); b=gp.index('  move/andP: hck => [hlb _].\n')+len('  move/andP: hck => [hlb _].\n')
HCK=gp[a:b]; gp=gp[:a]+gp[b:]
gp=rep1(gp,'  rewrite /mvp_born_leadb_x in hlb. move/andP: hlb => [hb1 hb2].\n','  rewrite /mvp_born_leadb_x2 in hb2. cbv zeta in hb2.\n')
gp=rep1(gp,'refine (copy_ncc_typed_gen Σ0','refine (copy_ncc_typed_genl Σ0')
gp=rep1(gp,'hcix hbk hs2k','hcix hbfree0 hs2k')
gp=rep1(gp,'fb (fun _ => True)\n    (Nat.le_min_l _ _) _ _ _ _ _ _).','fb (fun _ => True) L G hLlen hGL hbc\n    (Nat.le_min_l _ _) _ _ _ _ hGb _).')
a=gp.index('  - (* no born field before a β-field *)'); b=gp.index('  - (* the born fields are typed *)')
BUL=gp[a:b]; gp=gp[:a]+gp[b:]
bl=BUL.split('\n'); assert bl[0].startswith('  - (*')
bulbody='\n'.join(bl[1:])
# instance proof
ip='''  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
'''+HCK+'''  have [hbf hbfree0] := mvp_beta_key_okb_wylx_g_inv _ _ _ _ _ _ _ _ _ _ _ _ hbk.
  have hbc0 := proj1 (mvp_ctors_allb_spec cmd _) hbf bc c hbI hcI.
  move: hlb. rewrite mvp_born_leadb_x_eq => /andP [hb1 hb2].
  set (A := List.rev c.(cstr_args)) in *.
  set (fb := mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) A).
  have hfbN : forall q t, fb q t = None <-> mvp_born_at D target md T k.1.1 cmd k (kcT k) A q t = None.
  { intros q t. rewrite /fb /mvp_born_fb. destruct mvp_born_at as [[[[? ?] ?] ?]|]; split; intros h; try discriminate; reflexivity. }
  set (gb := mvp_born_first D target md T k.1.1 cmd k (kcT k) A 0 A) in *.
  refine (born_ctor_typed_gb_mtl wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hrfb hrs hro hlead hcix
    hs2k hassum b0 bc j c hb hj (fun Ξ1 => mvp_beta_fdl target k 0 Ξ1 []) (copy_nb fb) _ _ hbfree0 _ hb2 _).
  - intros Ξ1. rewrite mvp_beta_fdl_length /=. lia.
  - intros Ξ1 d h. destruct (copy_nb_snoc fb Ξ1 d h) as [h1 h2]. split; [exact h1|].
    exists (mvp_beta_fdom target k #|Ξ1| d). split; [by rewrite mvp_beta_fdl_snoc|]. intros _. split; [exact h2|reflexivity].
  - intros Ξ1 d Ξ2 eA.
    exact (mvp_beta_fieldsb_wl_spec ue D target md _ (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) #|kcT k|
      (mvp_cap_doms (kcT k)) k _ (Some []) false 0 hbc0 Ξ1 d Ξ2 eA).
  - (* no born field before a β-field *)
'''+bulbody.rstrip('\n')+'\nQed.\n'
# born-aware statement and proof
bs=rep1(stmt,'Theorem born_ctor_typed_gb_mt (wfΣt','Theorem born_ctor_typed_gb_mtb (wfΣt')
bs=rep1(bs,HCT,'  (hctors : mvp_born_ctorsb_xb lic lsc D target md keys T)\n')
bs=rep1(bs,HBK,'''  (hbk : mvp_beta_key_okb_gb ue D target md lic lsc (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k))
     (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) (Some []) #|kcT k| (mvp_cap_doms (kcT k)) k cmd = true)
''')
HCK2=rep1(HCK,'mvp_born_leadb_x lic lsc','mvp_born_leadb_x2 lic lsc')
HCK2=rep1(HCK2,'  move/andP: hck => [hlb _].\n','  move/andP: hck => [hb2 _].\n')
bp='''  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
'''+HCK2+'''  have [hbfree0 hbc] := mvp_beta_key_okb_gb_hbc _ _ _ _ _ _ _ _ _ _ _ _ hbk.
  refine (born_ctor_typed_gb_mtl wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hrfb hrs hro hlead hcix
    hs2k hassum b0 bc j c hb hj
    (fun Ξ1 => mvp_beta_fdl_b target k (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 Ξ1 [])
    (fun _ => True) _ _ hbfree0 (hbc bc c hbI hcI) hb2 (fun _ _ _ _ _ _ => I)).
  - intros Ξ1. exact (@mvp_beta_fdl_b_len0 orc hxf Σ0 kn target md ue k cmd (kcT k) mt 0 _ Ξ1).
  - apply mvp_beta_fdl_b_gl.
Qed.
'''
new=('''(** Run 121 (T3, D120-3, step b): the theorem over an abstract field-domain
    list [L] with its invariant [G] (as [copy_ncc_typed_genl],
    NestedMvpCtorTyping.v), the key check read as its two consequences
    [hbfree0], [hbc] and the born lead check without its first conjunct
    ([mvp_born_leadb_x2], NestedMvpBornFields.v).  [born_ctor_typed_gb_mt]
    below, statement unchanged, is the instance at the former list with
    [G := copy_nb fb]; [born_ctor_typed_gb_mtb] is the instance at the
    born-aware list [mvp_beta_fdl_b], where a β-field may follow a born
    field: key check [mvp_beta_key_okb_gb], lead check
    [mvp_born_ctorsb_xb]. *)
'''+g+'Proof.\n'+gp+'\n'+stmt+'Proof.\n'+ip+'\n'+bs+'Proof.\n'+bp)
s=s[:st]+new+s[en:]
open(p,'w').write(s)
