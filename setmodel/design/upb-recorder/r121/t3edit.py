import sys,re
p='/home/rocq4lean/wt-setmodel-m6/setmodel/theories/NestedMvpCtorTyping.v'
L=open(p,encoding='utf8').read().split('\n')
# 0-based indices
s0=4596-1; pr=4649-1
assert L[s0].startswith('Lemma copy_fields_typed_gb (wfΣt'), L[s0]
assert L[pr]=='Proof.', L[pr]
qed=next(i for i in range(pr,len(L)) if L[i]=='Qed.')
old_stmt=L[s0:pr]
body=L[s0:qed+1]
txt='\n'.join(body)
def rep(a,b,n=1):
    global txt
    assert txt.count(a)==n, (a, txt.count(a))
    txt=txt.replace(a,b)
rep('Lemma copy_fields_typed_gb (wfΣt','Lemma copy_fields_typed_gbl (wfΣt')
rep('''  (hbg : copy_born_lead A fb g) (hbnb : copy_born_beta A fb)''',
'''  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbg : copy_born_lead A fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', A = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)''')
rep('''(mvp_beta_xokw ue D (mvp_beta_fdl target k 0 Ξ1 [] ++ mvp_cap_doms caps) (subst''','''(mvp_beta_xokw ue D (L Ξ1 ++ mvp_cap_doms caps) (subst''')
rep('''       (mvp_beta_fdl target k 0 Ξ1 [] ++ mvp_cap_doms caps)\n''','''       (L Ξ1 ++ mvp_cap_doms caps)\n''')
rep('''  (copy_nb fb Ξ1 -> forall i A0, nth_error (mvp_beta_fdl target k 0 Ξ1 []) i = Some A0 -> closedn 0 A0 ->''',
    '''  (G Ξ1 -> forall i A0, nth_error (L Ξ1) i = Some A0 -> closedn 0 A0 ->''')
rep('''        (copy_nb fb (Ξ1 ++ [d]) -> no_ind_occ C d.(decl_type) = true ->''','''        (G (Ξ1 ++ [d]) -> fb #|Ξ1| d.(decl_type) = None -> no_ind_occ C d.(decl_type) = true ->''')
rep('''      copy_nb fb (Ξ1 ++ [d]) ->
      forall i A0, nth_error (mvp_beta_fdl target k 0 (Ξ1 ++ [d]) []) i = Some A0 -> closedn 0 A0 ->''','''      G (Ξ1 ++ [d]) ->
      forall i A0, nth_error (L (Ξ1 ++ [d])) i = Some A0 -> closedn 0 A0 ->''')
rep('''    { intros σ t hwn ht hnb i A0. have hnb1 := proj1 (copy_nb_snoc fb Ξ1 d hnb). rewrite mvp_beta_fdl_snoc. destruct i as [|i]; cbn [nth_error].
      - rewrite /mvp_beta_fdom /mvp_fdom /mvp_beta_spec. cbn [Nat.add].
        destruct (no_ind_occ k.1.1 d.(decl_type)) eqn:hn; cbn [andb]; [|intros [= <-]; discriminate].
        destruct (mvp_beta target _) eqn:hb; [intros [= <-]; discriminate|].
        intros [= <-] hcl. first [exact (ht hnb hn hb hcl)|exact (ht hnb hn eq_refl hcl)].''',
'''    { intros σ t hwn ht hnb i A0. destruct (hGL Ξ1 d hnb) as [hnb1 [e0 [eL he]]]. rewrite eL. destruct i as [|i]; cbn [nth_error].
      - intros [= <-] hcl0. destruct (he hcl0) as [hfN ee]. move: hcl0. rewrite ee /mvp_beta_fdom /mvp_fdom /mvp_beta_spec.
        destruct (no_ind_occ k.1.1 d.(decl_type)) eqn:hn; cbn [andb]; [|discriminate].
        destruct (mvp_beta target _) eqn:hb; [discriminate|].
        intros hcl. first [exact (ht hnb hfN hn hb hcl)|exact (ht hnb hfN hn eq_refl hcl)].''')
rep('''          -- intros hnb. exfalso. have := proj2 (copy_nb_snoc fb Ξ1 d hnb). congruence.''',
    '''          -- apply hinv3'; [exact hwn|]. intros _ hfN. congruence.''')
rep('''have hinv3b := hinv3 (hbnb Ξ1 d T t' eA eb).''','''have hinv3b := hinv3 (hGb Ξ1 d T t' eA eb).''')
rep('''have efl : #|mvp_beta_fdl target k 0 Ξ1 []| = #|Ξc| by rewrite mvp_beta_fdl_length eq1 /=; lia.''','''have efl : #|L Ξ1| = #|Ξc| by rewrite hLlen eq1.''',3)
rep('''-- apply hinv3'; [exact hwn|]. intros _ _ hb hclX.''','''-- apply hinv3'; [exact hwn|]. intros _ _ _ hb hclX.''')
rep('''intros _ hn'. congruence.''','''intros _ _ hn'. congruence.''',2)
cor=old_stmt+['''Proof.
  have hLlen : forall Ξ1 : context, #|mvp_beta_fdl target k 0 Ξ1 []| = #|Ξ1|
    by intros Ξ1; rewrite mvp_beta_fdl_length /=; lia.
  have hGL : forall (Ξ1 : context) d, copy_nb fb (Ξ1 ++ [d]) -> copy_nb fb Ξ1 × ∑ e, (mvp_beta_fdl target k 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl target k 0 Ξ1 []) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
  { intros Ξ1 d h. destruct (copy_nb_snoc fb Ξ1 d h) as [h1 h2]. split; [exact h1|].
    exists (mvp_beta_fdom target k #|Ξ1| d). split; [by rewrite mvp_beta_fdl_snoc|]. intros _. split; [exact h2|reflexivity]. }
  exact (copy_fields_typed_gbl wfΣt A g g1 hg1 res ri s fb P (fun Ξ1 => mvp_beta_fdl target k 0 Ξ1 []) (copy_nb fb) hLlen hGL
    hbg hbnb hne hcix hbody hT hgl hgb hgs hs2rel hlate hbeta hrec hborn hres).
Qed.''']
new=L[:s0]+['''(** Run 121 (T3, D120-3): the fields lemma over an abstract field-domain list
    [L] and guard [G].  [copy_fields_typed_gb] below is the instance
    [L := mvp_beta_fdl target k 0 · []], [G := copy_nb fb]; a born-aware list
    (a dummy, non closed domain at the born positions) takes [G := fun _ => True],
    so that a β-field may follow a born field. *)''']+txt.split('\n')+['']+cor+L[qed+1:]
open(p,'w',encoding='utf8').write('\n'.join(new))
print('ok', qed+1)
