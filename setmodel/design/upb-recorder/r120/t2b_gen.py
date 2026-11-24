import re,sys
W='/home/rocq4lean/wt-setmodel-m6/setmodel/theories/'
def rd(f): return open(W+f).read()
def block(s, start, end='Qed.'):
    i=s.index(start); j=s.index(end,i)+len(end); return s[i:j]
idx=rd('NestedMvpBornIdx.v'); old=rd('NestedMvpBornOld.v'); ctor=rd('NestedMvpBornCtor.v')
# header of the section, from BornIdx
i=idx.index('Section BornIdx.'); j=idx.index('Lemma born_params_wf')
sec=idx[i:j].replace('Section BornIdx.','Section BornMt.')
imp_i=idx.index('From MetaRocq.Utils'); imp_j=idx.index('(** The [ncc_indices] judgement')
l10=rd('NestedMvpBornL10.v'); a=l10.index('From MetaRocq.Utils'); b_=l10.index('Set Default Goal Selector')
imports=l10[a:b_].replace('NestedMvpBornLp NestedMvpConvRup2.','NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt.')+'From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.\nFrom MetaRocq.PCUIC Require PCUICContextConversionTyp.\nFrom MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping\n  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle.\nSet Default Goal Selector "!".\nImport PCUICEnvironment.\n'
assert 'NestedMvpBornL10 NestedMvpBetaMt' in imports
MT='''(wfΣt : wf Σt.1)
  (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
     ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) ×
       (b'.(ind_indices) = b.(ind_indices)))
  ue'''
EXPL='(pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) (hcvx := hcvx) (hlic := hlic) (hlic_of := hlic_of) (hlsc := hlsc) (hlsc_of := hlsc_of) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 hcpsa'
def common(t):
    n=t.count('(wfΣt : wf Σt.1) ue'); assert n==1,n
    t=t.replace('(wfΣt : wf Σt.1) ue',MT)
    a='(mvp_beta_alt ue D target md kn (kcT k) k cmd)'; assert t.count(a)==1
    t=t.replace(a,'(mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd)')
    return t
def sub1(t,a,b,n=1):
    assert t.count(a)==n,(a,t.count(a)); return t.replace(a,b)
# 1 born_ctor_typed_mt
t1=common(block(ctor,'Theorem born_ctor_typed (wfΣt'))
t1=sub1(t1,'Theorem born_ctor_typed ','Theorem born_ctor_typed_mt ')
t1=sub1(t1,'exact (born_ctor_typed_gb wfΣt ue','exact (born_ctor_typed_gb_mt '+EXPL+'\n    wfΣt mtb hmtb ue')
# 2 old
t2=common(block(old,'Theorem born_ctor_old_typed (wfΣt'))
t2=sub1(t2,'Theorem born_ctor_old_typed ','Theorem born_ctor_old_typed_mt ')
t2=sub1(t2,'born_ctor_typed_gb '+EXPL+'\n    wfΣt ue','born_ctor_typed_gb_mt '+EXPL+'\n    wfΣt mtb hmtb ue')
t2=sub1(t2,'mvp_copy_field_b_old_conv wfΣt','mvp_copy_field_b_old_conv Σ0 kn target md ik keys T wfΣt')
# 3 any
t3=common(block(old,'Theorem born_ctor_any_typed (wfΣt'))
t3=sub1(t3,'Theorem born_ctor_any_typed ','Theorem born_ctor_any_typed_mt ')
t3=sub1(t3,'exact (born_ctor_old_typed wfΣt ue','exact (born_ctor_old_typed_mt wfΣt mtb hmtb ue')
t3=sub1(t3,'exact (born_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI\n      hblk hpa hidx hcps0 hcpsa wfΣt ue','exact (born_ctor_typed_mt wfΣt mtb hmtb ue')
# 4 idx gb
pw=block(idx,'Lemma born_params_wf').replace('born_params_wf','born_params_wf_mt')
t4=common(block(idx,'Theorem born_ctor_idx_gb (wfΣt'))
t4=sub1(t4,'Theorem born_ctor_idx_gb ','Theorem born_ctor_idx_gb_mt ')
t4=sub1(t4,'born_ctor_typed_gb '+EXPL+'\n    wfΣt ue','born_ctor_typed_gb_mt '+EXPL+'\n    wfΣt mtb hmtb ue')
t4=sub1(t4,'(kcT k) (mvp_compile D kn target md) hlead hbk hs2k','(kcT k) mtb hlead hbk hs2k')
t5=common(block(idx,'Theorem born_ctor_idx_any (wfΣt'))
t5=sub1(t5,'Theorem born_ctor_idx_any ','Theorem born_ctor_idx_any_mt ')
t5=sub1(t5,'born_ctor_idx_gb wfΣt ue','born_ctor_idx_gb_mt wfΣt mtb hmtb ue')
t5=sub1(t5,'born_ctor_typed_gb '+EXPL+'\n      wfΣt ue','born_ctor_typed_gb_mt '+EXPL+'\n      wfΣt mtb hmtb ue')
t5=sub1(t5,'born_params_wf)','born_params_wf_mt)')
hdr='''(* Distributed under the terms of the MIT license. *)
(** * Run 120 (D119-4): the consumer theorems of the born table at a
    reference block

    The beta alternatives of the key check ([hbk]) were read in the old
    compiled block [mvp_compile] ([mvp_beta_alt]).  Run 119 stated the
    generic-field form at any block [mtb] whose bodies have the sorts and
    index telescopes of the born block ([born_ctor_typed_gb_mt],
    NestedMvpBornCtor.v).  Here the table forms follow, with the same
    proofs: [born_ctor_typed_mt] (new key), [born_ctor_old_typed_mt] (old
    key), [born_ctor_any_typed_mt], [born_ctor_idx_gb_mt],
    [born_ctor_idx_any_mt].  The run 65 / run 119 theorems are the
    instances at [mtb := mvp_compile D kn target md]; at [mtb := mt] the
    hypothesis [hmtb] is trivial ([born_mtb_self]).

    The acceptance follows the same reading: [mvp_born_keyb_bg] is the key
    check of run 119 with the beta alternatives read in the born block
    [bsh_mt]; [mvp_born_okb_gul10b] is the run 120 acceptance with it, and
    [mvp_born_okb_gul11] the lazy disjunction with [mvp_born_okb_gul10]
    (implied by it, hence by [mvp_born_okb_gul9]).  The consumers at the
    run 120 oracles: [born_ctor_*_lv10_mt].

    Nothing here is wired into the gate.  No new hypothesis, no fuel. *)
'''
body='\n\n'.join([pw,t1,t2,t3,t4,t5])
self_='''
(** The born block is its own reference block. *)
Lemma born_mtb_self (mt : mutual_inductive_body) i b : nth_error mt.(ind_bodies) i = Some b ->
  ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)).
Proof. intros h. exists b. exact (h, (eq_refl, eq_refl)). Qed.
'''
open('NestedMvpBornMt.v','w').write(hdr+imports+self_+'\n'+sec+body+'\n\nEnd BornMt.\n'+open('tail.v').read())
