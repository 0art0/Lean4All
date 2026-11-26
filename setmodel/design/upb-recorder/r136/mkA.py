import re
R='/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r136/tools/'
T='/home/rocq4lean/wt-setmodel-m6/setmodel/theories/'
h=open(R+'A_head.v').read()
I4='NestedMvpCtorTypingI4.'
ab={
'mvp_original_body_indices':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn onI hidx',
'mvp_rename_arities':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx',
'mvp_agree':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx',
'mvp_prefix_agree':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx',
'mvp_rec_agree':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0',
'mvp_typing_swap':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0',
'mvp_lift_typing_swap':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0',
'mvp_wf_local_swap':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa hidx hcps0',
'mvp_params_wf_target':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0',
'orig_index_inst':'(orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx)',
}
def rep(m):
    n=m.group(1)
    if n=='mvp_fields_typed': return ''
    return 'Local Abbreviation %s := (%s%s %s) (only parsing).'%(n,I4,n,ab[n])
h=re.sub(r'\(\* dropped: Lemma (\S+)[^*]*\*\)',rep,h)
h=h.replace('(* Run 135: generated twin of NestedMvpCtorTyping at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)',
 '(* Run 136: the section context of NestedMvpCtorTypingI4 (lemmas abbreviated to it) and the typing of an original\n   occurrence field of the G2 (ix) share: [orig_occ_typed_ix_tb], [orig_occ_typed_ix]. *)')
h=h.replace('NestedMvpBornTwinsIx .','NestedMvpBornTwinsIx NestedMvpCtorTypingI4 NestedMvpCompileIx NestedMvpShareIx NestedMvpOrigIxChecks.')
src=open(T+'NestedMvpCtorTypingI4.v').read().split('\n')
body='\n'.join(src[794:911])
assert body.startswith('Lemma orig_occ_typed_g_tb_ag'), body[:50]
body=body.replace('orig_occ_typed_g_tb_ag','orig_occ_typed_ix_tb').replace('orig_occ_typed_g_t_ag','orig_occ_typed_ix')
body=body.replace('(eb : base = mvp_base D kn target md k)','(eb : base = mvp_base_in D keys k)')
body=body.replace('mvp_fix_inv g','mvp_fix_inv_ix D kn target md ik g')
body=body.replace('mvp_occurrence D kn target md g','mvp_occurrence_k_ix D kn target md ik g')
body=body.replace('mvp_original_field D kn target md g','mvp_original_field_sh_ix D kn target md ik keys g')
body=body.replace('mvp_occurrence_some _ _ _ _ _ _ _ ho','mvp_occurrence_k_ix_some D kn target md ik _ _ _ _ ho')
body=body.replace('mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho','mvp_occurrence_k_ix_inv D kn target md ik _ _ _ _ _ ho')
body=body.replace('rewrite /mvp_original_field ho0','rewrite /mvp_original_field_sh_ix ho0')
out=h.rstrip()+'\n\nContext (ik keys : list mvp_key).\n\n'+body+'\n\nEnd CopyT.\nEnd CopyA.\nEnd Copy.\nEnd Env.\nEnd WithOrc1.\n'
open(T+'NestedMvpCtorTypingIx.v','w').write(out)
