import re
src=open('NestedMvpArgSOpenZ13.v').read()
i_imp=src.index('From MetaRocq.Utils')
i_set=src.index('Set Default Goal Selector')
imports=src[i_imp:i_set]
body=src[i_set:]
imports=imports.replace('NestedMvpConvCert NestedMvpArgSOpenZ12.','NestedMvpConvCert NestedMvpArgSOpenZ12\n  NestedMvpConvRup NestedMvpArgSOpenZ13.')
assert 'NestedMvpArgSOpenZ13.' in imports
cs=body.index('Section ChecksN12.'); ss=body.index('Section SoundN12.')
pre,chk,snd=body[:cs],body[cs:ss],body[ss:]
def ren(t):
    t=t.replace('n13','n14').replace('sopenz13','sopenz14').replace('hargs13','hargs14').replace('invol13','invol14')
    t=t.replace('mvp_copy_dv7','mvp_copy_dv8')
    return t
pre=ren(pre); chk=ren(chk); snd=ren(snd)
chk=chk.replace('n12','n13')
old=pre[pre.index('(** The run 115'):pre.index('Definition mvp_copy_dv8')] if '(** The run 115' in pre else None
i=pre.index('Definition mvp_copy_dv8'); j=pre.index('\n',i)
# comment preceding the definition, if any
k=pre.rfind('(**',0,i)
if k!=-1 and pre[k:i].strip().endswith('*)') and pre[k:i].count('\n')<6: start=k
else: start=i
pre=pre[:start]+"(** The run 116 oracle: [mvp_cv_d7], or the raise through nested template\n    inductives [mvp_cv_rupd], also after the certified unfolding of the\n    expected type (NestedMvpConvRup.v). *)\nDefinition mvp_copy_dv8 (D : global_declarations) := mvp_cv_d8 (lookup_global D) mvp_poly_inst D."+pre[j:]
# soundness of the oracle
n=snd.count('mvp_cv_d7_sound (lookup_global')
assert n==2, n
snd=re.sub(r'mvp_cv_d7_sound \(lookup_global ([^)]*\)?)\) mvp_poly_inst (\S+) (\S+) \(fun _ => eq_refl\)',
           lambda m: 'mvp_cv_d8_sound (lookup_global %s) mvp_poly_inst %s %s (fun _ => eq_refl)'%(m.group(1),m.group(2),m.group(3)), snd)
assert snd.count('mvp_cv_d8_sound')==2
old="""Lemma mvp_swap_invol14"""
new="""Lemma copy_n14_twin_args13 : mvp_args_capb_n13 ue D kn target md mt0 kc k' cmd' = true.
Proof.
  rw /mvp_args_capb_n13 /mvp_args_r11_capb_n13 /=. by rw (mvp_args_capb_n14_telescope _ _ _ _ _ _ _ _ _ hargs14).
Qed.

Lemma mvp_swap_invol14"""
assert old in snd; snd=snd.replace(old,new,1)
a=snd.index("  destruct (mvp_arg_capb_n12 ue D kn target md mt0 kc ui a p) eqn:h => /= h'.")
b=snd.index("  - exact (copy_arg_tgt_sopenz14 wfΣt a p h').")
new="""  destruct (mvp_arg_capb_n13 ue D kn target md mt0 kc ui a p) eqn:h => /= h'.
  - exact (copy_arg_tgt_n13_g Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 hcpsa ue hue k' cmd'
      kc mt0 hmt0r copy_n14_twin_args13 wfΣt a p hp h).
"""
snd=snd[:a]+new+snd[b:]

# lazy alternatives
old="  mvp_arg_capb_n13 ue D kn target md mt caps ui a p || mvp_sopenz14_arg_mb ue D kn target md mt caps ui a p."
assert old in chk
chk=chk.replace(old,"  if mvp_arg_capb_n13 ue D kn target md mt caps ui a p then true else mvp_sopenz14_arg_mb ue D kn target md mt caps ui a p.")
old="  mvp_args_r11_capb_n14 caps k cmd || mvp_dargs_capb_n14 caps k cmd."
assert old in chk
chk=chk.replace(old,"  if mvp_args_r11_capb_n14 caps k cmd then true else mvp_dargs_capb_n14 caps k cmd.")
a=chk.index("Lemma mvp_args_capb_n14_of_n13"); b=chk.index("End ChecksN12.")
chk=chk[:a]+"""Lemma mvp_args_r11_capb_n14_of_n13 caps k cmd :
  mvp_args_r11_capb_n13 ue D kn target md mt caps k cmd -> mvp_args_r11_capb_n14 caps k cmd.
Proof.
  rw /mvp_args_r11_capb_n13 /mvp_args_r11_capb_n14. move=> /andP [h1 h2]. rw h2 andbT. move: h1.
  generalize k.2 (List.rev cmd.(ind_params)). induction l as [|a l IH]; intros [|p ps]; cbn; try done.
  move=> /andP [ha hl]. rw (mvp_arg_capb_n14_of_n13 _ _ _ _ ha). exact (IH _ hl).
Qed.

Lemma mvp_args_capb_n14_of_n13 caps k cmd : mvp_args_capb_n13 ue D kn target md mt caps k cmd -> mvp_args_capb_n14 caps k cmd.
Proof.
  rw /mvp_args_capb_n13 /mvp_args_capb_n14. move=> /orP [h|h].
  - by rw (mvp_args_r11_capb_n14_of_n13 _ _ _ h).
  - case: ifP => // _. move: h. rw /mvp_dargs_capb_n13 /mvp_dargs_capb_n14 => /andP [h1 h2]. rw h2 andbT.
    exact (mvp_dargs_go_n14_of_n13 _ _ _ _ _ _ h1).
Qed.

Lemma mvp_args_capb_n14_telescope caps k cmd : mvp_args_capb_n14 caps k cmd -> mvp_cap_tel_wb ue D mvp_wx caps.
Proof.
  rw /mvp_args_capb_n14. case: ifP.
  - rw /mvp_args_r11_capb_n14. by move=> /andP [_ ->].
  - move=> _. rw /mvp_dargs_capb_n14. by move=> /andP [_ ->].
Qed.

"""+chk[b:]
doc=doc='''(** * Run 116 (D115-2): the n14 argument check

    [mvp_sopenz14_arg_mb] is [mvp_sopenz13_arg_mb] (NestedMvpArgSOpenZ13.v)
    with the oracle [mvp_copy_dv8 = mvp_cv_d8] (NestedMvpConvRup.v): on top
    of [mvp_cv_d7] a comparison may be closed by raising the inferred type
    through nested template inductives ([type_Raise], then [conv_up_Ind]
    at every nested movable inductive, [mvp_cv_rupd]), also after the
    certified unfolding of the expected type ([mvp_cv_c7]).
    [mvp_arg_capb_n14 := if n13 then true else sopenz14] (old implies new:
    [mvp_args_capb_n14_of_n13]); the soundness chain
    ([copy_arg_tgt_sopenz14], [copy_arg_tgt_n14_g], [copy_dsubslet_n14],
    [copy_subslet_tgt_n14]) has the n13 statements; the n13 case reuses
    [copy_arg_tgt_n13_g] at the parameter-free twin key.  Soundness of the
    new oracle is [mvp_cv_d8_sound] (same hypotheses as [mvp_cv_d7_sound]).
    No new model hypothesis.  Not wired into the gate. *)
'''
open('NestedMvpArgSOpenZ14.v','w').write(doc+imports+pre+chk+snd)
