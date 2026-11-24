p='theories/NestedMvpBornCtor.v'; s=open(p).read()
a=s.index('Theorem born_ctor_typed_gb_mtb'); b=s.index('Qed.\n',a)+5
mtb=s[a:b]
s2=s[:a].rstrip('\n')+'\n\n'+s[b:].lstrip('\n')
c0='''    [G := copy_nb fb]; [born_ctor_typed_gb_mtb] is the instance at the
    born-aware list [mvp_beta_fdl_b], where a β-field may follow a born
    field: key check [mvp_beta_key_okb_gb], lead check
    [mvp_born_ctorsb_xb]. *)'''
assert s2.count(c0)==1
s2=s2.replace(c0,'''    [G := copy_nb fb]; the instance at the born-aware list
    [mvp_beta_fdl_b], where a β-field may follow a born field, is
    [born_ctor_typed_gb_mtb] (NestedMvpBornCtorB.v). *)''')
open(p,'w').write(s2)
i0=s.index('From MetaRocq.Utils Require Import utils.'); i1=s.index('Section BornCtor.')
imports=s[i0:i1]
assert imports.count('NestedMvpBornTyping NestedMvpBornFields.')==1
imports=imports.replace('NestedMvpBornTyping NestedMvpBornFields.','NestedMvpBornTyping NestedMvpBornFields NestedMvpBornCtor.')
j=imports.index('Lemma alli_nth_spec'); imports=imports[:j]
c1=s.index('(** The copy field of a new key over the table')
ctx=s[i1:c1].replace('Section BornCtor.','Section BornCtorB.')
hdr='''(* Distributed under the terms of the MIT license. *)
(** * Run 121 (T3, D120-3, step b): typing of a born copy constructor whose
    β-fields may follow born fields

    [born_ctor_typed_gb_mtb] is [born_ctor_typed_gb_mt]
    (NestedMvpBornCtor.v) with
    - the key check [mvp_beta_key_okb_gb] (NestedMvpBornFields.v): the
      β-field test over the born-aware field-domain list [mvp_beta_fdl_b],
      at the born view [mvp_born_fb] of each constructor;
    - the lead check [mvp_born_ctorsb_xb]: [mvp_born_ctorsb_x] without its
      first conjunct "no born field before a β-field".
    It is the instance of [born_ctor_typed_gb_mtl] at the born-aware list
    with the trivial invariant.  The section context is that of
    NestedMvpBornCtor.v.  Nothing here is called by a gate. *)
'''
new=hdr+imports+ctx+'Local Notation kcT k := (mvp_bcaps T k).\n\n'+mtb+'\nEnd BornCtorB.\n'
open('theories/NestedMvpBornCtorB.v','w').write(new)
