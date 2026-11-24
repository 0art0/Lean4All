# D118-1, option (A): moved type arguments do not count in the sort of a copy

Run 119. The decision taken on D118-1 is (A). This document says what (A)
is, what was built for it in run 119, what it needs in the model and in
the typing of the born environment, the statements that change, and the
obstacle at which the build stopped. The previous revision of this file
(commit `2cf0594ee`) compared the options and measured option B; its
table is recalled in section 8.

Marks: **[V]** measured by Rocq (`vm_compute`) under the certified
universe table (377 true pairs and 79 false pairs at the fixed point of
the acceptance probe; 395 true pairs after the round of section 6);
*recorder* = native recorder, untrusted.

## 0. Summary

- (A), stated exactly: a capture whose type is a sort, `X : Type@{l}`,
  counts in the sort of the copy at `Type@{l}`, the sort its *value*
  lives in, and not at `Type@{l+1}`, the sort of the binder. Section 2.
- The model-side fact is proved: the denotation of an inductive type at
  given parameters and indices is in the universe as soon as the
  arguments determined by the indices have their values in the universe
  and the other arguments are small (`theories/ModelFibreSmall.v`,
  `ind_sem_fibre_in_univ`, `ind_sem_forced_in_univ`). Section 3.
- The copy sort of (A) is defined, with the old tests answered first and
  the lemmas "old implies new" (`theories/NestedMvpBornSortA.v`,
  `mvp_cap_sort_a`). Nothing consumes it. Section 2.
- Measured [V] on the real block: with the sort of (A) no copy is raised
  above its container (78 keys of 78) and the sort test of the born
  fields fails on no key (fourteen with the present sort). Section 6.
- **Obstacle.** A copy declared at the sort of (A) does not satisfy
  `check_ind_sorts` of PCUIC: the capture is an argument of each
  constructor of the copy, and PCUIC has no exemption for arguments
  determined by the indices. The born block is then not a PCUIC
  inductive declaration, the born environment is not `wf`, and every
  layer between the acceptance and the model goes through `wf` of that
  environment. Three ways out, none of them additive and none of them a
  matter of one run; each changes something the rules of the run forbid
  changing without a decision. Section 5. The build stopped there.

## 1. The phenomenon

A born key is a container applied to arguments, `C@{u} a1 .. an`. An
argument `a` at parameter position `j` is *moved* when it does not mention
the target but mentions local binders of the constructor it sits in
(`mvp_bix_mvb target d a`), or when it sits at a non-uniform parameter
(`mvp_bixn_mvb`, `theories/NestedMvpBornNu.v:102`). A moved argument is
replaced in the key by a variable, and the key gets one more capture: the
moved binder built by `mvp_bixn_binders` (`NestedMvpBornNu.v`),

    nb_sort := subst_instance u dc.(decl_sort)
    nb_type := subst (rev prev) 0 (subst_instance u dc.(decl_type))

When the parameter is a type parameter `A : Type@{l}`, the moved binder is
`X : Type@{l}`, a capture of sort `l+1`. At each occurrence of the key the
binder is instantiated by a type expression over the local binders of the
constructor (in entry 26, key `All3 branch branch term (fun ...)`, the
born key of field 6 is `prod@{537,537} [Rel 0, ...]` with last capture
`Sort(Type@{537})`).

Captures are, in the generated block, indices of the copy *and* arguments
of each of its constructors:
`nested_body_indices view := nested_binders_context (nbv_captures ++ nbv_indices)`
and `nested_parameters_prepend` (`theories/NestedMutualDeclarations.v:89,120`).
PCUIC counts them as constructor arguments. The born table computes the
sort of the copy as

    nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (ind_sort@[k.1.2])

(`mvp_copy_body_bixk_n2`, `NestedMvpBornNu.v:353`; `mvp_cap_sort_u`,
`mvp_cap_sorts_okb_u`, `theories/NestedMvpBornIxW.v:36,39`; `mvp_sort_lift`,
`mvp_cap_sort`, `theories/NestedMvpCompile.v:975-984`): the container sort
when every capture sort is below it, its supremum with the capture sorts
otherwise. With a moved type argument at level `l` and a container at sort
`l` (`prod@{l,l}`, `sigT`, ...), the copy lands at `l+1`.

The copy replaces a field of the parent copy, declared at sort `l`; the
field test `mvp_born_sortb_n3u` (`theories/NestedMvpBornUp.v:116`) needs
copy sort `<=` field sort, that is `l+1 <= l`. On `PCUICTyping.typing`
(78 entries) the field test fails for that reason on 14 entries
(26 34 36 37 38 39 49 50 62-67) [V]; the copies responsible are the 17
entries with a `+1` capture sort (23 24 41 51 52 55 57 58 59 60 61 72-77).

## 2. What (A) says

Every capture is determined by the indices of the copy: capture number
`i` is argument number `i` of each constructor and index number `i` of
its conclusion. So at given indices a capture takes one value, and the
set of the elements of the copy at these indices contains that value, not
the type it ranges over. What the sort of the copy has to bound is the
universe of the *value*:

- for a capture `c : A` with `A : s`, the value is an element of `A`,
  hence in the universe of `s`: it counts at `s`, as today;
- for a capture `X : Type@{l}`, of binder sort `Type@{l+1}`, the value is
  a type of `Type@{l}`: it counts at `Type@{l}`.

So "moved type arguments do not count" is, exactly, "a capture whose type
is a sort counts one level lower". It is not "counts for nothing": the
level check that remains is `Type@{l} <=` copy sort (or `l`
propositional), and it is needed, the value is part of each element of
the fibre. For the keys of the reference block the container sort
contains `l` (`prod@{l,l} X _`), so the check holds and the copy stays at
the container sort.

The binder itself is unchanged: `nb_sort` stays `Type@{l+1}`, the arity
of the copy and the types of its constructors bind `X : Type@{l}` at that
sort, and the well-sortedness of the binder is checked as before.

Definitions (`theories/NestedMvpBornSortA.v`, Section `CapSortA`, over the
oracle):

    mvp_cap_vsort nb       := match nb_type nb with tSort s => Some s | _ => None end
    mvp_cap_asort nb       := the sort of mvp_cap_vsort nb, else nb_sort nb
    mvp_cap_sort_okb_a s nb := if mvp_cap_sort_okb_u s nb then true
                               else match mvp_cap_vsort nb with
                                    | Some s' => is_propositional s' || (s' == s) || mvp_upb s' s
                                    | None => false end
    mvp_cap_sorts_okb_a caps ui cmd := if mvp_cap_sorts_okb_u caps ui cmd then true
                               else every body of cmd, every capture: mvp_cap_sort_okb_a
    mvp_sort_lift_a caps s := supremum of s and the mvp_cap_asort of the captures (s a Type)
    mvp_cap_sort_a caps ui cmd s := if mvp_cap_sorts_okb_a caps ui cmd then s
                               else mvp_sort_lift_a caps s

Lemmas, all closed: `mvp_cap_sort_okb_a_old`, `mvp_cap_sorts_okb_a_old`
(the old test implies the new one), `mvp_cap_sort_a_old` (same sort when
the old test holds), `mvp_cap_sort_a_id`, `mvp_cap_sort_okb_a_nosort`,
`mvp_cap_sorts_okb_a_nosort`, `mvp_sort_lift_a_nosort`,
`mvp_cap_sort_a_nosort` (without a capture whose type is a sort,
everything is the old definition), `mvp_cap_sort_a_none`, and

    mvp_cap_sort_okb_a_spec φ s nb :
      is_propositional s = false -> mvp_cap_sort_okb_a s nb ->
      constructor_arg_smaller φ (nb_sort nb) s
      \/ exists s', nb_type nb = tSort s' /\ (is_propositional s' \/ leq_sort φ s' s)

(under `mvp_up_sound φ`): an accepted capture has the old PCUIC bound, or
is a sort whose level is below the copy sort. The second branch is the
hypothesis "value in the universe" of the model lemma of section 3.

Where the sort of a copy is computed and read in the born compile, that
is, what has to read `mvp_cap_sort_a` for (A) to be in place:

| place | what |
|---|---|
| `mvp_copy_body_bixk_n2`, `NestedMvpBornNu.v:353` | `nbv_sort` of the copy |
| `mvp_copy_sort_sh_n2`, `NestedMvpBornNu.v:327-334` | sort of a recursive field and of a product field of the copy (lifted with the captures of the copy) |
| `mvp_born_csort`, `NestedMvpBornSortEq.v:65` | the copy sort the field test compares (`mvp_born_sortb_n3e`, `mvp_born_upb_n3`, `mvp_born_sortb_n3u`, `mvp_born_lift`) |
| `NestedMvpBornChecksN3.v:315` | the same sort in the index check |
| `NestedMvpBornStrip.v:177-201`, `NestedMvpBornStripC.v:228-252`, `NestedMvpBornBeta2.v:219-243` | the same three places in the earlier constructions |

## 3. The model-side fact

`theories/ModelFibreSmall.v` (functor over the set theory `Z : IZFU`,
including `ModelInductive`; `Print Assumptions`: the signature of `Z`
only).

The model asks today, for a constructor telescope `T` at parameters `γ`,
`tsmall g v n T γ` (`ModelInductive.v:80`): every assumption *type* is an
element of `𝕍 n`. Then the set of all tuples is in `𝕍 n`
(`tset_in_univ`), hence the whole carrier at given parameters, hence
every fibre (`ind_sem_sorted`, `ModelSound.v:973`). For an argument
`X : Type@{l}` of a copy at level `l` this fails, the type of `X` is
`𝕍 l`.

New criterion, relative to a predicate `Φ` on tuples:

    tsmallF T γ Φ   (* each assumption ranges, on the tuples satisfying Φ, over a set of 𝕍 n *)
    tfib T γ Φ      (* the tuples of T satisfying Φ *)

    tsmall_tsmallF        : tsmall g v n T γ -> tsmallF T γ Φ
    tsmallF_forced        : decl_body d = None -> r ∈ 𝕍 n ->
                            (Φ determines the head: every tuple a :: bs of d :: T satisfying Φ has a ≡ r) ->
                            (r ∈ ⟦decl_type d⟧ -> tsmallF T (scons r γ) (fun bs => Φ (r :: bs))) ->
                            tsmallF (d :: T) γ Φ
    tsmallF_forced_prefix : the same for a prefix ds of assumptions and values rs
    tfib_in_univ          : tsmallF T γ Φ -> tfib T γ Φ ∈ 𝕍 n

    ind_sem_fibre_in_univ :
      #|pv| = ind_npars mdecl -> is_propositional (ind_sort idecl) = false ->
      (forall k cdecl, nth_error (ind_ctors idecl) k = Some cdecl ->
         tsmallF g v' n (ctel cdecl) (penv g v' mdecl pv)
           (fun bs => cindices g v' mdecl cdecl pv bs ≡ iv)) ->
      ind_sem g mdecl idecl u v (pv ++ iv) ∈ 𝕍 n

    ind_sem_forced_in_univ :   (* the shape of a copy *)
      ... -> (forall r, In r rs -> r ∈ 𝕍 n) ->
      (every constructor starts with #|rs| assumptions) ->
      (every tuple of a constructor whose indices are iv starts with rs) ->
      (the remaining arguments are tsmall at level n, once the prefix is rs) ->
      ind_sem g mdecl idecl u v (pv ++ iv) ∈ 𝕍 n

(`v' := subst_instance_valuation u v`.) `ind_sem_forced_in_univ` is the
statement "the fibre of the copy lives at the sort of the container":
`rs` are the values of the captures, read off the indices `iv`; the
remaining arguments are those of the container's constructor, small at the
level `n` of the container; nothing is asked of the types of the
captures, only that their values are in `𝕍 n`, which is what the second
branch of `mvp_cap_sort_okb_a_spec` provides for a capture `X : Type@{l}`
(an element of `⟦Type@{l}⟧ = 𝕍 l ⊂ 𝕍 n`) and what the old bound provides
for the others.

The principle is the one known as forced arguments, or large indices: it
holds in a set model, and it is not derivable from the PCUIC rule.

What these lemmas do not do: they take the interpretation `g` of the
block as given. For a recursive block the interpretation is built first,
and that construction also asks the carrier at given parameters to be
small. Section 4.

## 4. What the model needs for (A)

The places where the model consumes "argument sort `<=` inductive sort":

1. `block_ok_of` (`theories/ModelGenericBlocks.v:1666`, twin
   `theories/ModelBlocks.v:121`) builds `block_ok` from PCUIC
   `on_inductive`. The bound is read from `ind_sorts` in `ro_hq`
   (`ModelGenericBlocks.v:1265-1281`: every element of the interpretation
   of a constructor argument sort is in the universe of the body) and
   turned into `tsmall` through `sorts_ctx_tall`/`sorts_ctx_tallD`
   (`ModelGlobal.v:471`, `ModelRelBlock.v:489-531`; uses at
   `ModelGenericBlocks.v:1440-1453`, `:1561-1566`, `:1989-2000`,
   `ModelRelBlock.v:1172`, `:2384-2414`, `ModelBlocks.v:460`).
2. The field `bo_small` of `block_ok` (`ModelGenericBlocks.v:108`,
   `ModelGlobal.v:678`) and the field `rm_small` of `realized_env_model`
   (`ModelRealizedEnvironment.v:67`): `tsmall` of each constructor
   telescope at the level of the body. Consumers of `rm_small`:
   `ModelGenericBlocks.v:660,1075`, `ModelGenericBlockRealization.v:308`,
   `ModelNestedNewInd.v:810`, `ModelNestedEnvCons.v:273`,
   `ModelNestedZetaBlock.v:787`, `ModelNestedTauNewInd.v:511`,
   `ModelNestedTauNewIndG.v:514`, `ModelNestedNormBlock.v:560`,
   `ModelRealizedEnvironment.v:220`, `NestedMvpMutualizeKKModel.v:117,212`.
3. Soundness of the typing rule of an inductive type: `ind_sem_sorted`
   (`ModelSound.v:973-999`), from the section hypothesis `hsmall`
   (`:926-933`). This is the place `ind_sem_fibre_in_univ` replaces.
4. The construction of the interpretation of a block as a set of trees:
   hypotheses `hsmall` (`ModelW.v:135`), `hsmalld` (`:431`), `hNR`
   (node shapes in `𝕍 n`), `ModelNestedGuardedW.v:31,321`,
   `ModelNestedSignature.v:54`. With an argument `X : Type@{l}` in the
   node shape, the set of all trees of the copy, over all values of `X`,
   is in `𝕍 (l+1)` and not in `𝕍 l`; the construction has to be done at
   the larger universe and the fibre shown small afterwards, by an
   induction on trees that follows the index (the recursive occurrences
   of a copy inside the block are at other values of the captures, so
   the fibres cannot be built one index at a time).

Items 2 and 3 are a change of criterion (`tsmall` to `tsmallF` at the
index equation) with `tsmall_tsmallF` for every block that exists today.
Item 4 is new mathematics in the core of the generic block model. Item 1
needs a source for the relaxed bound, which PCUIC `on_inductive` does not
give: section 5.

`copy = container` is not touched by any of this: it compares the fibre
of the copy at captures and indices with the fibre of the container at
the key arguments, and under (A) the two are at the same universe, which
is the point of the option.

## 5. The typing of the born environment: the obstacle

PCUIC (`common/theories/EnvironmentTyping.v:2169-2252`):

    constructor_arg_smaller φ argsort ind_sort :=
      Sort.is_propositional argsort \/ leq_sort φ argsort ind_sort
    check_constructors_smaller, check_ind_sorts
    Record on_ind_body := { ...; ind_sorts : check_ind_sorts ...; ... }

`on_cargs : sorts_local_ctx` ties the argument sorts to `cstr_args`, every
argument is counted, parameters are not. There is no exemption for
arguments determined by indices (`constructor_indices_cover`,
`pcuic/theories/PCUICIndexedSingleton.v` exist for the elimination of
propositions only). With the copy at the sort of (A) and a capture
`X : Type@{l}` among the arguments of its constructors, `check_ind_sorts`
of the copy needs `l+1 <= l`. `check_univs := false` is not a way round:
the model is fixed at `prop_checker_flags`, and the derivations inside
the block have to be universe-correct to be interpreted.

So under (A), with the block shape of today, the born block `(tg, mt)` is
not a PCUIC inductive declaration. What goes through its PCUIC
well-formedness:

- `mvp_born_copy_body_check` (`theories/NestedMvpBornBody.v:217`) builds
  `check_ind_sorts` of the copy from that of the container
  (`mvp_check_ind_sorts_inst`, `_gen`, `:276-296`;
  `mvp_copy_universes_smaller_sh` `:58`, `_id_sh` `:94`;
  `mvp_cap_sort_okb_u_smaller`, `NestedMvpBornIxW.v:59`;
  `mvp_cap_sort_okb_smaller`, `NestedMvpTarget.v:8384`);
- `nbc_sorts : check_ind_sorts ..` is a field of the record behind
  `nested_body_check` (`theories/NestedMutualChecking.v:110`);
- `mvp_born_bodies_check` (`NestedMvpBornBody.v:416`),
  `mvp_born_target_environment` (`:443`);
- `nested_target_step_born_env` (`theories/ModelNestedBornStep.v:17`),
  which concludes `wf (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro)`
  and `on_inductive (lift_typing typing) (Σ0, ind_universes md) tg mt`;
- `mvp_kkb_step` (`theories/ModelNestedKKBorn.v:84-109`), which feeds
  that `on_inductive` to `G.realized_cons_block`
  (`ModelGenericBlocks.v:2184`) and returns `wf` of the extended
  environment;
- `mvp_kkb_top_wf` (`ModelNestedKKBorn.v:57-75`) and `mvp_kkb_env_model`
  (`:121`), which conclude `wf (positivity_criterion := mvp_true_pc) Σ″`
  for `Σ″ = (kn, md') :: (tg, mt) :: ..`: the born block is a declaration
  of the transformed environment, and the next declarations of the fold
  are checked over it with the PCUIC metatheory (`weakening_on_global_decl`,
  and every `{wfΣ : wf Σt}` of the `NestedMvpBorn*.v` files when a later
  nested declaration is compiled over that environment).

All these conclusions are false for a block with a copy at the sort of
(A). They are not consequences to re-prove, they are the form of the
link between the acceptance and the model. Three ways to realise (A):

**A-par: moved type binders become parameters of the block.** PCUIC does
not count parameters, accepts non-uniform ones, and the generic block
model already treats a block at given parameters (non-uniform ones
through paths of small choices, `ModelRelBlock.v:1275`: "the parameters
themselves need not be small, the paths are"; whether `rel_block`
accepts the resulting block was not checked). No change in PCUIC, none
expected in the core of the model, the born environment stays `wf`. But the parameter
context of a block is shared by all its bodies (`ind_params`; the block
is `nested_declaration_block target univs (mvp_params md) originals cps`):
the moved type binders of all the keys become parameters of the
originals too. That changes the arity of the target in the born
environment, every reference to a body of the block (dummy arguments at
the binders of the other keys), the conclusion of every constructor, the
translation of the source declaration into the block, and the link back
needs a new fact (the target does not depend on the added parameters).
Every statement of `NestedMvpBorn*.v` is about the present shape. This
is the wording of the run 118 handoff ("non-uniform parameters"), and it
is a redesign of the born compile.

**A-pcuic: PCUIC accepts forced arguments.** `constructor_arg_smaller`
(or `check_ind_sorts`) is relaxed in `common/theories/EnvironmentTyping.v`
for an argument that is an index at the conclusion, counted at the sort
of its value. The born environment is `wf` again and the syntactic chain
above is kept, with `mvp_cap_sort_a` in the places of section 2. But the
change is outside `setmodel/`, it changes the typing judgment the public
theorems are about (more source environments are well formed, so the
consistency theorems become stronger and the model has to interpret
those too), and it needs all of section 4, item 4 included, for every
block, not only the born ones.

**A-sem: a relaxed well-formedness inside `setmodel/`.** The born
environment is declared well formed for a notion that drops
`check_ind_sorts` on forced arguments. PCUIC `wf` is a fixed notion and
the metatheory used over the born environment is PCUIC's; this needs a
copy of what is used of it, or the proof that it does not depend on
`ind_sorts` (in `pcuic/theories` the field is read in
`PCUICIrrelevantFields.v`, `PCUICTelescopeType.v`,
`Conversion/PCUICNormalComparisonInduction.v`, and transported by the
weakening and universe-substitution lemmas). It needs section 4 as well,
and new statements in place of `nested_target_step_born_env`,
`mvp_kkb_step`, `mvp_kkb_top_wf`, `mvp_kkb_env_model`.

Each of the three changes one of: the shape of the block and the link
back to Σ (A-par), PCUIC and the public statements (A-pcuic), the
conclusions of the step theorems and the core of the model (A-sem). None
is additive in the sense of the run (an old arm answered first, the new
one after), and none was anticipated by the decision as it reached this
run. Run 119 therefore built the two layers that every realisation
except A-par uses unchanged (the sort of section 2, the model lemma of
section 3), and stopped.

## 6. Measurements [V]

Three Rocq probes on the real block (`PCUICTyping.typing`, 78 keys,
`prop_checker_flags`), outputs in `design/upb-recorder/r119/`. They do
not measure an acceptance with (A) in place, since (A) is not in the
acceptance (section 5). They measure the committed definitions of
section 2: `mvp_cap_sorts_okb_a` on the captures of every key, and the
sort test of a born field (`mvp_born_sortb_n3u`: the sort of the copy
equal to, or raised by the oracle to, the sort of the field) where
scratch copies of `mvp_born_csort` and of `mvp_born_fsort` read
`mvp_cap_sort_a` in the place of `mvp_cap_sort_u`
(`p21_tail.v`, `p22_tail.v`). The control is the same test with
`mvp_cap_sort_u`.

| | table | `okb_u` true | `okb_a` true | field sort test fails, `_u` (control) | field sort test fails, `_a` |
|---|---|---|---|---|---|
| P21, P22 | 377 pairs | 59 | 64 | 26 34 36 37 38 39 49 50 62-67 | 34 36 37 38 62-67 |
| **P23** (final) | 395 pairs | 61 | **78** | 26 34 36 37 38 39 49 50 62-67 | **none** |

- The control gives the fourteen entries of the acceptance probe P20
  (`allb`, without 15 and 18, which fail for another reason).
- The value test asks pairs that were never asked: the born compile of
  the probes runs under the oracle that answers false, and under
  `mvp_cap_sort_okb_u` the first refused capture ends the test. P21
  listed 18 such pairs (for the keys 58-61 and 72-77 one pair each, of
  the form `{x} <= {y, x}`: the sort of the moved type against the sort
  of the container). Round a5 certified the 18 true
  (`cert/new_a5.txt`, `cert/r_a5.txt`; table `cert/cert_a5.txt`,
  395 pairs). None of them is asked by the acceptance probe P20, whose
  numbers stand.
- Under the 395 table, `mvp_cap_sorts_okb_u` is false on 17 keys, which
  are the 17 keys with a sort-typed capture (23 24 41 51 52 55 57 58 59
  60 61 72-77), and `mvp_cap_sorts_okb_a` is true on the 78 keys: with
  (A) no copy of the real block is raised above its container.
- With the sort of (A) the field sort test fails on no key. The
  acceptance `mvp_born_okb_gul9` stays false whatever is done here
  (entries 11 15 18, other root causes).
- Times: P21 1079 s, P22 1094 s, P23 1104 s, 2.2 GB each; round a5
  424 s.

## 7. Statements that change, by realisation

| | A-par | A-pcuic | A-sem |
|---|---|---|---|
| PCUIC (`EnvironmentTyping.v`) | no | `constructor_arg_smaller` / `check_ind_sorts` | no |
| public theorems of `NestedEnvConsistency.v` | no | same text, stronger (weaker `wf_ext`) | no |
| `block_ok.bo_small`, `rm_small`, `ind_sem_sorted` | no | fibre-wise | fibre-wise |
| construction of the block interpretation (`ModelW.v`, `ModelRelBlock.v`) | no | fibre-wise smallness after a construction one universe up | same |
| `block_ok_of` | no | relaxed bound in `ro_hq` | from the relaxed notion |
| block shape (`nested_declaration_block`, `mvp_params md`, references, constructor conclusions) | yes | no | no |
| table construction (`mvp_bixn_*`, `mvp_bixk_at_n2`, `mvp_copy_body_bixk_n2`) | yes (moved type binders leave the captures) | sort only (section 2) | sort only |
| `nested_body_check`, `mvp_born_copy_body_check`, `mvp_born_bodies_check`, `mvp_born_target_environment` | restated for the new shape | kept, with the relaxed `check_ind_sorts` | new statements without `check_ind_sorts` |
| `nested_target_step_born_env`, `mvp_kkb_step`, `mvp_kkb_top_wf`, `mvp_kkb_env_model` | restated for the new shape | kept | new statements, no `wf Σ″` |
| `copy = container` | restated (the parameters) | kept | kept |
| link back to Σ | new (independence of the added parameters) | kept | kept |
| layers of run 119 (`NestedMvpBornSortA.v`, `ModelFibreSmall.v`) | not used | used | used |

## 8. Option B, for the record

Do not move an argument at a parameter whose type is a sort; its local
variables become ordinary captures. Measured in the recorder
(`design/upb-recorder/r119/diag20.v`, previous revision of this
document): 74 entries in place of 78, 341 captures in place of 400, no
capture sort with `+1`, no failing field test; the index conversion, the
constructor lead and the β key check were not measured under B. B changes
the table construction and nothing else: the born environment stays a
PCUIC environment, no statement of sections 4, 5 or 7 moves. It is the
only one of the four that is additive.

## 9. Decision needed

Which realisation of (A): A-par, A-pcuic or A-sem; or B. The layers
built in run 119 serve A-pcuic and A-sem. For the acceptance of the
reference block alone, B and A-par need no change in the model.

## 10. Option B, built (run 120, decision D119-5)

Decision D119-5: B. The layers of (A) from run 119
(`NestedMvpBornSortA.v`, `ModelFibreSmall.v`) stay in the tree, unused;
no realisation of (A) is built.

### 10.1 What is built

B is a mode of the key of the born table, not a second table
construction.

- `NestedMvpBornBeta2.v`: the second field table `mvp_ftab2` carries a
  mode flag `mvp_ftk : bool`, off by default.
- `NestedMvpBornNu.v`: the run 107 key is renamed `mvp_bixn_key0`;
  `mvp_bixn_tyv pars j` says that parameter `j` of the container has a
  sort as declared type; `mvp_bixn_mvb_b` is the movable test of B;
  `mvp_bixn_kept_b`, `mvp_bixn_mvs_b`, `mvp_bixn_args_b`,
  `mvp_bixn_binders_b`, `mvp_bixn_key_b` are the key over that test;
  `mvp_bixn_key := if mvp_ftk then mvp_bixn_key_b else mvp_bixn_key0`,
  with `mvp_bixn_key_off` (flag off: the run 107 key, by computation) and
  `mvp_bixn_mvb_b_le` (B moves no more than the run 107 rule).
- `NestedMvpNormGen2.v`: `mvp_ft2_of_list_k kb l`.
- `NestedMvpBornKb.v` (new): `mvp_ft2_setk`, the generators in mode `kb`
  (`mvp_ngen_copy_ft_wln_ks_k`, `mvp_ngen_copy_ft2n_ks_k`,
  `mvp_ft2f4_rounds_k`, `mvp_ngen_copy_ft2nfr4_ks_k`), their `_off`
  lemmas, and the table `mvp_bshare_bixk_n3_k`.

Every check and every soundness theorem downstream of the key is stated
for an arbitrary `ft2`. The acceptance under B is therefore the same
definition (`mvp_born_okb_gul9`, and `mvp_born_okb_gul10` of
`NestedMvpBornL10.v`) at a table with `mvp_ftk = true`, and its consumers
(`born_ctor_*_lv9`, `born_ctor_*_lv10`) apply unchanged: no proof
downstream of the key was edited. `NestedMvpTarget.v`,
`ModelNestedEnv.v`, `ModelNestedEnvTests.v` and
`NestedEnvConsistency.v` do not depend on the two edited key files: the
live gate is the same computation.

### 10.2 The rule: hybrid, not pure B

Pure B (an argument at a sort-typed parameter is never moved) loses an
input that the moving rule accepts. Test WB (scratch, the wrappers of
the run 56/57/84 test environments): a field `P2 (Dq n m) Tree` where
the local `m : Pair2 nat n` has a type that depends on the local `n`.
Under pure B `m` must be captured, `mvp_born_capty` gives `None` for a
capture whose type mentions another local, and the field is not born.
Under the moving rule the whole argument is replaced by one moved
`Type` binder and the field is born.

The rule built is therefore the hybrid (`mvp_bixn_mvb_b`): at a
sort-typed parameter a varying argument is KEPT when all its local
variables are capturable (`cty i = Some _`) and MOVED, as before, when
one is not. Measured on the test environments 0-8 (the born test
environments of runs 56, 57, 84) and on the wrappers WA-WD: the tables
of both modes are identical on 0-8; under the hybrid WA captures
`n : nat` in place of a `Type` binder, WB is born as under the moving
rule, WC has 3 entries and WD 4, as before. No positive test is lost.
The files `ModelNestedBorn*Tests.v` do not use the `_n2`/`_n3`
construction and are not concerned.

### 10.3 Termination and growth

- The table construction (`mvp_bixk_iter_n3`) is a structural recursion
  on a copy of the environment, whatever the movable test: no fuel, and
  nothing in it depends on the mode. A table that is not closed within
  that bound is refused by `mvp_bixk_closedb_n2`, in both modes. The
  acceptance stays a total boolean.
- What can grow under B: a kept argument is part of the key, so an
  argument that varies along the recursion of the container gives one
  key per shape where the moving rule gives one key in all. On the tests
  the number of keys is the same in both modes (WC: two `P2` keys under
  each rule, WD: two). The number of keys is bounded by the closure test
  above; an input whose kept arguments do not stabilise within the bound
  is refused, where the moving rule accepted it. No such input is among
  the tests or on the reference block.
- What pure B would refuse and the hybrid does not: a target-free
  argument at a sort-typed uniform parameter that mentions a local whose
  type depends on another local (WB). The hybrid moves exactly there, and
  for such a field the copy sort is again one universe up (section 1):
  the phenomenon of this document is removed where the captures exist,
  not everywhere.

### 10.4 Measurement on the reference block (recorder, untrusted)

Recorder of run 120 (`design/upb-recorder/r120/`), universe table
certified to a fixed point in both modes: 383 certified true pairs (the
377 of run 119 and 6 new ones asked under the hybrid), 79 certified
false pairs, no new pair in a second round of either mode.

The hybrid table has 78 entries, as the moving one, and the same
numbering: 59 entries have the same key and the same record at the same
index; the 19 entries 23 24 25 41 51 52 55-61 72-77 have, at the same
index, the key in which the moved type binder is replaced by the kept
argument (one capture fewer in most; 25 and 56 keep their count). 400
captures become 383. No capture sort with `+1` is left, and the copy
sort equals the body sort on all 78 entries (moving: it differs on 41 51
52 55 57-61 72-77).

| conjunct | moving, gul9 | moving, gul10 | hybrid B, gul9 | hybrid B, gul10 |
|---|---|---|---|---|
| closure, ctors red, cons, copies_valid, recb, origs, args | pass | pass | pass | pass |
| allb | 15 18 26 34 36-39 49 50 62-67 | 26 34 36-39 49 50 62-67 | 15 18 | none |
| capb (first failing sub-check: lead) | 11 15 18 | 11 15 18 | 11 15 18 | 11 15 18 |
| ctors lead | 15 18 | 15 18 | 15 18 | 15 18 |
| key check, alternatives in `msh_mt` | 1 3 11 13 15 18 | same | 1 3 11 13 15 18 | same |
| key check, alternatives in `bsh_mt` | 11 15 18 | same | 11 15 18 | same |

The sort failures of allb (the D118-1 keys 26 34 36-39 49 50 62-67) are
gone under B; the index conversion failures of 15 and 18 are gone under
the extended raise check of `NestedMvpConvRup2.v` (gul10), in both
modes. What is left is independent of the copy sort: entry 11 (the
lowering of the tail of a `cons` index fails on a delta-unfolded
argument, handoff run 120 section 2), entries 15 and 18 (projections,
solved later in the run by the projection annotation; `conv_iota_irrel`;
β fields after a born field), and the key check read at `msh_mt` (solved
by reading it at the born block, `mvp_born_okb_gul11`).

### 10.5 Cost

Isolated compile times of the 43 files downstream of
`NestedMvpBornBeta2.v`, before and after: no file above +3% (largest:
`NestedMvpSrcArity` +2.3%), total 173.5 s to 168.8 s. `Print
Assumptions` of the public theorems: identical. No public statement, no
model statement, copy = container and the planned link back to Σ are
untouched.

### 10.6 Rocq probe

P24 (`design/upb-recorder/r120/P24.out`, 6258 s, 6.3 GB), the acceptance
evaluated by `vm_compute` on the table in mode kb under the 383 certified
pairs, after the projection annotation, confirms every list of the
hybrid columns above: 78 entries; closure, ctors red, cons,
copies_valid, recb, origs, args pass; allb fails on 15 18 with the gul9
oracle and on no entry with the gul10 oracle; capb fails on 11 15 18,
ctors lead on 15 18; the key check fails on 1 3 11 13 15 18 read at
`msh_mt` and on 11 15 18 read at the born block. `mvp_born_okb_gul9`,
`gul10`, `gul10b` and `gul11` are false on entries 11 15 18 only.
