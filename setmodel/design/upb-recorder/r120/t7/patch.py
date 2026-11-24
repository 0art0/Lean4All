import sys
W='/home/rocq4lean/wt-setmodel-m6/'
S=sys.argv[1]
def patch(src, dst, reps):
    t=open(W+src).read()
    for a,b in reps:
        assert t.count(a)==1, (src, a[:60], t.count(a))
        t=t.replace(a,b)
    open(dst,'w').write(t)
# ---- data file
patch('safechecker/theories/nested-checker/PCUICNativeTypingData.v', S+'/nc/PCUICNativeTypingData.v', [
("""Definition annotate_body kn ninds npars u (b : NT.Env.one_inductive_body) : NEP.one_inductive_body :=
""",
"""(** The projections of a primitive record are translated like its
    constructor arguments.  Template Rocq stores no sort for a projection:
    [proj_sort] is the placeholder, filled in by the re-annotation pass of
    the set model (the sort of the constructor argument). *)
Definition annotate_projection (p : NT.Env.projection_body) : NEP.projection_body :=
 {| NEP.proj_name := p.(NT.Env.proj_name); NEP.proj_relevance := p.(NT.Env.proj_relevance);
    NEP.proj_type := annotate p.(NT.Env.proj_type); NEP.proj_sort := witness_sort |}.
Definition annotate_body kn ninds npars u (b : NT.Env.one_inductive_body) : NEP.one_inductive_body :=
"""),
("    NEP.ind_projs := []; NEP.ind_relevance := b.(NT.Env.ind_relevance) |}.",
 "    NEP.ind_projs := map annotate_projection b.(NT.Env.ind_projs); NEP.ind_relevance := b.(NT.Env.ind_relevance) |}."),
])
# ---- erasure
patch('setmodel/theories/NestedMvpElabEta.v', S+'/sm/NestedMvpElabEta.v', [
("""    tCase ci p (mvp_pin_erase c) (map (fun br => {| bcontext := br.(bcontext); bbody := mvp_pin_erase br.(bbody) |}) brs)
  | t => t
  end.
""",
"""    tCase ci p (mvp_pin_erase c) (map (fun br => {| bcontext := br.(bcontext); bbody := mvp_pin_erase br.(bbody) |}) brs)
  (* run 120 (D119-1): the instance, the parameters and the sort of a
     projection are annotation slots *)
  | tProj p _ _ _ c => tProj p [] [] ae_sort (mvp_pin_erase c)
  | t => t
  end.
"""),
])
# ---- elaborator
patch('setmodel/theories/NestedMvpElab.v', S+'/sm/NestedMvpElab.v', [
("""Definition mvp_pin_body (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := map mvp_pin_decl b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := mvp_pin_erase b.(ind_type); ind_type_sort := ae_sort;
     ind_kelim := b.(ind_kelim); ind_ctors := map mvp_pin_ctor b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.
""",
"""(** Run 120 (D119-1): the type and the sort of a projection are derived
    from the constructor argument it names ([on_proj]); the pin keeps its
    name and its relevance. *)
Definition mvp_pin_proj (p : projection_body) : projection_body :=
  {| proj_name := p.(proj_name); proj_relevance := p.(proj_relevance);
     proj_type := mvp_pin_dummy; proj_sort := ae_sort |}.

Definition mvp_pin_body (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := map mvp_pin_decl b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := mvp_pin_erase b.(ind_type); ind_type_sort := ae_sort;
     ind_kelim := b.(ind_kelim); ind_ctors := map mvp_pin_ctor b.(ind_ctors);
     ind_projs := map mvp_pin_proj b.(ind_projs); ind_relevance := b.(ind_relevance) |}.
"""),
("""(** [mvp_elab_tm Γ t] is the elaborated term and its type, when one is
    computed.  Structural recursion, no fuel. *)
""",
"""(** Run 120 (D119-1): the annotation slots of a projection, read on the
    type of its scrutinee: the instance and the parameters of the record
    type, the sort of the field ([proj_sort] at that instance), and the type
    of the projection as [type_Proj] gives it. *)
Definition mvp_elab_proj (p : projection) (c : term) (T : option term)
  : option (((Instance.t × list term) × Sort.t) × term) :=
  match T with
  | Some (tInd ind u args) =>
    if ind == p.(proj_ind) then
      match lk ind.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
        | Some idecl =>
          option_map (fun pdecl => (u, args, subst_instance_sort u pdecl.(proj_sort),
                                    subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type))))
            (nth_error idecl.(ind_projs) p.(proj_arg))
        | None => None
        end
      | _ => None
      end
    else None
  | _ => None
  end.

(** [mvp_elab_tm Γ t] is the elaborated term and its type, when one is
    computed.  Structural recursion, no fuel. *)
"""),
("""     None)
  | t => (t, mvp_type_of lk Γ t)
  end.
""",
"""     None)
  (* run 120 (D119-1): the scrutinee of a projection is entered; when its
     type is a record type with that projection, the slots are written and
     the type of the projection is known. *)
  | tProj p u args s c =>
    let rc := mvp_elab_tm Γ c in
    match mvp_elab_proj p rc.1 rc.2 with
    | Some (u', args', s', T) => (tProj p u' args' s' rc.1, Some T)
    | None => (tProj p u args s rc.1, None)
    end
  | t => (t, mvp_type_of lk Γ t)
  end.
"""),
("""End Elab.
""",
"""End Elab.

(** Run 120 (D119-1): the projections of a record body, rebuilt from the
    (elaborated) arguments of its constructor by the formula of [on_proj]:
    the sort is the sort of the argument, the type is the type of the
    argument with the earlier arguments replaced by annotated projections of
    the record value.  A body without projections is returned as it is. *)
Definition mvp_elab_projs (ind : inductive) (md : mutual_inductive_body) (pars : context)
  (b : one_inductive_body) : list projection_body :=
  match b.(ind_ctors) with
  | [c] =>
    let Γ := smash_context [] (c.(cstr_args) ++ pars) in
    let n := context_assumptions c.(cstr_args) in
    let u := abstract_ind_instance md in
    let params := to_extended_list_k (smash_context [] pars) 1 in
    let sorts := mapi (fun k p => match nth_error Γ (n - S k) with
                                  | Some d => d.(decl_sort) | None => p.(proj_sort) end) b.(ind_projs) in
    mapi (fun k p =>
      match nth_error Γ (n - S k) with
      | Some d => {| proj_name := p.(proj_name); proj_relevance := p.(proj_relevance);
                     proj_type := subst (projs ind md.(ind_npars) u params sorts k) 0 (lift 1 k d.(decl_type));
                     proj_sort := d.(decl_sort) |}
      | None => p
      end) b.(ind_projs)
  | _ => b.(ind_projs)
  end.

Definition mvp_elab_pbody (kn : kername) (md : mutual_inductive_body) (pars : context)
  (i : nat) (b : one_inductive_body) : one_inductive_body :=
  match b.(ind_projs) with
  | [] => b
  | _ =>
    {| ind_name := b.(ind_name); ind_indices := b.(ind_indices);
       ind_sort := b.(ind_sort); ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort);
       ind_kelim := b.(ind_kelim); ind_ctors := b.(ind_ctors);
       ind_projs := mvp_elab_projs {| inductive_mind := kn; inductive_ind := i |} md pars b;
       ind_relevance := b.(ind_relevance) |}
  end.
"""),
("""     ind_params := pars; ind_bodies := map (mvp_elab_ctors lk' pars) ar;
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

(** The type of a constant is elaborated; its body is left alone (the checks""",
"""     ind_params := pars; ind_bodies := mapi (mvp_elab_pbody kn md pars) (map (mvp_elab_ctors lk' pars) ar);
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

(** The type of a constant is elaborated; its body is left alone (the checks"""),
("""    rewrite IH. f_equal. cbn. now rewrite (snd hbr).
Qed.
""",
"""    rewrite IH. f_equal. cbn. now rewrite (snd hbr).
  - destruct mvp_elab_proj as [[[[u' args'] s'] T]|]; cbn;
      match goal with H : forall _, mvp_pin_erase _ = _ |- _ => now rewrite H end.
Qed.
"""),
("""Lemma mvp_elab_block_pin lk kn md : mvp_pin_block (mvp_elab_block lk kn md) = mvp_pin_block md.
Proof.
  rewrite /mvp_pin_block /mvp_elab_block /=. rewrite mvp_elab_ctx_pin. f_equal.
  rewrite !map_map. apply map_ext. intros b.
""",
"""Lemma mvp_map_mapi_fix {A B} (f : A -> B) (g : nat -> A -> A) l :
  (forall k x, f (g k x) = f x) -> map f (mapi g l) = map f l.
Proof.
  intros h. rewrite /mapi. generalize 0. induction l as [|a l IH]; intros n; cbn; [reflexivity|].
  now rewrite h IH.
Qed.

Lemma mvp_elab_projs_pin ind md pars b :
  map mvp_pin_proj (mvp_elab_projs ind md pars b) = map mvp_pin_proj b.(ind_projs).
Proof.
  rewrite /mvp_elab_projs. destruct (ind_ctors b) as [|c [|c' cs]]; try reflexivity.
  apply mvp_map_mapi_fix. intros k x. now destruct nth_error.
Qed.

Lemma mvp_elab_pbody_pin kn md pars i b : mvp_pin_body (mvp_elab_pbody kn md pars i b) = mvp_pin_body b.
Proof.
  rewrite /mvp_elab_pbody. destruct (ind_projs b) as [|p ps] eqn:e; [reflexivity|].
  rewrite /mvp_pin_body /=. now rewrite mvp_elab_projs_pin e.
Qed.

Lemma mvp_elab_block_pin lk kn md : mvp_pin_block (mvp_elab_block lk kn md) = mvp_pin_block md.
Proof.
  rewrite /mvp_pin_block /mvp_elab_block /=. rewrite mvp_elab_ctx_pin. f_equal.
  rewrite (mvp_map_mapi_fix _ _ _ (mvp_elab_pbody_pin kn md _)).
  rewrite !map_map. apply map_ext. intros b.
"""),
])
