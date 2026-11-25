(** * Run 126: the born-field check over a whole emitted table

    [mvp_born_tyck_allb] runs the evaluable born-field check
    [mvp_born_tyck_c] (NestedMvpBornFieldCkC.v) on every constructor of
    every key of a born table, with the shared data of the table computed
    once: the emitted block [bsh_mt], its number of originals, the
    declarations of the target environment, their lookup and the
    conversion oracle [mvp_copy_dv10]; the universe test reads a level set
    [L] (the table levels in the final statement).  The
    view of the copy fields is the one of the emitted constructor: the
    shared view for an old key, the table view for a new key.
    [mvp_born_tyck_allb_at] reads it at one constructor. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpCtorTyping NestedMvpShare
  NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornChecksN3
  NestedMvpBornL11 NestedMvpBornFieldCk NestedMvpBornFieldCkC.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section TyckAll.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (D : global_declarations) (target : kername) (md : mutual_inductive_body).

(** The view of the copy fields of key [k] in the emitted block. *)
Definition mvp_born_tyck_vc (b : mvp_bshared) (k : mvp_key) : nested_field_view -> nested_field_view :=
  if existsb (fun k0 => k == k0) b.(bsh_sh).(msh_keys) then mvp_view_c_sh D md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys)
  else mvp_view_ccK D md (mvp_bkeys b.(bsh_T)).

Definition mvp_born_tyck_kb (b : mvp_bshared) (mt : mutual_inductive_body) (o : nat) (L : LevelSet.t)
  (lk : kername -> option global_decl) (cv : context -> Sort.t -> term -> term -> bool) (k : mvp_key) : bool :=
  let T := b.(bsh_T) in
  match mvp_container D k with
  | Some cmd => let kc := mvp_bcaps T k in let vc := mvp_born_tyck_vc b k in
    let base := mvp_base_in D (mvp_bkeys T) k in
    forallb (fun bc => forallb (fun c => let Tc := List.rev c.(cstr_args) in
      mvp_born_tyck_c target md k cmd kc mvp_cap_sort_okb_u base vc (mvp_red_sw_b2 D target sb) (mvp_src_sw_b2 D target sb)
        lk cv mt o L (mvp_born_fb_n3 sb D target md T k.1.1 cmd k kc Tc) Tc) bc.(ind_ctors)) cmd.(ind_bodies)
  | None => true
  end.

(** The declarations of the target environment of a block [mt]. *)
Definition mvp_tdecls (mt : mutual_inductive_body) : global_declarations :=
  (target, InductiveDecl (arities_decl mt)) :: D.

Definition mvp_born_tyck_allb (L : LevelSet.t) (b : mvp_bshared) : bool :=
  let mt := b.(bsh_mt) in
  let o := #|b.(bsh_sh).(msh_origs)| in
  let Dt := mvp_tdecls mt in
  forallb (mvp_born_tyck_kb b mt o L (lookup_global Dt) (mvp_copy_dv10 Dt)) (mvp_bkeys b.(bsh_T)).

Lemma mvp_born_tyck_allb_at L b k cmd bc c :
  mvp_born_tyck_allb L b -> In k (mvp_bkeys b.(bsh_T)) -> mvp_container D k = Some cmd ->
  In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  let Dt := mvp_tdecls b.(bsh_mt) in
  mvp_born_tyck_c target md k cmd (mvp_bcaps b.(bsh_T) k) mvp_cap_sort_okb_u (mvp_base_in D (mvp_bkeys b.(bsh_T)) k)
    (mvp_born_tyck_vc b k) (mvp_red_sw_b2 D target sb) (mvp_src_sw_b2 D target sb)
    (lookup_global Dt) (mvp_copy_dv10 Dt) b.(bsh_mt) #|b.(bsh_sh).(msh_origs)| L
    (mvp_born_fb_n3 sb D target md b.(bsh_T) k.1.1 cmd k (mvp_bcaps b.(bsh_T) k) (List.rev c.(cstr_args)))
    (List.rev c.(cstr_args)).
Proof.
  rw /mvp_born_tyck_allb => /forallb_forall h hk hcm hbc hc.
  move: (h k hk). rw /mvp_born_tyck_kb hcm => /forallb_forall /(_ bc hbc) /forallb_forall /(_ c hc). exact.
Qed.

End TyckAll.
