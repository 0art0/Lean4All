(* Distributed under the terms of the MIT license. *)
(** * Run 51: a lambda at a lifted domain over a lifted reference to an indexed copy

    The key-argument class of route E, first stage (the shape of the
    argument of [All] in the [on_obligation] premise of [type_Fix]): the
    family argument of a container whose family parameter is
    [P : Up A0 -> Type_b'], written in the source as a lambda.  The
    elaborator gives it literally the parameter type,

      [fun x : Up A0 => tUp b b' X]      (codomain annotation [tSort b'])

    and its compiled form is a lambda over a lift chain over a reference
    to a copy, [fun x : Up A0 => tUp c b' (I_j params captures x)].

    This is the run 48 class [mvp_lamupc_arg_mb] (NestedMvpTarget.v) with
    two differences, both on the lambda domain [A]:

    - (a) the domain is accepted by [mvp_dom_wb] (run 43): the previous
      test (universe-free and [mvp_check] at the empty instance) or, with
      a level set, closed, within the level set up to lifts
      ([mvp_levels_wb]) and inferred at sort [sA] by the conversion-aware
      inference at the copy-side oracle;
    - (b) a capture of the copy that is the lambda variable is accepted
      when its binder type is syntactically [A] ([mvp_lxcap_typeb]); the
      previous test also asked [A] to be in the lift-free fragment
      [mvp_wfct].  The fact the model needs (the domain is closed and
      free of the target, [tau_free]) follows from [mvp_dom_wb].

    The class contains the run 48 one ([mvp_lamupx_of_lamupc]).

    STATUS (run 51): reader, inversion and containment only.
    NestedMvpCtorTyping.v types the class ([copy_arg_tgt_lamupx]) and
    ModelNestedTauSource.v gives its semantic form
    ([tau_lamn_of_lamupx]).  Nothing on the gate path reads the class: the
    dispatcher [mvp_arg_capb] is unchanged.  The definitions read no
    switch other than [mvp_cx] (as [mvp_lccap_typeb] does). *)
From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpInferX.
From MetaRocq.SetModel Require Import NestedMvpTarget.

Set Default Goal Selector "!".

(** Run 55: the content of this file moved to NestedMvpTarget.v (section
    CopyChecks, before [mvp_arg_capb]); the file is kept for its importers. *)
