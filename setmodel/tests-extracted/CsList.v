(* Distributed under the terms of the MIT license. *)
(** * Opt-in extracted check of [cs_accept] (run 154): step 1, list the gate definitions.

    NOT part of the default build ([make check-cs-extracted]).  Instantiates the wrapper
    gate functor at an abstract [Z]/[C] (the gate does not use them) and prints, in
    dependency (postorder) order, every constant of the functor reachable from
    [mvp_env_okb_nb].  [gen.py] turns this list into [CsExt.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetTheory NestedMvpInfer NestedMvpTarget ModelNestedBornFold.
Import MetaRocq.SetModel.Nested.NestedMvpInfer.NestedMvpOrcTab.
Require Import TypingAcceptanceDefs TypingAcceptanceDefs3 ConvSpecDefs.
From Ltac2 Require Ltac2.
Declare Module Z : IZFU.
Declare Module C : ChoiceOp Z.
Module F := ModelNestedBornFold.ModelNestedBornFold Z C.
Module L1.
Import Ltac2.Ltac2.
Ltac2 in_f (c : constant) : bool :=
  match Env.path (Std.ConstRef c) with
  | _ :: m :: _ => Ident.equal m @F
  | _ => false
  end.
Ltac2 collect (t : constr) : constant list :=
  let acc := Ref.ref [] in
  let seen := Ref.ref (FSet.empty FSet.Tags.constant_tag) in
  let rec go t :=
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Constant c _ => if in_f c then (if FSet.mem c (Ref.get seen) then () else
         (Ref.set seen (FSet.add c (Ref.get seen)); Ref.set acc (c :: Ref.get acc))) else ()
    | _ => Constr.Unsafe.iter go t
    end in
  go t; List.rev (Ref.get acc).
Ltac2 last (l : ident list) : message :=
  List.fold_left (fun m i => Message.concat m (Message.concat (Message.of_string ".") (Message.of_ident i))) (Message.of_string "") l.
Ltac2 run (root : constant) : unit :=
  let visited := Ref.ref (FSet.empty FSet.Tags.constant_tag) in
  let rec dfs c :=
    if FSet.mem c (Ref.get visited) then () else
    (Ref.set visited (FSet.add c (Ref.get visited));
     let r := Std.ConstRef c in
     let t0 := Env.instantiate r in
     let b := Std.eval_unfold [(r, Std.AllOccurrences)] t0 in
     if Constr.equal b t0 then
       Message.print (Message.concat (Message.of_string "OPQ ") (last (Env.path r)))
     else
       (List.iter dfs (collect b);
        Message.print (Message.concat (Message.of_string "DEF ") (last (Env.path r))))) in
  dfs root.
End L1.
Import Ltac2.Ltac2.
Ltac2 Eval
  match reference:(F.mvp_env_okb_nb) with
  | Std.ConstRef c => L1.run c
  | _ => Control.throw Not_found
  end.
