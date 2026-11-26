From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpCompile NestedMvpTarget NestedMvpIContainer
  NestedMvpBornNu NestedMvpBornChecksN3 NestedMvpBornLp NestedMvpBornL11 NestedMvpLateG NestedMvpCvLead
  NestedMvpBornLeadN2 NestedMvpFixN2 NestedMvpFixLeq NestedMvpBornN2Bridge NestedMvpBornCtorAsm
  NestedMvpBornOrigBx NestedMvpBornTyckAll NestedMvpBornBodiesFinal NestedMvpBornFinalStepU NestedMvpShare NestedMvpBornBeta2 NestedMvpBornIxW NestedMvpBornLeadGx2 NestedMvpBornChecks NestedMvpBornFinal NestedMvpBornL12.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpConv NestedMvpConvD NestedMvpInferP ModelNestedGenv NestedMvpNormGen.
Require Import TypingAcceptanceDefs Cert417.
#[local] Existing Instance config.prop_checker_flags.


Inductive sk := N (s : bytestring.string) (l : list sk).
Definition lvn (l : Level.t) : bytestring.string := match l with Level.level n => n | Level.lzero => "0" | Level.lvar k => "v" end.
Definition unv (u : Universe.t) : sk := N "U" (map (fun p => N (lvn p.1) []) (LevelExprSet.elements (Universe.t_set u))).
Definition srt (s : sort) : sk := match s with sType u => unv u | sProp => N "Prop" [] | sSProp => N "SProp" [] end.
Definition inst (u : Instance.t) : list sk := map unv u.
Fixpoint skt (t : term) : sk := match t with
  | tRel n => N "Rel" [N "n" (repeat (N "" []) n)]
  | tConst c u => N (bytestring.String.append "C:" c.2) (inst u)
  | tInd i u args => N (bytestring.String.append "I:" i.(inductive_mind).2) (N "u" (inst u) :: map skt args)
  | tUp s s' a => N "Up" [srt s; srt s'; skt a]
  | tApp _ sA sB A B f a => N "App" [skt f; skt a]
  | tSort s => N "Sort" [srt s]
  | tProd _ _ _ A B => N "Prod" [skt A; skt B]
  | tLambda _ _ _ A B b => N "Lam" [skt A; skt b]
  | _ => N "?" [] end.

Definition b2n (x : bool) : nat := if x then 1 else 0.

Section D.
Context {orc : mvp_orc}.
Variables (D : global_declarations) (tg : kername) (md : mutual_inductive_body).
Let cv := mvp_late_cve mvp_ex D kn md.

(* per failing late field: (body, ctor, g, q, flags) where flags =
   [lit; low0; low1; cv0; cv1] *)
Fixpoint lf (Γg : context) g q (T : context) : list (nat * list nat) :=
  match T with
  | [] => []
  | d :: T =>
    (if (q <? g) || isSome (mvp_occurrence D kn tg md g q d.(decl_type)) || mvp_late_fieldb_d mvp_dx cv D kn md Γg g q d then []
     else [(q, [b2n (lift0 q (mvp_lower q d.(decl_type)) == d.(decl_type));
                b2n (lift0 (q - g) (mvp_lower (q - g) d.(decl_type)) == d.(decl_type));
                b2n (mvp_late_field0_cvb cv D kn md q d); b2n (mvp_late_field1_cvb cv D kn md Γg g q d)])])
    ++ lf Γg g (S q) T
  end.

Let inf := mvp_infer_cvp (lookup_global D) mvp_poly_inst (mvp_copy_cvy10 D).
Definition appinfo Γ t : list bool := match t with
  | tApp na sA sB A B f a =>
    match inf Γ A, inf (Γ ,, vass na sA A) B, inf Γ f, inf Γ a with
    | Some TA, Some TB, Some Tf, Some Ta =>
      [relevance_of_sort sA == binder_relevance na; TA == tSort sA; TB == tSort sB;
       mvp_cmp_cv (mvp_copy_cvy10 D) Γ (Sort.sort_of_product sA sB) Tf (tProd na sA sB A B);
       mvp_cmp_cv (mvp_copy_cvy10 D) Γ sA Ta A;
       mvp_copy_cvy D Γ sA Ta A; mvp_copy_dv10 D Γ sA Ta A]
    | _, _, _, _ => [] end
  | _ => [] end.
Fixpoint ftr (fu : nat) (Γ : context) (t : term) {struct fu} : option (list nat * term * list (option term)) :=
  match fu with 0 => Some ([], t, []) | S fu =>
  match inf Γ t with Some _ => None | None =>
  let kids : list (context * term) := match t with
    | tProd na s1 s2 A B => [(Γ, A); (Γ ,, vass na s1 A, B)]
    | tLambda na s1 s2 A B b => [(Γ, A); (Γ ,, vass na s1 A, B); (Γ ,, vass na s1 A, b)]
    | tApp na sA sB A B f a => [(Γ, A); (Γ ,, vass na sA A, B); (Γ, f); (Γ, a)]
    | tInd _ _ args => map (fun a => (Γ, a)) args
    | tConstruct _ _ _ args => map (fun a => (Γ, a)) args
    | tUp _ _ A => [(Γ, A)]
    | _ => [] end in
  let fix go (l : list (context * term)) n := match l with
    | [] => None
    | (Γ', u) :: l => match ftr fu Γ' u with Some (p, x, y) => Some (n :: p, x, y) | None => go l (S n) end end in
  match go kids 0 with Some r => Some r | None => Some (map (fun b : bool => if b then 1 else 0) (appinfo Γ t), t,
    match t with tApp na sA sB A B f a => [inf Γ a; Some A; Some (tSort sA); option_map fst (mvp_dbn (lookup_global D) mvp_poly_inst Γ (match inf Γ a with Some x => x | None => A end))] | _ => [] end) end
  end end.
Definition lv (s : sort) : list (Level.t * nat) := match s with sType u => LevelExprSet.elements (Universe.t_set u) | _ => [] end.
Definition upinfo (r : option (list nat * term * list (option term))) := option_map (fun '(a,b,c) => (a, map (option_map skt) c)) r.
Definition f1 :=
  concat (mapi (fun bi b => concat (mapi (fun ci c =>
    let T := List.rev c.(cstr_args) in let g := mvp_first_occ D kn T in
    let Γg := md.(ind_params) ,,, List.rev (firstn g T) in
    concat (mapi (fun q d =>
      if (ci =? 11) && (q =? 7) then
      [upinfo (ftr 60 Γg (mvp_lower (q - g) d.(decl_type)))] else []) T)) b.(ind_ctors))) md.(ind_bodies)).
End D.

Definition f1_of :=
  let tg := mvp_target_name typing_d' kn in
  match mvp_born_pre_env typing_d' kn typing_md' with
  | Some md2 => Some (@f1 (orcu uo4) typing_d' md2)
  | None => None end.

Time Eval vm_compute in f1_of.
