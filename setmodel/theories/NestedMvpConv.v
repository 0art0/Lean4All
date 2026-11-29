(* Distributed under the terms of the MIT license. *)
(** * Conversion certificates (E1, option (a)): the smallest instance

    A comparison [T == B] of an inferred type with an expected one may be
    replaced by a CHECKED conversion.  A certificate is a trace; the checker
    [mvp_conv_trb] is structurally recursive on the trace (no fuel) and its
    soundness lemma [mvp_conv_trb_sound] gives the typed conversion
    [convSpec0] that [type_Conv] consumes.  Nothing is proved about where a
    trace comes from: [mvp_cv_table] looks it up in a table (the entry point
    for an external, untrusted normaliser) and [mvp_cv_delta] computes it
    with [mvp_delta_gen], which walks the declaration list (structural, no
    fuel, untrusted).

    This file has the head-delta fragment only: a step unfolds the head
    constant of the left or of the right term.  A step is usable in a
    conversion at [tSort s] only when the constant's declared type, at the
    instance, is literally [tSort s] ([mvp_delta_head]).

    [mvp_inst_check_cv] is [mvp_inst_check_app] with the argument comparison
    extended by an oracle [cv]; it accepts everything the old check accepts
    ([mvp_inst_check_cv_of_app]) and has the same soundness conclusion
    ([mvp_inst_check_cv_sound]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaCase PCUICAlphaAdmissible.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead.
Set Default Goal Selector "!".

(** The traces [mvp_ctrace] (steps [cs_delta_l], [cs_delta_r], [cs_ind],
    [cs_app]) are defined in [NestedMvpInfer], next to the class of external
    inputs that carries a table of them. *)
Lemma mvp_ctrace_rect' (P : mvp_ctrace -> Type)
  (hnil : P [])
  (hl : forall tr, P tr -> P (cs_delta_l :: tr))
  (hr : forall tr, P tr -> P (cs_delta_r :: tr))
  (hind : forall trs tr, All P trs -> P tr -> P (cs_ind trs :: tr))
  (happ : forall trA trB trf tra tr, P trA -> P trB -> P trf -> P tra -> P tr -> P (cs_app trA trB trf tra :: tr)) :
  forall tr, P tr.
Proof.
  assert (hs : forall s tr, P tr -> P (s :: tr)).
  { fix recs 1. intros s. destruct s as [| |trs|trA trB trf tra]; intros tr ptr.
    - now apply hl.
    - now apply hr.
    - refine (hind trs tr _ ptr). revert trs. fix go 1. intros [|t trs]; constructor; [|apply go].
      revert t. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
    - refine (happ trA trB trf tra tr _ _ _ _ ptr).
      + revert trA. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
      + revert trB. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
      + revert trf. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst.
      + revert tra. fix lst 1. intros [|s' t]; [exact hnil|]. apply recs. apply lst. }
  intros tr. induction tr as [|s tr IH]; [exact hnil|]. now apply hs.
Defined.

(** ** The untrusted generators: unfoldings along the declaration list *)
Fixpoint mvp_head_unfolds (decls : global_declarations) (t : term) : nat × term :=
  match decls with
  | [] => (0, t)
  | (kn, d) :: rest =>
    match t with
    | tConst c u =>
      match d with
      | ConstantDecl cb =>
        if c == kn then
          match cb.(cst_body) with
          | Some b => let r := mvp_head_unfolds rest (subst_instance u b) in (S r.1, r.2)
          | None => (0, t)
          end
        else mvp_head_unfolds rest t
      | InductiveDecl _ => mvp_head_unfolds rest t
      end
    | _ => (0, t)
    end
  end.

Definition mvp_delta_gen (decls : global_declarations) (T B : term) : mvp_ctrace :=
  repeat cs_delta_l (mvp_head_unfolds decls T).1 ++ repeat cs_delta_r (mvp_head_unfolds decls B).1.

(** The congruence generator.  It unfolds the head of the left side along
    the declaration list (the body of a constant lives in the declarations
    before it, so the recursion is lexicographic: the declaration list, then
    the term), then the head of the right side ([mvp_gen_right], structural
    on its own copy of the list), then compares two [tInd] nodes or two
    [tApp] nodes component by component.  It stops as soon as the two sides
    are equal.  No fuel; nothing is proved about it. *)
Fixpoint mvp_gen_right (k : term -> mvp_ctrace) (dB : global_declarations) (B : term) {struct dB} : mvp_ctrace :=
  match dB with
  | [] => k B
  | (kn, d) :: rest =>
    match B with
    | tConst c u =>
      match d with
      | ConstantDecl cb =>
        if c == kn then
          match cb.(cst_body) with
          | Some b => cs_delta_r :: mvp_gen_right k rest (subst_instance u b)
          | None => k B
          end
        else mvp_gen_right k rest B
      | InductiveDecl _ => mvp_gen_right k rest B
      end
    | _ => k B
    end
  end.

Fixpoint mvp_cong_gen (all dT : global_declarations) {struct dT} : term -> term -> mvp_ctrace :=
  fix genT (T : term) {struct T} : term -> mvp_ctrace := fun B =>
    if T == B then [] else
    let cong :=
      mvp_gen_right (fun B' =>
        if T == B' then [] else
        match T, B' with
        | tInd _ _ args, tInd _ _ args' =>
          [cs_ind ((fix go (l l' : list term) {struct l} : list mvp_ctrace :=
                      match l, l' with
                      | a :: l, a' :: l' => genT a a' :: go l l'
                      | _, _ => []
                      end) args args')]
        | tApp _ _ _ A Bc f a, tApp _ _ _ A' Bc' f' a' =>
          [cs_app (genT A A') (genT Bc Bc') (genT f f') (genT a a')]
        | _, _ => []
        end) all B in
    match T with
    | tConst c u =>
      match dT with
      | [] => cong
      | (kn, d) :: rest =>
        match d with
        | ConstantDecl cb =>
          if c == kn then
            match cb.(cst_body) with
            | Some b => cs_delta_l :: mvp_cong_gen all rest (subst_instance u b) B
            | None => cong
            end
          else mvp_cong_gen all rest T B
        | InductiveDecl _ => mvp_cong_gen all rest T B
        end
      end
    | _ => cong
    end.

(** The loop of the [cs_ind] step: one sub-trace per argument; an argument
    that is the same on both sides is typed ([chk]), the others are compared
    by their sub-trace ([cvt]) at the type of the telescope entry. *)
Section ConvArgs.
Context (chk : term -> term -> bool) (cvt : mvp_ctrace -> term -> term -> term -> bool).
Fixpoint mvp_conv_args (trs : list mvp_ctrace) (args args' : list term) (Δ : context) {struct trs} : bool :=
  match trs, args, args', Δ with
  | [], [], [], [] => true
  | tr :: trs, a :: args, a' :: args', d :: Δ =>
    match d.(decl_body) with
    | None =>
      (if a == a' then chk a d.(decl_type) else cvt tr d.(decl_type) a a') &&
      mvp_conv_args trs args args' (subst_telescope [a] 0 Δ)
    | Some _ => false
    end
  | _, _, _, _ => false
  end.
End ConvArgs.

Section Conv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

(** ** The checker

    [mvp_conv_trb Γ tr Ty T B] certifies the typed conversion of [T] and [B]
    at the type [Ty] in [Γ].  A δ step asks the constant's declared type to
    be literally [Ty].  A congruence step asks the two nodes to carry the
    same annotations (inductive and universe instance; binder, sorts), the
    type of the node to be literally [Ty], and types its unchanged
    components by [mvp_check_app] (syntactic comparison). *)
Definition mvp_delta_head (Ty : term) (t : term) : option term :=
  match t with
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) =>
      match cb.(cst_body) with
      | Some b =>
        if oki cb.(cst_universes) u && (subst_instance u cb.(cst_type) == Ty)
        then Some (subst_instance u b) else None
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

(** The recursion is on the step (a step contains its sub-traces);
    [mvp_conv_trb_gen] walks a trace over a given treatment of the
    congruence steps. *)
Section TraceWalk.
Context (stepb : mvp_cstep -> context -> term -> term -> term -> bool).
Fixpoint mvp_conv_trb_gen (tr : mvp_ctrace) (Γ : context) (Ty T B : term) {struct tr} : bool :=
  match tr with
  | [] => T == B
  | cs_delta_l :: tr => match mvp_delta_head Ty T with Some T' => mvp_conv_trb_gen tr Γ Ty T' B | None => false end
  | cs_delta_r :: tr => match mvp_delta_head Ty B with Some B' => mvp_conv_trb_gen tr Γ Ty T B' | None => false end
  | s :: tr => is_nil tr && stepb s Γ Ty T B
  end.
End TraceWalk.

Fixpoint mvp_conv_stepb (st : mvp_cstep) (Γ : context) (Ty T B : term) {struct st} : bool :=
  match st with
  | cs_delta_l | cs_delta_r => false
  | cs_ind trs =>
    match T, B with
    | tInd i u args, tInd i' u' args' =>
      (i == i') && (u == u') &&
      match lk i.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) i.(inductive_ind) with
        | Some idecl =>
          oki mdecl.(ind_universes) u && (tSort (subst_instance_sort u idecl.(ind_sort)) == Ty) &&
          mvp_conv_args (mvp_check_app lk oki Γ) (fun tr => mvp_conv_trb_gen mvp_conv_stepb tr Γ)
            trs args args' (List.rev (ind_telescope mdecl idecl u))
        | None => false
        end
      | _ => false
      end
    | _, _ => false
    end
  | cs_app trA trB trf tra =>
    match T, B with
    | tApp na sA sB A Bc f a, tApp na' sA' sB' A' Bc' f' a' =>
      let Γ' := Γ ,, vass na sA A in
      (na == na') && (sA == sA') && (sB == sB') &&
      (relevance_of_sort sA == binder_relevance na) &&
      mvp_check_app lk oki Γ A (tSort sA) &&
      (if A == A' then true else mvp_conv_trb_gen mvp_conv_stepb trA Γ (tSort sA) A A') &&
      (if Bc == Bc' then mvp_check_app lk oki Γ' Bc (tSort sB)
       else mvp_conv_trb_gen mvp_conv_stepb trB Γ' (tSort sB) Bc Bc') &&
      (if f == f' then mvp_check_app lk oki Γ f (tProd na sA sB A Bc)
       else mvp_conv_trb_gen mvp_conv_stepb trf Γ (tProd na sA sB A Bc) f f') &&
      (if a == a' then mvp_check_app lk oki Γ a A else mvp_conv_trb_gen mvp_conv_stepb tra Γ A a a') &&
      (Bc {0 := a} == Ty)
    | _, _ => false
    end
  end.

Definition mvp_conv_trb (Γ : context) (tr : mvp_ctrace) (Ty T B : term) : bool :=
  mvp_conv_trb_gen mvp_conv_stepb tr Γ Ty T B.

(** Three sources of traces. *)
Definition mvp_cv_table (tbl : list (term × term × mvp_ctrace)) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  existsb (fun e => (e.1 == T) && (e.2.1 == B) && mvp_conv_trb Γ e.2.2 (tSort s) T B) tbl.

Definition mvp_cv_delta (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_conv_trb Γ (mvp_delta_gen decls T B) (tSort s) T B.

Definition mvp_cv_cong (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_delta decls Γ s T B then true else mvp_conv_trb Γ (mvp_cong_gen decls decls T B) (tSort s) T B.

(** Run 46 (cost): explicit [if] for [vm_compute]; convertible to the former
    text with [||]. *)
Lemma mvp_cv_cong_orb decls Γ s T B :
  mvp_cv_cong decls Γ s T B = mvp_cv_delta decls Γ s T B || mvp_conv_trb Γ (mvp_cong_gen decls decls T B) (tSort s) T B.
Proof. reflexivity. Qed.

Lemma mvp_cv_cong_of_delta decls Γ s T B : mvp_cv_delta decls Γ s T B -> mvp_cv_cong decls Γ s T B.
Proof. rewrite mvp_cv_cong_orb => ->. reflexivity. Qed.

Definition mvp_cv_none (Γ : context) (s : Sort.t) (T B : term) : bool := false.

(** E2 stage 2: types equal up to OUTER lifts.  [type_Raise] and [type_Lower]
    make [tUp s s' A] and [A] have the same inhabitants, so a term whose
    inferred type is [T] may be used where [B] is expected when the two are
    syntactically equal once every outer lift is stripped.  No normal form of
    lifts is needed for that (the lifts of the two sides need not be the
    same, nor compose).  Conditions:
    - every outer layer [tUp s s' _] of both sides is accepted by the lift
      oracle (so at the inputs that refuse every lift this comparison is
      constantly [false], [mvp_cv_lift_none]);
    - when [T] has outer lifts, [T] itself is typed by the inference
      ([mvp_infer_app], which has the lift case): there is no validity lemma
      to obtain the sorting of an inferred type, and lowering needs the
      sorting of each layer.  [B] is sorted at every use.
    Lifts under a binder or inside an application are NOT crossed. *)
Fixpoint mvp_up_strip (T : term) : term :=
  match T with tUp _ _ A => mvp_up_strip A | _ => T end.

Definition mvp_isup (T : term) : bool := match T with tUp _ _ _ => true | _ => false end.

Fixpoint mvp_up_layersb (T : term) : bool :=
  match T with tUp s s' A => mvp_upb s s' && mvp_up_layersb A | _ => true end.

Definition mvp_cv_lift (Γ : context) (s : Sort.t) (T B : term) : bool :=
  (mvp_isup T || mvp_isup B) && mvp_up_layersb T && mvp_up_layersb B &&
  (mvp_up_strip T == mvp_up_strip B) &&
  (if mvp_isup T then isSome (mvp_infer_app lk oki Γ T) else true).

(** The oracle of E2 stage 1 (generator or table), kept by name. *)
Definition mvp_cv_ext_s1 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_cv_cong decls Γ s T B || mvp_cv_table mvp_tbl Γ s T B.

(** The oracle of E2 stages 2 to 4, kept by name. *)
Definition mvp_cv_ext_s2 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_cv_cong decls Γ s T B || mvp_cv_table mvp_tbl Γ s T B || mvp_cv_lift Γ s T B.

(** Gate gap (d1): types equal up to BINDER NAMES.  The inferred type of a
    lambda carries the binder name of the lambda, the expected product the
    name of the declaration; the conversion of products compares binders by
    relevance only ([eq_binder_annot]).  [mvp_alpha_eqb X Y]: [X] and [Y]
    are syntactically equal, or products (resp. lambdas) with equal sorts,
    binders of equal relevance, and components related in the same way.
    Nothing else is crossed (no application, no inductive argument).
    [mvp_cv_alpha] asks, besides, that [T] be sorted at the comparison sort
    by the syntactic inference ([mvp_check_app]): the conversion rule used
    ([PCUICAlphaCase.alpha_convSpec0_closed]) needs both sides typed at one
    type.  Read only when the mode flag [mvp_extb] is on. *)
Fixpoint mvp_alpha_eqb (X Y : term) {struct X} : bool :=
  (X == Y) ||
  match X, Y with
  | tProd na s1 s2 A B, tProd na' s1' s2' A' B' =>
    (s1 == s1') && (s2 == s2') && (na.(binder_relevance) == na'.(binder_relevance)) &&
    mvp_alpha_eqb A A' && mvp_alpha_eqb B B'
  | tLambda na s1 s2 A B b, tLambda na' s1' s2' A' B' b' =>
    (s1 == s1') && (s2 == s2') && (na.(binder_relevance) == na'.(binder_relevance)) &&
    mvp_alpha_eqb A A' && mvp_alpha_eqb B B' && mvp_alpha_eqb b b'
  | _, _ => false
  end.

Definition mvp_cv_alpha (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_extb && mvp_alpha_eqb T B && mvp_check_app lk oki Γ T (tSort s).

(** E2 stage 1 (E5 option T1): the oracle of the gate.  The computed traces
    ([mvp_cv_cong]), or a trace found in the table of the external inputs
    ([mvp_tbl]), or equality up to outer lifts ([mvp_cv_lift], stage 2), or
    equality up to binder names ([mvp_cv_alpha], gate gap (d1)), or one β
    step at the head of the expected type ([mvp_cv_beta], (d1b)).  At the
    inputs [mvp_orc_none] this is [mvp_cv_cong] ([mvp_cv_ext_none]); every
    trace of the table is checked by the same checker, so the table needs
    no hypothesis. *)
Definition mvp_cv_ext_s3 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_cv_cong decls Γ s T B || mvp_cv_table mvp_tbl Γ s T B || mvp_cv_lift Γ s T B || mvp_cv_alpha Γ s T B.

(** Gate gap (d1b): ONE β step at the head of the expected type.  The
    telescope entry of a constructor argument may be a β-redex once the
    earlier arguments are substituted ([P x] with [P] a lambda, as in
    [existT (fun tag => ..) tag v]).  [mvp_cv_beta Γ s T B]: [B] is
    [(fun x => body) a] and [T] is syntactically [body{0:=a}], the codomain
    annotation of the application node instantiates to the comparison sort,
    and the body is typed at that codomain under the binder of the node by
    the syntactic inference (the lambda may carry another binder name than
    the node, so the typing of the lambda does not give this directly).
    Sound by [conv_beta]; the other premises come from inverting the typing
    of [B].  Read only when the mode flag [mvp_extb] is on. *)
Definition mvp_cv_beta (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_extb &&
  match B with
  | tApp na sA sB A Bc (tLambda _ _ _ _ _ body) a =>
    (T == body {0 := a}) && (Bc {0 := a} == tSort s) &&
    mvp_check_app lk oki (Γ ,, vass na sA A) body Bc
  | _ => false
  end.

Definition mvp_cv_ext_s4 (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_cv_cong decls Γ s T B || mvp_cv_table mvp_tbl Γ s T B || mvp_cv_lift Γ s T B || mvp_cv_alpha Γ s T B ||
  mvp_cv_beta Γ s T B.

(** Gate gap, step 2b: a STRUCTURAL comparison, by recursion on the
    inferred type (no trace, no fuel).  [mvp_xcv T Γ Ty B] certifies the
    typed conversion of [T] and [B] at [Ty] in [Γ]:
    - [T] and [B] are syntactically equal; or
    - first, ONE δβ step at the head of the expected side
      ([mvp_dbeta_head]): [B] is [c a] with [c] a constant whose declared
      type is literally the product annotated on the application node and
      whose body is a lambda carrying the same binder, sorts, domain and
      codomain; the argument is typed at the domain by the syntactic
      inference and the instantiated codomain is [Ty]; [B] is replaced by
      the instantiated body;
    - then the two sides are the same inductive at the SAME universe
      instance with arguments related in the same way at the telescope
      entries (an unchanged argument is typed by the syntactic inference);
    - or two lambdas with binders of equal relevance, the same sorts,
      domain and codomain (both typed by the syntactic inference) and
      DISTINCT bodies related in the same way under the binder; [Ty] is
      the product of the left lambda up to the NAME of its binder (same
      relevance, sorts, domain and codomain), the codomain being sorted
      under the binder of [Ty] too;
    - or [T] is [tUp s s'' A] and the expected side is the stacked lift
      [tUp s' s'' (tUp s s' A)], both steps accepted by [mvp_upb]
      ([conv_up_up]).
    Nothing relates two universe instances of an inductive.  Read only when
    the mode flag [mvp_extb] is on ([mvp_cv_xcv]). *)
Section XArgs.
Context (chk : term -> term -> bool) (cvt : term -> term -> term -> bool).
Fixpoint mvp_xconv_args (args args' : list term) (Δ : context) {struct args} : bool :=
  match args, args', Δ with
  | [], [], [] => true
  | a :: args, a' :: args', d :: Δ =>
    match d.(decl_body) with
    | None =>
      (if a == a' then chk a d.(decl_type) else cvt a d.(decl_type) a') &&
      mvp_xconv_args args args' (subst_telescope [a] 0 Δ)
    | Some _ => false
    end
  | _, _, _ => false
  end.
End XArgs.

Definition mvp_dbeta_head (Γ : context) (Ty B : term) : option term :=
  match B with
  | tApp na sA sB A Bc (tConst c u) a =>
    match mvp_delta_head (tProd na sA sB A Bc) (tConst c u) with
    | Some (tLambda na' sA' sB' A' B' t) =>
      if (na == na') && (sA == sA') && (sB == sB') && (A == A') && (Bc == B') &&
         mvp_check_app lk oki Γ a A && (Bc {0 := a} == Ty)
      then Some (t {0 := a}) else None
    | _ => None
    end
  | _ => None
  end.

Definition mvp_dbeta_red (Γ : context) (Ty B : term) : term :=
  match mvp_dbeta_head Γ Ty B with Some B' => B' | None => B end.

Fixpoint mvp_xcv (T : term) (Γ : context) (Ty B : term) {struct T} : bool :=
  (T == B) || (T == mvp_dbeta_red Γ Ty B) ||
  match T, mvp_dbeta_red Γ Ty B with
  | tInd i u args, tInd i' u' args' =>
    (i == i') && (u == u') &&
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind) with
      | Some idecl =>
        oki mdecl.(ind_universes) u && (tSort (subst_instance_sort u idecl.(ind_sort)) == Ty) &&
        mvp_xconv_args (mvp_check_app lk oki Γ) (fun a ty a' => mvp_xcv a Γ ty a')
          args args' (List.rev (ind_telescope mdecl idecl u))
      | None => false
      end
    | _ => false
    end
  | tLambda na s1 s2 A Bc t, tLambda na' s1' s2' A' Bc' t' =>
    let Γ' := Γ ,, vass na s1 A in
    (binder_relevance na == binder_relevance na') && (s1 == s1') && (s2 == s2') && (A == A') && (Bc == Bc') &&
    (relevance_of_sort s1 == binder_relevance na) &&
    mvp_check_app lk oki Γ A (tSort s1) && mvp_check_app lk oki Γ' Bc (tSort s2) &&
    negb (t == t') && mvp_xcv t Γ' Bc t' &&
    match Ty with
    | tProd na0 s10 s20 A0 B0 =>
      (binder_relevance na0 == binder_relevance na) && (s10 == s1) && (s20 == s2) && (A0 == A) && (B0 == Bc) &&
      mvp_check_app lk oki (Γ ,, vass na0 s1 A) Bc (tSort s2)
    | _ => false
    end
  | tUp s s'' A, tUp s' s3 (tUp s0 s0' A') =>
    (s0 == s) && (s0' == s') && (s3 == s'') && (A == A') &&
    mvp_upb s s' && mvp_upb s' s'' && mvp_check_app lk oki Γ A (tSort s) && (tSort s'' == Ty)
  | _, _ => false
  end.

Definition mvp_cv_xcv (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_extb && mvp_xcv T Γ (tSort s) B.

(** Run 23, step (1a): the type-level [conv_up_Ind] case.  A node
    [tInd i u args] is compared with [tInd i u' args'] of a block with a
    variance whose telescope is movable ([ind_movable]): the instances agree
    at the non-[Irrelevant] positions (syntactically), each argument of the
    right node is the left one or the left one under one lift ([up_shape]),
    the lift [ind_sort@[u] <= ind_sort@[u']] is granted by the oracle, the
    left node is checked at its sort, and the comparison is made at the
    right node's sort.  Sound by [type_Raise] then [type_Conv] with
    [conv_up_Ind]; the right node is typed by the caller.  Read only when the
    mode flag [mvp_fasb] is on: every oracle before run 23 has it off. *)
Fixpoint mvp_varb (v : list Variance.t) (u u' : Instance.t) {struct v} : bool :=
  match v, u, u' with
  | [], [], [] => true
  | Variance.Irrelevant :: v, _ :: u, _ :: u' => mvp_varb v u u'
  | _ :: v, a :: u, a' :: u' => (a == a') && mvp_varb v u u'
  | _, _, _ => false
  end.

Definition mvp_up_shapeb (a a' : term) : bool :=
  (a == a') || match a' with tUp _ _ b => b == a | tUpA _ _ b => b == a | _ => false end.

Definition mvp_cv_upind (Γ : context) (s : Sort.t) (T B : term) : bool :=
  mvp_fasb &&
  match T, B with
  | tInd i u args, tInd i' u' args' =>
    (i == i') &&
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
      | Some idecl, Some v =>
        ind_movable i mdecl idecl && mvp_varb v u u' && forallb2 mvp_up_shapeb args args' &&
        (tSort s == tSort (subst_instance_sort u' idecl.(ind_sort))) &&
        mvp_upb (subst_instance_sort u idecl.(ind_sort)) (subst_instance_sort u' idecl.(ind_sort)) &&
        mvp_check_app lk oki Γ T (tSort (subst_instance_sort u idecl.(ind_sort)))
      | _, _ => false
      end
    | _ => false
    end
  | _, _ => false
  end.

(** Run 46 (cost): the seven alternatives are guarded by explicit [if]s, so
    that [vm_compute] (call by value) stops at the first one that holds;
    the former text with [||], to which this one is convertible
    ([mvp_cv_ext_orb]), evaluated all seven at every call. *)
Definition mvp_cv_ext (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_cong decls Γ s T B then true
  else if mvp_cv_table mvp_tbl Γ s T B then true
  else if mvp_cv_lift Γ s T B then true
  else if mvp_cv_alpha Γ s T B then true
  else if mvp_cv_beta Γ s T B then true
  else if mvp_cv_xcv Γ s T B then true
  else mvp_cv_upind Γ s T B.

Lemma mvp_cv_ext_orb decls Γ s T B :
  mvp_cv_ext decls Γ s T B =
  mvp_cv_cong decls Γ s T B || mvp_cv_table mvp_tbl Γ s T B || mvp_cv_lift Γ s T B || mvp_cv_alpha Γ s T B ||
  mvp_cv_beta Γ s T B || mvp_cv_xcv Γ s T B || mvp_cv_upind Γ s T B.
Proof.
  rewrite /mvp_cv_ext. destruct (mvp_cv_cong decls Γ s T B); [reflexivity|].
  destruct (mvp_cv_table mvp_tbl Γ s T B); [reflexivity|]. destruct (mvp_cv_lift Γ s T B); [reflexivity|].
  destruct (mvp_cv_alpha Γ s T B); [reflexivity|]. destruct (mvp_cv_beta Γ s T B); [reflexivity|].
  destruct (mvp_cv_xcv Γ s T B); reflexivity.
Qed.

Lemma mvp_cv_ext_of_s4 decls Γ s T B : mvp_cv_ext_s4 decls Γ s T B -> mvp_cv_ext decls Γ s T B.
Proof. rewrite mvp_cv_ext_orb /mvp_cv_ext_s4 => ->. reflexivity. Qed.

Lemma mvp_cv_ext_of_s3 decls Γ s T B : mvp_cv_ext_s3 decls Γ s T B -> mvp_cv_ext decls Γ s T B.
Proof. rewrite mvp_cv_ext_orb /mvp_cv_ext_s3 => ->. reflexivity. Qed.

Lemma mvp_cv_ext_of_s2 decls Γ s T B : mvp_cv_ext_s2 decls Γ s T B -> mvp_cv_ext decls Γ s T B.
Proof. rewrite mvp_cv_ext_orb /mvp_cv_ext_s2 => ->. reflexivity. Qed.

Lemma mvp_cv_ext_of_s1 decls Γ s T B : mvp_cv_ext_s1 decls Γ s T B -> mvp_cv_ext decls Γ s T B.
Proof. rewrite mvp_cv_ext_orb /mvp_cv_ext_s1 => ->. reflexivity. Qed.

Lemma mvp_cv_ext_of_cong decls Γ s T B : mvp_cv_cong decls Γ s T B -> mvp_cv_ext decls Γ s T B.
Proof. rewrite mvp_cv_ext_orb => ->. reflexivity. Qed.

(** ** Telescope instances up to a conversion oracle *)
Section Check.
Context (cv : context -> Sort.t -> term -> term -> bool).

Definition mvp_check_cv (Γ : context) (s : Sort.t) (t B : term) : bool :=
  match mvp_infer_app lk oki Γ t with Some T => cv Γ s T B | None => false end.

Fixpoint mvp_inst_check_cv (Γ : context) (ts : list term) (Δ : context) : bool :=
  match ts, Δ with
  | [], [] => true
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer_app lk oki Γ d.(decl_type) with
    | None, Some (tSort s) =>
      (mvp_check_app lk oki Γ t d.(decl_type) || mvp_check_cv Γ s t d.(decl_type)) &&
      mvp_inst_check_cv Γ ts (subst_telescope [t] 0 Δ)
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma mvp_inst_check_cv_of_app Γ ts Δ : mvp_inst_check_app lk oki Γ ts Δ -> mvp_inst_check_cv Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer_app as [[]|]; try discriminate.
  move/andP=> [-> h] /=. exact (IH _ h).
Qed.

Lemma mvp_inst_check_cv_length Γ ts Δ : mvp_inst_check_cv Γ ts Δ -> #|ts| = #|Δ|.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer_app as [[]|]; try discriminate.
  move/andP=> [_ h]. rewrite (IH _ h) /subst_telescope mapi_length //.
Qed.
End Check.

(** Without an oracle the check is the old one. *)
Lemma mvp_inst_check_cv_none Γ ts Δ : mvp_inst_check_cv mvp_cv_none Γ ts Δ = mvp_inst_check_app lk oki Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [reflexivity|]. destruct mvp_infer_app as [[]|]; try reflexivity.
  rewrite IH /mvp_check_cv /mvp_cv_none. destruct (mvp_infer_app lk oki Γ t); now rewrite orb_false_r.
Qed.

(** ** Conversion inside the inference (E1, step 1)

    [mvp_infer_cv] is [mvp_infer_app] where the comparison sites may use the
    oracle: the type of an applied function against the annotated product
    (at the product's sort), the type of an argument against the annotated
    domain (at the annotated domain sort), and the type of an argument of an
    inductive or constructor node against the telescope entry (at the
    entry's recorded sort [decl_sort]).  A success of [mvp_infer_app] is a
    success of [mvp_infer_cv] with the same answer ([mvp_infer_cv_of_app]),
    and a larger oracle keeps successes ([mvp_infer_cv_mono]). *)
Section Loop.
Context (inf : term -> option term) (cmp : Sort.t -> term -> term -> bool).

Fixpoint mvp_inst_loop (l : list term) (Δ : context) {struct l} : bool :=
  match l, Δ with
  | [], [] => true
  | a :: l', d :: Δ' =>
    match d.(decl_body), inf a with
    | None, Some T => cmp d.(decl_sort) T d.(decl_type) && mvp_inst_loop l' (subst_telescope [a] 0 Δ')
    | _, _ => false
    end
  | _, _ => false
  end.
End Loop.

Section CheckI.
Context (cv : context -> Sort.t -> term -> term -> bool).

(** Run 46 (cost): written with an explicit [if].  Under [vm_compute] (call
    by value) the former text [(T == B) || cv Γ s T B] evaluated the oracle
    also when the two types are syntactically equal, which is the case at
    almost every node of an accepted term.  The two texts are convertible
    ([mvp_cmp_cv_orb]). *)
Definition mvp_cmp_cv (Γ : context) (s : Sort.t) (T B : term) : bool := if T == B then true else cv Γ s T B.

Lemma mvp_cmp_cv_orb Γ s T B : mvp_cmp_cv Γ s T B = (T == B) || cv Γ s T B.
Proof. reflexivity. Qed.

(** The inference up to conversion as it was before E2 (no lift case), kept
    as a reference: [mvp_infer_cv] with [mvp_orc_none] is this function
    ([mvp_infer_cv_none]). *)
Fixpoint mvp_infer_cv_e1 (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_cv_e1 Γ A, mvp_infer_cv_e1 (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
      end
    else None
  | tApp na sA sB A B f a =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_cv_e1 Γ A, mvp_infer_cv_e1 (Γ ,, vass na sA A) B, mvp_infer_cv_e1 Γ f, mvp_infer_cv_e1 Γ a with
      | Some TA, Some TB, Some Tf, Some Ta =>
        if (TA == tSort sA) && (TB == tSort sB) &&
           mvp_cmp_cv Γ (Sort.sort_of_product sA sB) Tf (tProd na sA sB A B) && mvp_cmp_cv Γ sA Ta A
        then Some (B {0 := a}) else None
      | _, _, _, _ => None
      end
    else None
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) => if oki cb.(cst_universes) u then Some (subst_instance u cb.(cst_type)) else None
    | _ => None
    end
  | tInd ind u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        if oki mdecl.(ind_universes) u &&
           mvp_inst_loop (mvp_infer_cv_e1 Γ) (mvp_cmp_cv Γ) args (List.rev (ind_telescope mdecl idecl u))
        then Some (tSort (subst_instance_sort u idecl.(ind_sort))) else None
      | None => None
      end
    | _ => None
    end
  | tConstruct ind c u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        match nth_error idecl.(ind_ctors) c with
        | Some cdecl =>
          if oki mdecl.(ind_universes) u &&
             mvp_inst_loop (mvp_infer_cv_e1 Γ) (mvp_cmp_cv Γ) args (List.rev (cstr_telescope ind mdecl cdecl u))
          then Some (cstr_node_type ind mdecl cdecl u args) else None
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

(** E2 stage 1: the lift case is that of [mvp_infer_app]. *)
Fixpoint mvp_infer_cv (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_cv Γ A, mvp_infer_cv (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
      end
    else None
  | tLambda na s1 s2 A B b =>
    (* gate gap (d1), rule [type_Lambda]; only with the mode flag on *)
    if mvp_extb && (relevance_of_sort s1 == binder_relevance na) then
      let Γ' := Γ ,, vass na s1 A in
      match mvp_infer_cv Γ A, mvp_infer_cv Γ' B, mvp_infer_cv Γ' b with
      | Some TA, Some TB, Some Tb =>
        if (TA == tSort s1) && (TB == tSort s2) && mvp_cmp_cv Γ' s2 Tb B
        then Some (tProd na s1 s2 A B) else None
      | _, _, _ => None
      end
    else None
  | tApp na sA sB A B f a =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_cv Γ A, mvp_infer_cv (Γ ,, vass na sA A) B, mvp_infer_cv Γ f, mvp_infer_cv Γ a with
      | Some TA, Some TB, Some Tf, Some Ta =>
        if (TA == tSort sA) && (TB == tSort sB) &&
           mvp_cmp_cv Γ (Sort.sort_of_product sA sB) Tf (tProd na sA sB A B) && mvp_cmp_cv Γ sA Ta A
        then Some (B {0 := a}) else None
      | _, _, _, _ => None
      end
    else None
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) => if oki cb.(cst_universes) u then Some (subst_instance u cb.(cst_type)) else None
    | _ => None
    end
  | tInd ind u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        if oki mdecl.(ind_universes) u &&
           mvp_inst_loop (mvp_infer_cv Γ) (mvp_cmp_cv Γ) args (List.rev (ind_telescope mdecl idecl u))
        then Some (tSort (subst_instance_sort u idecl.(ind_sort))) else None
      | None => None
      end
    | _ => None
    end
  | tConstruct ind c u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        match nth_error idecl.(ind_ctors) c with
        | Some cdecl =>
          if oki mdecl.(ind_universes) u &&
             mvp_inst_loop (mvp_infer_cv Γ) (mvp_cmp_cv Γ) args (List.rev (cstr_telescope ind mdecl cdecl u))
          then Some (cstr_node_type ind mdecl cdecl u args) else None
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  | tUp s s' A =>
    match mvp_infer_cv Γ A with
    | Some TA => if (TA == tSort s) && mvp_upb s s' then Some (tSort s') else None
    | None => None
    end
  (* run 23: the arity lift, as in [mvp_infer_app] (flag [mvp_fasb]) *)
  | tUpA T s' f =>
    if mvp_fasb then
      match T with
      | tProd na sA sB A B =>
        match mvp_infer_cv Γ f, mvp_infer_cv Γ T, arity_concl B with
        | Some Tf, Some (tSort _), Some s =>
          if (Tf == T) && arity_relevant T && mvp_upb s s' then Some (arity_up T s') else None
        | _, _, _ => None
        end
      | _ => None
      end
    else None
  | _ => None
  end.

Lemma mvp_infer_cv_of_app t : forall Γ T, mvp_infer_app lk oki Γ t = Some T -> mvp_infer_cv Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_app lk oki Γ t1) as [T1|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_app lk oki _ t2) as [T2|] eqn:e2; [|destruct T1 as [| | | |? | | | | | | | | | | | | | |]; discriminate].
    rewrite (IHt2 _ _ e2). exact.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_app lk oki Γ t1) as [TA|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_app lk oki _ t2) as [TB|] eqn:e2; [|discriminate]. rewrite (IHt2 _ _ e2).
    destruct (mvp_infer_app lk oki Γ t3) as [Tf|] eqn:e3; [|discriminate]. rewrite (IHt3 _ _ e3).
    destruct (mvp_infer_app lk oki Γ t4) as [Ta|] eqn:e4; [|discriminate]. rewrite (IHt4 _ _ e4).
    rewrite /mvp_cmp_cv. destruct (TA == _); [|discriminate]. destruct (TB == _); [|discriminate]. cbn.
    destruct (Tf == _); [|discriminate]. destruct (Ta == _); [|discriminate]. exact.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_app lk oki Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite /mvp_cmp_cv h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_app lk oki Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite /mvp_cmp_cv h1. exact (IHX _ h2).
  - destruct (mvp_infer_app lk oki Γ t) as [TA|] eqn:e1; [|discriminate]. now rewrite (IHt _ _ e1).
  - destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | |]; try discriminate.
    destruct (mvp_infer_app lk oki Γ t2) eqn:e1; [|discriminate]. rewrite (IHt2 _ _ e1).
    destruct (mvp_infer_app lk oki Γ (tProd na sA sB A B)) eqn:e3; [|discriminate]. now rewrite (IHt1 _ _ e3).
Qed.

(** The checks over [mvp_infer_cv]. *)
Definition mvp_check_cvi (Γ : context) (s : Sort.t) (t B : term) : bool :=
  match mvp_infer_cv Γ t with Some T => mvp_cmp_cv Γ s T B | None => false end.

Fixpoint mvp_inst_check_cvi (Γ : context) (ts : list term) (Δ : context) : bool :=
  match ts, Δ with
  | [], [] => true
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer_cv Γ d.(decl_type) with
    | None, Some (tSort s) =>
      mvp_check_cvi Γ s t d.(decl_type) && mvp_inst_check_cvi Γ ts (subst_telescope [t] 0 Δ)
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma mvp_inst_check_cvi_of_cv Γ ts Δ : mvp_inst_check_cv cv Γ ts Δ -> mvp_inst_check_cvi Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|].
  destruct (mvp_infer_app lk oki Γ (decl_type d)) as [T|] eqn:e; [|discriminate].
  rewrite (mvp_infer_cv_of_app _ _ _ e). destruct T; try discriminate.
  move/andP=> [h1 h2]. rewrite (IH _ h2) andb_true_r.
  move: h1. rewrite /mvp_check_app /mvp_check_cv /mvp_check_cvi /mvp_cmp_cv.
  destruct (mvp_infer_app lk oki Γ t) as [T0|] eqn:e0; [|discriminate]. rewrite (mvp_infer_cv_of_app _ _ _ e0). exact.
Qed.

Lemma mvp_inst_check_cvi_length Γ ts Δ : mvp_inst_check_cvi Γ ts Δ -> #|ts| = #|Δ|.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer_cv as [[]|]; try discriminate.
  move/andP=> [_ h]. rewrite (IH _ h) /subst_telescope mapi_length //.
Qed.
End CheckI.

(** A larger oracle keeps every success, with the same answer. *)
Section Mono.
Context (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B).

Lemma mvp_cmp_cv_mono Γ s T B : mvp_cmp_cv cv1 Γ s T B -> mvp_cmp_cv cv2 Γ s T B.
Proof. rewrite /mvp_cmp_cv. destruct (T == B); [easy|]. exact (hcv Γ s T B). Qed.

Lemma mvp_infer_cv_mono t : forall Γ T, mvp_infer_cv cv1 Γ t = Some T -> mvp_infer_cv cv2 Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cv cv1 Γ t1) as [T1|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_cv cv1 _ t2) as [T2|] eqn:e2; [|destruct T1 as [| | | |? | | | | | | | | | | | | | |]; discriminate].
    rewrite (IHt2 _ _ e2). exact.
  - destruct (_ && _); [|discriminate].
    destruct (mvp_infer_cv cv1 Γ t1) as [TA|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_cv cv1 _ t2) as [TB|] eqn:e2; [|discriminate]. rewrite (IHt2 _ _ e2).
    destruct (mvp_infer_cv cv1 _ t3) as [Tb|] eqn:e3; [|discriminate]. rewrite (IHt3 _ _ e3).
    destruct (TA == _); [|discriminate]. destruct (TB == _); [|discriminate]. cbn.
    destruct (mvp_cmp_cv cv1 _ _ Tb _) eqn:c3; [|discriminate]. rewrite (mvp_cmp_cv_mono _ _ _ _ c3). exact.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cv cv1 Γ t1) as [TA|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_cv cv1 _ t2) as [TB|] eqn:e2; [|discriminate]. rewrite (IHt2 _ _ e2).
    destruct (mvp_infer_cv cv1 Γ t3) as [Tf|] eqn:e3; [|discriminate]. rewrite (IHt3 _ _ e3).
    destruct (mvp_infer_cv cv1 Γ t4) as [Ta|] eqn:e4; [|discriminate]. rewrite (IHt4 _ _ e4).
    destruct (TA == _); [|discriminate]. destruct (TB == _); [|discriminate]. cbn.
    destruct (mvp_cmp_cv cv1 Γ _ Tf _) eqn:c3; [|discriminate]. rewrite (mvp_cmp_cv_mono _ _ _ _ c3).
    destruct (mvp_cmp_cv cv1 Γ _ Ta _) eqn:c4; [|discriminate]. rewrite (mvp_cmp_cv_mono _ _ _ _ c4). exact.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cv cv1 Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite (mvp_cmp_cv_mono _ _ _ _ h1). exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cv cv1 Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite (mvp_cmp_cv_mono _ _ _ _ h1). exact (IHX _ h2).
  - destruct (mvp_infer_cv cv1 Γ t) as [TA|] eqn:e1; [|discriminate]. now rewrite (IHt _ _ e1).
  - destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | |]; try discriminate.
    destruct (mvp_infer_cv cv1 Γ t2) eqn:e1; [|discriminate]. rewrite (IHt2 _ _ e1).
    destruct (mvp_infer_cv cv1 Γ (tProd na sA sB A B)) eqn:e3; [|discriminate]. now rewrite (IHt1 _ _ e3).
Qed.

Lemma mvp_inst_check_cvi_mono Γ ts Δ : mvp_inst_check_cvi cv1 Γ ts Δ -> mvp_inst_check_cvi cv2 Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|].
  destruct (mvp_infer_cv cv1 Γ (decl_type d)) as [T|] eqn:e; [|discriminate].
  rewrite (mvp_infer_cv_mono _ _ _ e). destruct T; try discriminate.
  move/andP=> [h1 h2]. rewrite (IH _ h2) andb_true_r.
  move: h1. rewrite /mvp_check_cvi.
  destruct (mvp_infer_cv cv1 Γ t) as [T0|] eqn:e0; [|discriminate]. rewrite (mvp_infer_cv_mono _ _ _ e0).
  exact (mvp_cmp_cv_mono _ _ _ _).
Qed.
End Mono.

(** ** Soundness *)
Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_delta_head_sound Γ Ty T T' : mvp_delta_head Ty T = Some T' -> wf_local Σ Γ -> wf_universes Σ T ->
  convSpec0 typing Σ Γ T T' Ty × wf_universes Σ T'.
Proof.
  destruct T as [| | | | | | | | |kc u| | | | | | | | |]; cbn; try discriminate.
  destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
  destruct (oki _ _) eqn:ho; [|discriminate]. cbn.
  destruct (_ == _) eqn:he; [|discriminate]. apply eqb_eq in he.
  intros [= <-] hw hu.
  have hd : declared_constant Σ kc cb.
  { apply lookup_global_Some_if_In. have e := hlk kc. rewrite /lookup_env in e. rewrite -e. exact hl. }
  have hc := hoki _ _ ho hu.
  have ht : Σ ;;; Γ |- tConst kc u : (cst_type cb)@[u] by exact (type_Const _ _ _ _ _ hw hd hc).
  split.
  - rewrite -he. exact (conv_delta typing Σ Γ kc cb b hd u ht hb).
  - pose proof (on_declared_constant wfΣ hd) as hon.
    destruct hon as [hon _]. rewrite hb in hon. cbn in hon.
    have hty := unlift_TermTyp hon.
    pose proof (proj1 (andb_prop _ _ (typing_wf_universes (Σ := (Σ.1, cst_universes cb)) wfΣ hty))) as hwb.
    have hlook : lookup_env Σ.1 kc = Some (ConstantDecl cb) by (rewrite -hlk; exact hl).
    refine (wf_universes_inst (Σ := Σ) (cst_universes cb) b u wfΣ (weaken_lookup_on_global_env' Σ.1 _ _ wfΣ hlook) _ hwb).
    exact (consistent_instance_ext_wf _ _ _ hc).
Qed.

Lemma mvp_conv_sub_sound Γ tr ty a a'
  (IH : forall Γ Ty T B, mvp_conv_trb Γ tr Ty T B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
        (T = B) + convSpec0 typing Σ Γ T B Ty) :
  (if a == a' then mvp_check_app lk oki Γ a ty else mvp_conv_trb Γ tr ty a a') ->
  wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ a' -> convSpec0 typing Σ Γ a a' ty.
Proof.
  destruct (a == a') eqn:e.
  - apply eqb_eq in e. subst a'. intros hc hw hu _. apply conv_Refl.
    exact (mvp_check_app_sound lk oki Σ hlk hoki Γ a ty hc hw hu).
  - intros hc hw hu hu'. destruct (IH Γ ty a a' hc hw hu hu') as [e'|c]; [|exact c].
    subst a'. rewrite eqb_refl in e. discriminate.
Qed.

Lemma mvp_conv_args_sound Γ (hw : wf_local Σ Γ) trs :
  All (fun tr => forall Γ Ty T B, mvp_conv_trb Γ tr Ty T B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
        (T = B) + convSpec0 typing Σ Γ T B Ty) trs ->
  forall args args' Δ, mvp_conv_args (mvp_check_app lk oki Γ) (mvp_conv_trb Γ) trs args args' Δ ->
  forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ args args' Δ.
Proof.
  intros X. induction X as [|tr trs htr _ IH]; intros args args' Δ.
  - destruct args, args', Δ; cbn; try discriminate. intros. constructor.
  - destruct args as [|a args], args' as [|a' args'], Δ as [|[na [b|] ty s] Δ]; cbn; try discriminate.
    move=> /andP [hc hr] /andP [hu hus] /andP [hu' hus'].
    constructor.
    + exact (mvp_conv_sub_sound Γ tr ty a a' htr hc hw hu hu').
    + exact (IH _ _ _ hr hus hus').
Qed.

Theorem mvp_conv_trb_sound tr : forall Γ Ty T B, mvp_conv_trb Γ tr Ty T B -> wf_local Σ Γ ->
  wf_universes Σ T -> wf_universes Σ B -> (T = B) + convSpec0 typing Σ Γ T B Ty.
Proof.
  induction tr as [|tr IH|tr IH|trs tr IHs _|trA trB trf tra tr IHA IHB IHf IHa _] using mvp_ctrace_rect';
    intros Γ Ty T B.
  - cbn. intros e _ _ _. left. now apply eqb_eq in e.
  - rewrite /mvp_conv_trb. cbn [mvp_conv_trb_gen]. destruct (mvp_delta_head Ty T) as [T'|] eqn:hT; [|discriminate]. intros h hw hu hb.
    destruct (mvp_delta_head_sound Γ Ty T T' hT hw hu) as [c1 hu'].
    destruct (IH Γ Ty T' B h hw hu' hb) as [<-|c2]; right; [exact c1|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c1 c2).
  - rewrite /mvp_conv_trb. cbn [mvp_conv_trb_gen]. destruct (mvp_delta_head Ty B) as [B'|] eqn:hB; [|discriminate]. intros h hw hu hb.
    destruct (mvp_delta_head_sound Γ Ty B B' hB hw hb) as [c1 hb'].
    have c1' := conv_Sym typing Σ Γ _ _ _ c1.
    destruct (IH Γ Ty T B' h hw hu hb') as [->|c2]; right; [exact c1'|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c2 c1').
  - rewrite /mvp_conv_trb. cbn [mvp_conv_trb_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_conv_stepb].
    destruct T as [| | | | | | | | | |ind u args| | | | | | | |]; try discriminate.
    destruct B as [| | | | | | | | | |ind' u' args'| | | | | | | |]; try discriminate.
    move=> /andP [/andP [ei eu]]. apply eqb_eq in ei. apply eqb_eq in eu. subst ind' u'.
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    move=> /andP [/andP [ho eT] hargs] hw hu hu'. apply eqb_eq in eT.
    cbn in hu, hu'. move/andP: hu => [hui hua]. move/andP: hu' => [_ hua'].
    have decl : declared_inductive Σ ind mdecl idecl.
    { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rewrite /lookup_env in e; rewrite -e; exact hl|exact hb]. }
    have hc := hoki _ _ ho hui.
    right. rewrite -eT.
    refine (conv_Ind typing Σ Γ ind u u args args' mdecl idecl hw decl hc hc _ _).
    + reflexivity.
    + exact (mvp_conv_args_sound Γ hw trs IHs _ _ _ hargs hua hua').
  - rewrite /mvp_conv_trb. cbn [mvp_conv_trb_gen]. destruct tr; [|discriminate]. cbn [is_nil andb mvp_conv_stepb].
    destruct T as [| | | | | | | |na sA sB A Bc f a| | | | | | | | | |]; try discriminate.
    destruct B as [| | | | | | | |na' sA' sB' A' Bc' f' a'| | | | | | | | | |]; try discriminate.
    cbv zeta.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [en esA] esB] er] hcA] hA] hB] hf] ha] eT] hw hu hu'.
    apply eqb_eq in en. apply eqb_eq in esA. apply eqb_eq in esB. apply eqb_eq in er. apply eqb_eq in eT.
    subst na' sA' sB'.
    cbn in hu, hu'. move/and5P: hu => [husA husB huA huB /andP [huf hua]].
    move/and5P: hu' => [_ _ huA' huB' /andP [huf' hua']].
    have tA : Σ ;;; Γ |- A : tSort sA := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ A _ hcA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have hw' : wf_local Σ (Γ ,, vass na sA A) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have cA : convSpec0 typing Σ Γ A A' (tSort sA).
    { destruct (A == A') eqn:e.
      - apply eqb_eq in e. subst A'. exact (conv_Refl typing Σ Γ _ _ tA).
      - destruct (IHA Γ _ A A' hA hw huA huA') as [e'|c]; [|exact c]. subst A'. rewrite eqb_refl in e. discriminate. }
    have cB := mvp_conv_sub_sound _ trB _ Bc Bc' IHB hB hw' huB huB'.
    have cf0 := mvp_conv_sub_sound _ trf _ f f' IHf hf hw huf huf'.
    have ca := mvp_conv_sub_sound _ tra _ a a' IHa ha hw hua hua'.
    right. rewrite -eT.
    refine (conv_App typing Σ Γ na na f f' a a' A A' Bc Bc' sA sA sB sB _ _ _ _ _ lA cA cB cf0 ca).
    + reflexivity.
    + reflexivity.
    + now apply/wf_sort_reflect.
    + reflexivity.
    + now apply/wf_sort_reflect.
Qed.

(** What the checks ask of an oracle: a term typed at [T] is typed at the
    sorted [B] (E2 stage 2; before, an oracle had to give equality or a
    conversion, which is [mvp_cv_conv_sound] and implies this). *)
Definition mvp_cv_sound (cv : context -> Sort.t -> term -> term -> bool) : Type :=
  forall Γ s T B, cv Γ s T B -> wf_local Σ Γ ->
  forall t, Σ ;;; Γ |- t : T -> Σ ;;; Γ |- B : tSort s -> Σ ;;; Γ |- t : B.

Definition mvp_cv_conv_sound (cv : context -> Sort.t -> term -> term -> bool) : Type :=
  forall Γ s T B, cv Γ s T B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
  (T = B) + convSpec0 typing Σ Γ T B (tSort s).

Lemma mvp_cv_sound_of_conv cv : mvp_cv_conv_sound cv -> mvp_cv_sound cv.
Proof.
  intros hcv Γ s T B hc hw t t0 tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  pose proof (proj1 (andb_prop _ _ (typing_wf_universes wfΣ tB))) as hu1.
  destruct (hcv Γ s T B hc hw hu0 hu1) as [<-|c]; [exact t0|].
  exact (type_Conv _ _ _ _ _ _ t0 tB c).
Qed.

Lemma mvp_cv_none_sound : mvp_cv_sound mvp_cv_none.
Proof. intros Γ s T B h. discriminate. Qed.

Lemma mvp_cv_table_conv_sound tbl : mvp_cv_conv_sound (mvp_cv_table tbl).
Proof.
  intros Γ s T B. rewrite /mvp_cv_table. induction tbl as [|e tbl IH]; cbn; [discriminate|].
  destruct (mvp_conv_trb Γ e.2.2 (tSort s) T B) eqn:h; [intros _; exact (mvp_conv_trb_sound _ Γ _ T B h)|].
  rewrite andb_false_r. exact IH.
Qed.

Lemma mvp_cv_table_sound tbl : mvp_cv_sound (mvp_cv_table tbl).
Proof. exact (mvp_cv_sound_of_conv _ (mvp_cv_table_conv_sound tbl)). Qed.

Lemma mvp_cv_delta_conv_sound decls : mvp_cv_conv_sound (mvp_cv_delta decls).
Proof. intros Γ s T B h. exact (mvp_conv_trb_sound _ Γ _ T B h). Qed.

Lemma mvp_cv_delta_sound decls : mvp_cv_sound (mvp_cv_delta decls).
Proof. exact (mvp_cv_sound_of_conv _ (mvp_cv_delta_conv_sound decls)). Qed.

Lemma mvp_cv_cong_conv_sound decls : mvp_cv_conv_sound (mvp_cv_cong decls).
Proof.
  intros Γ s T B. rewrite /mvp_cv_cong. destruct (mvp_cv_delta decls Γ s T B) eqn:h.
  - intros _. exact (mvp_cv_delta_conv_sound decls Γ s T B h).
  - cbn. intros h'. exact (mvp_conv_trb_sound _ Γ _ T B h').
Qed.

Lemma mvp_cv_cong_sound decls : mvp_cv_sound (mvp_cv_cong decls).
Proof. exact (mvp_cv_sound_of_conv _ (mvp_cv_cong_conv_sound decls)). Qed.

(** E2 stage 2: lowering and raising along the outer lifts of a sorted type. *)
Lemma mvp_up_lower Γ t T : forall S, Σ ;;; Γ |- T : S -> Σ ;;; Γ |- t : T -> Σ ;;; Γ |- t : mvp_up_strip T.
Proof.
  induction T; intros S hT ht; try exact ht.
  cbn. destruct (inversion_tUp hT) as [hA [hs' hle]].
  exact (IHT _ hA (type_Lower _ _ _ _ _ _ ht hA hs' hle)).
Qed.

Lemma mvp_up_raise Γ t B : forall S, Σ ;;; Γ |- B : S -> Σ ;;; Γ |- t : mvp_up_strip B -> Σ ;;; Γ |- t : B.
Proof.
  induction B; intros S hB ht; try exact ht.
  cbn in ht. destruct (inversion_tUp hB) as [hA [hs' hle]].
  exact (type_Raise _ _ _ _ _ _ (IHB _ hA ht) hA hs' hle).
Qed.

Lemma mvp_cv_lift_sound : mvp_cv_sound mvp_cv_lift.
Proof.
  intros Γ s T B. rewrite /mvp_cv_lift.
  move=> /andP [/andP [_ hs] hi] hw t t0 tB.
  apply eqb_eq in hs.
  apply (mvp_up_raise Γ t B _ tB). rewrite -hs.
  destruct (mvp_isup T) eqn:eT.
  - destruct (mvp_infer_app lk oki Γ T) as [S|] eqn:hT; [|discriminate].
    pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
    have tT : Σ ;;; Γ |- T : S := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hT hw hu0.
    exact (mvp_up_lower Γ t T _ tT t0).
  - have e : mvp_up_strip T = T by (destruct T; try reflexivity; discriminate).
    rewrite e. exact t0.
Qed.

(** Gate gap (d1): equality up to binder names is [eq_term], and two terms
    typed at one type and related by [eq_term] are convertible. *)
Lemma mvp_alpha_eq X : forall Y, mvp_alpha_eqb X Y ->
  PCUICEquality.eq_term empty_global_env Σ X Y.
Proof.
  induction X; intros Y; cbn [mvp_alpha_eqb];
    (lazymatch goal with |- is_true ((?a == ?b) || _) -> _ =>
       destruct (a == b) eqn:e; [apply eqb_eq in e; subst; intros _; reflexivity|clear e] end);
    cbn [orb]; try discriminate; destruct Y; try discriminate.
  - move=> /andP [/andP [/andP [/andP [e1 e2] e3] hA] hB].
    apply eqb_eq in e1, e2, e3. subst.
    constructor; first [reflexivity | exact e3 | exact (IHX1 _ hA) | exact (IHX2 _ hB)].
  - move=> /andP [/andP [/andP [/andP [/andP [e1 e2] e3] hA] hB] hb].
    apply eqb_eq in e1, e2, e3. subst.
    constructor; first [reflexivity | exact e3 | exact (IHX1 _ hA) | exact (IHX2 _ hB) | exact (IHX3 _ hb)].
Qed.

Lemma mvp_cv_alpha_sound : mvp_cv_sound mvp_cv_alpha.
Proof.
  intros Γ s T B. rewrite /mvp_cv_alpha.
  move=> /andP [/andP [_ he] hT] hw t t0 tB.
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT : Σ ;;; Γ |- T : tSort s := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ T _ hT hw hu0.
  refine (type_Conv _ _ _ _ _ _ t0 tB _).
  exact (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣ) tT tB (mvp_alpha_eq T B he)).
Qed.

Lemma mvp_cv_ext_s2_sound decls : mvp_cv_sound (mvp_cv_ext_s2 decls).
Proof.
  intros Γ s T B. rewrite /mvp_cv_ext_s2. destruct (mvp_cv_cong decls Γ s T B) eqn:h.
  - intros _. exact (mvp_cv_cong_sound decls Γ s T B h).
  - destruct (mvp_cv_table mvp_tbl Γ s T B) eqn:h'.
    + intros _. exact (mvp_cv_table_sound mvp_tbl Γ s T B h').
    + cbn. exact (mvp_cv_lift_sound Γ s T B).
Qed.

Lemma mvp_cv_ext_s3_sound decls : mvp_cv_sound (mvp_cv_ext_s3 decls).
Proof.
  intros Γ s T B. rewrite /mvp_cv_ext_s3 -/(mvp_cv_ext_s2 decls Γ s T B).
  destruct (mvp_cv_ext_s2 decls Γ s T B) eqn:h.
  - intros _. exact (mvp_cv_ext_s2_sound decls Γ s T B h).
  - cbn. exact (mvp_cv_alpha_sound Γ s T B).
Qed.

(** Gate gap (d1b): the β step, by [conv_beta]. *)
Lemma mvp_cv_beta_sound : mvp_cv_sound mvp_cv_beta.
Proof.
  intros Γ s T B. rewrite /mvp_cv_beta.
  destruct mvp_extb; [|discriminate]. cbn [andb].
  destruct B; try discriminate.
  lazymatch goal with |- is_true (match ?f with _ => _ end) -> _ => destruct f; try discriminate end.
  lazymatch goal with
  | |- is_true ((_ == ?b {0 := ?x}) && (?C {0 := _} == _) && mvp_check_app _ _ (_ ,, vass ?n ?s1 ?D) _ _) -> _ =>
    set (xbd := b); set (xar := x); set (xBc := C); set (xna := n); set (xsA := s1); set (xA := D)
  end.
  move=> /andP [/andP [e1 e2] hb] hw t t0 tB.
  apply eqb_eq in e1, e2. subst T.
  pose proof (proj1 (andb_prop _ _ (typing_wf_universes wfΣ tB))) as hu.
  destruct (PCUICAlphaAdmissible.inversion_tApp tB) as (hj & hBc & hf & ha).
  have hw' : wf_local Σ (Γ ,, vass xna xsA xA) by (apply All_local_env_snoc; [exact hw|exact hj]).
  have hub : wf_universes Σ xbd.
  { cbn in hu. move/and5P: hu => [_ _ _ _ /andP [huf _]].
    cbn in huf. move/and5P: huf => [_ _ _ _ hub]. exact hub. }
  have tb := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ xbd xBc hb hw' hub.
  refine (type_Conv _ _ _ _ _ _ t0 tB _). rewrite -e2.
  apply conv_Sym. exact (conv_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hBc tb ha hf).
Qed.

Lemma mvp_cv_ext_s4_sound decls : mvp_cv_sound (mvp_cv_ext_s4 decls).
Proof.
  intros Γ s T B. rewrite /mvp_cv_ext_s4 -/(mvp_cv_ext_s3 decls Γ s T B).
  destruct (mvp_cv_ext_s3 decls Γ s T B) eqn:h.
  - intros _. exact (mvp_cv_ext_s3_sound decls Γ s T B h).
  - cbn. exact (mvp_cv_beta_sound Γ s T B).
Qed.

(** Step 2b: the structural comparison. *)
Lemma mvp_dbeta_head_sound Γ Ty B B' : mvp_dbeta_head Γ Ty B = Some B' -> wf_local Σ Γ -> wf_universes Σ B ->
  convSpec0 typing Σ Γ B B' Ty × wf_universes Σ B'.
Proof.
  destruct B as [| | | | | | | |na sA sB A Bc f a| | | | | | | | | |]; cbn [mvp_dbeta_head]; try discriminate.
  destruct f as [| | | | | | | | |c u| | | | | | | | |]; try discriminate.
  destruct (mvp_delta_head _ _) as [L|] eqn:hd; [|discriminate].
  destruct L as [| | | | | |na' sA' sB' A' B'0 t| | | | | | | | | | | |]; try discriminate.
  lazymatch goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  intros [= <-] hw hu.
  move/andP: hc => [/andP [/andP [/andP [/andP [/andP [en esA] esB] eA] eB] ha] eT].
  apply eqb_eq in en. apply eqb_eq in esA. apply eqb_eq in esB. apply eqb_eq in eA. apply eqb_eq in eB.
  apply eqb_eq in eT. subst na' sA' sB' A' B'0.
  cbn in hu. move/and5P: hu => [husA husB huA huB /andP [huf hua]].
  have ta : Σ ;;; Γ |- a : A := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ a A ha hw hua.
  (* the constant and its body at the annotated product *)
  move: hd. cbn [mvp_delta_head].
  destruct (lk c) as [[cb|]|] eqn:hl; try discriminate.
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
  destruct (oki _ _) eqn:ho; [|discriminate]. cbn.
  destruct (_ == _) eqn:he; [|discriminate]. apply eqb_eq in he.
  intros [= eb].
  have hd : declared_constant Σ c cb.
  { apply lookup_global_Some_if_In. have e := hlk c. rewrite /lookup_env in e. rewrite -e. exact hl. }
  have hc := hoki _ _ ho huf.
  have ht : Σ ;;; Γ |- tConst c u : (cst_type cb)@[u] by exact (type_Const _ _ _ _ _ hw hd hc).
  pose proof (conv_delta typing Σ Γ c cb b hd u ht hb) as c1.
  destruct (conv_boundary_delta (wfΣ := wfΣ) hd ht hb) as [_ tl].
  rewrite he in c1, tl, ht. rewrite eb in c1, tl.
  destruct (PCUICAlphaAdmissible.inversion_tLambda tl) as (lA & tBc & tt).
  have tA : Σ ;;; Γ |- A : tSort sA.
  { destruct lA as [_ [sx [hty hs]]]. cbn in hs. destruct hs as [e _]. cbn in e. destruct e as [e _]. subst sx. exact hty. }
  have cf0 : convSpec0 typing Σ Γ (tApp na sA sB A Bc (tConst c u) a) (tApp na sA sB A Bc (tLambda na sA sB A Bc t) a) (Bc {0 := a}).
  { refine (conv_App typing Σ Γ na na _ _ a a A A Bc Bc sA sA sB sB _ _ _ _ _ lA
      (conv_Refl typing Σ Γ _ _ tA) (conv_Refl typing Σ _ _ _ tBc) c1 (conv_Refl typing Σ Γ _ _ ta)).
    - reflexivity.
    - reflexivity.
    - now apply/wf_sort_reflect.
    - reflexivity.
    - now apply/wf_sort_reflect. }
  pose proof (conv_beta typing Σ Γ na A t a Bc sA sB na A Bc sA sB lA tBc tt ta tl) as cb0.
  split.
  - rewrite -eT. exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) cf0 cb0).
  - exact (proj1 (andb_prop _ _ (typing_wf_universes wfΣ (substitution0 tt ta)))).
Qed.

Lemma mvp_xconv_args_sound Γ (hw : wf_local Σ Γ) args :
  All (fun a => forall Γ Ty B, mvp_xcv a Γ Ty B -> wf_local Σ Γ -> wf_universes Σ a -> wf_universes Σ B ->
        (a = B) + convSpec0 typing Σ Γ a B Ty) args ->
  forall args' Δ, mvp_xconv_args (mvp_check_app lk oki Γ) (fun a ty a' => mvp_xcv a Γ ty a') args args' Δ ->
  forallb (wf_universes Σ) args -> forallb (wf_universes Σ) args' ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ args args' Δ.
Proof.
  intros X. induction X as [|a args ha _ IH]; intros args' Δ.
  - destruct args', Δ; cbn; try discriminate. intros. constructor.
  - destruct args' as [|a' args'], Δ as [|[na [b|] ty s] Δ]; cbn; try discriminate.
    move=> /andP [hc hr] /andP [hu hus] /andP [hu' hus'].
    constructor.
    + destruct (a == a') eqn:e.
      * apply eqb_eq in e. subst a'. apply conv_Refl.
        exact (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ a ty hc hw hu).
      * destruct (ha Γ ty a' hc hw hu hu') as [e'|c]; [|exact c].
        subst a'. rewrite eqb_refl in e. discriminate.
    + exact (IH _ _ hr hus hus').
Qed.

Theorem mvp_xcv_sound T : forall Γ Ty B, mvp_xcv T Γ Ty B -> wf_local Σ Γ ->
  wf_universes Σ T -> wf_universes Σ B -> (T = B) + convSpec0 typing Σ Γ T B Ty.
Proof.
  have red : forall Γ Ty T B, wf_local Σ Γ -> wf_universes Σ B ->
    (wf_universes Σ (mvp_dbeta_red Γ Ty B) -> (T = mvp_dbeta_red Γ Ty B) + convSpec0 typing Σ Γ T (mvp_dbeta_red Γ Ty B) Ty) ->
    (T = B) + convSpec0 typing Σ Γ T B Ty.
  { intros Γ Ty T0 B hw hb. rewrite /mvp_dbeta_red.
    destruct (mvp_dbeta_head Γ Ty B) as [B'|] eqn:hd; [|intros h; exact (h hb)].
    destruct (mvp_dbeta_head_sound Γ Ty B B' hd hw hb) as [c1 hb'].
    have c1' := conv_Sym typing Σ Γ _ _ _ c1.
    intros h. destruct (h hb') as [->|c2]; right; [exact c1'|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c2 c1'). }
  induction T using term_forall_list_ind; intros Γ Ty B; cbn [mvp_xcv];
    (destruct (_ == B) eqn:e0; [intros _ _ _ _; left; now apply eqb_eq in e0|]); cbn [orb];
    intros h hw hu hb; apply (red Γ Ty _ B hw hb); intros hb1; move: h;
    (destruct (_ == mvp_dbeta_red Γ Ty B) eqn:e1; [intros _; left; now apply eqb_eq in e1|]); cbn [orb];
    try discriminate.
  - (* lambda, by [conv_Lambda]; the type is moved to [Ty] by [conv_Prod] *)
    destruct (mvp_dbeta_red Γ Ty B) as [| | | | | |na' s1' s2' A' Bc' t'| | | | | | | | | | | |]; try discriminate.
    cbv zeta.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [er es1] es2] eA] eB] erel] hcA] hcB] hne] hx] hTy].
    apply eqb_eq in er. apply eqb_eq in es1. apply eqb_eq in es2. apply eqb_eq in eA. apply eqb_eq in eB.
    apply eqb_eq in erel. subst s1' s2' A' Bc'.
    cbn in hu, hb1. move/and5P: hu => [hus1 hus2 huA huB hut]. move/and5P: hb1 => [_ _ _ _ hut'].
    have tA : Σ ;;; Γ |- T1 : tSort sA := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ T1 _ hcA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s n T1 sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact erel]. }
    have hw' : wf_local Σ (Γ ,, vass n sA T1) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have tB : Σ ;;; Γ ,, vass n sA T1 |- T2 : tSort sB
      := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ T2 _ hcB hw' huB.
    destruct (IHT3 _ _ _ hx hw' hut hut') as [e|ct]; [subst t'; rewrite eqb_refl in hne; discriminate|].
    have cl : convSpec0 typing Σ Γ (tLambda n sA sB T1 T2 T3) (tLambda na' sA sB T1 T2 t') (tProd n sA sB T1 T2).
    { refine (conv_Lambda typing Σ Γ n na' T1 T1 T2 T2 sA sA sB sB T3 t' er _ _ _ _ lA
        (conv_Refl typing Σ Γ _ _ tA) (conv_Refl typing Σ _ _ _ tB) ct).
      - reflexivity.
      - now apply/wf_sort_reflect.
      - reflexivity.
      - now apply/wf_sort_reflect. }
    right.
    destruct Ty as [| | | | |na0 s10 s20 A0 B0| | | | | | | | | | | | |]; try discriminate.
    move/andP: hTy => [/andP [/andP [/andP [/andP [er0 e1'] e2'] e3'] e4'] hcB0].
    apply eqb_eq in er0. apply eqb_eq in e1'. apply eqb_eq in e2'. apply eqb_eq in e3'. apply eqb_eq in e4'.
    subst s10 s20 A0 B0.
    have lA0 : lift_typing typing Σ Γ (j_vass_s na0 T1 sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|]. rewrite er0. exact erel. }
    have hw0 : wf_local Σ (Γ ,, vass na0 sA T1) by (apply All_local_env_snoc; [exact hw|exact lA0]).
    have tB0 : Σ ;;; Γ ,, vass na0 sA T1 |- T2 : tSort sB
      := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ T2 _ hcB0 hw0 huB.
    pose proof (type_Prod _ _ _ _ _ _ _ lA0 tB0) as tTy.
    have cP : convSpec0 typing Σ Γ (tProd n sA sB T1 T2) (tProd na0 sA sB T1 T2) (tSort (Sort.sort_of_product sA sB)).
    { refine (conv_Prod typing Σ Γ n na0 T1 T1 T2 T2 sA sA sB sB _ _ _ _ _ lA
        (conv_Refl typing Σ Γ _ _ tA) (conv_Refl typing Σ _ _ _ tB)).
      - symmetry. exact er0.
      - reflexivity.
      - now apply/wf_sort_reflect.
      - reflexivity.
      - now apply/wf_sort_reflect. }
    exact (conv_Conv typing Σ Γ _ _ _ _ _ cl tTy cP).
  - (* inductive at one universe instance, by [conv_Ind] *)
    destruct (mvp_dbeta_red Γ Ty B) as [| | | | | | | | | |ind' u' args'| | | | | | | |]; try discriminate.
    move=> /andP [/andP [ei eu]]. apply eqb_eq in ei. apply eqb_eq in eu. subst ind' u'.
    destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
    move=> /andP [/andP [ho eT] hargs]. apply eqb_eq in eT.
    cbn in hu, hb1. move/andP: hu => [hui hua]. move/andP: hb1 => [_ hua'].
    have decl : declared_inductive Σ i mdecl idecl.
    { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rewrite /lookup_env in e; rewrite -e; exact hl|exact hbd]. }
    have hc := hoki _ _ ho hui.
    right. rewrite -eT.
    refine (conv_Ind typing Σ Γ i u u args args' mdecl idecl hw decl hc hc _ _).
    + reflexivity.
    + exact (mvp_xconv_args_sound Γ hw args X _ _ hargs hua hua').
  - (* stacked lift, by [conv_up_up] *)
    destruct (mvp_dbeta_red Γ Ty B) as [| | | |s1 s3 Y| | | | | | | | | | | | | |]; try discriminate.
    destruct Y as [| | | |s0 s0' A'| | | | | | | | | | | | | |]; try discriminate.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [e_0 e_1] e_2] e_3] hu1] hu2] hcA] eT].
    apply eqb_eq in e_0. apply eqb_eq in e_1. apply eqb_eq in e_2. apply eqb_eq in e_3. apply eqb_eq in eT.
    subst s0 s0' s3 A'.
    cbn in hu, hb1. move/andP: hu => [/andP [hs hs'] huA]. move/andP: hb1 => [/andP [hs1 _] _].
    have tA : Σ ;;; Γ |- T : tSort s := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ T _ hcA hw huA.
    right. rewrite -eT. refine (conv_Sym typing Σ Γ _ _ _ _).
    refine (conv_up_up typing Σ Γ T s s1 s' tA _ _ (mvp_up_sound_ext Σ hup _ _ hu1) (mvp_up_sound_ext Σ hup _ _ hu2)).
    + now apply/wf_sort_reflect.
    + now apply/wf_sort_reflect.
Qed.

Lemma mvp_cv_xcv_sound : mvp_cv_sound mvp_cv_xcv.
Proof.
  apply mvp_cv_sound_of_conv. intros Γ s T B. rewrite /mvp_cv_xcv.
  move=> /andP [_ h]. exact (mvp_xcv_sound T Γ _ B h).
Qed.

Lemma mvp_varb_sound v : forall u u', mvp_varb v u u' -> PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u'.
Proof.
  induction v as [|x v IH]; [intros [|a u] [|a' u']; cbn; try discriminate; intros _; constructor|].
  intros [|a u] [|a' u']; destruct x; cbn; try discriminate.
  - intros h. constructor; [exact I|exact (IH _ _ h)].
  - move/andP => [e h]. apply eqb_eq in e. subst a'. constructor; [cbn; reflexivity|exact (IH _ _ h)].
  - move/andP => [e h]. apply eqb_eq in e. subst a'. constructor; [cbn; reflexivity|exact (IH _ _ h)].
Qed.

Lemma mvp_up_shapeb_sound args : forall args', forallb2 mvp_up_shapeb args args' -> All2 up_shape args args'.
Proof.
  induction args as [|a args IH]; intros [|a' args']; cbn; try discriminate.
  - intros _. constructor.
  - move/andP => [h hs]. constructor; [|exact (IH _ hs)].
    rewrite /mvp_up_shapeb in h. destruct (a == a') eqn:e; [apply eqb_eq in e; subst a'; constructor|].
    cbn in h. destruct a'; try discriminate; apply eqb_eq in h; subst; constructor.
Qed.

Lemma mvp_cv_upind_sound : mvp_cv_sound mvp_cv_upind.
Proof.
  intros Γ s T B. rewrite /mvp_cv_upind.
  move=> /andP [_ h] hw t t0 tB.
  destruct T as [| | | | | | | | | |i u args| | | | | | | |]; try discriminate.
  destruct B as [| | | | | | | | | |i' u' args'| | | | | | | |]; try discriminate.
  move/andP: h => [ei h]. apply eqb_eq in ei. subst i'.
  destruct (lk (inductive_mind i)) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind i)) as [idecl|] eqn:hbd; [|discriminate].
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  move/andP: h => [/andP [/andP [/andP [/andP [hmov hv] hsh] es] hup1] hc].
  apply eqb_eq in es. injection es as es. subst s.
  have decl : declared_inductive Σ i mdecl idecl.
  { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind i); rewrite /lookup_env in e; rewrite -e; exact hl|exact hbd]. }
  pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
  have tT := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ _ _ hc hw hu0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tT) as [m1 [i1 [_ [hd1 [hc1 hinst1]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd1) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  destruct (PCUICAlphaAdmissible.inversion_tInd tB) as [m2 [i2 [_ [hd2 [hc2 hinst2]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd2) (declared_inductive_to_gen (wfΣ := wfΣ) decl)) as [<- <-].
  pose proof (typing_wf_sort wfΣ tB) as hws.
  pose proof (mvp_up_sound_ext Σ hup _ _ hup1) as hle.
  refine (type_Conv _ _ _ _ _ _ (type_Raise _ _ _ _ _ _ t0 tT hws hle) tB _).
  refine (conv_up_Ind typing Σ Γ i u u' args args' mdecl idecl v _ hw decl ev hmov hc1 hc2
    (mvp_varb_sound v u u' hv) hinst1 hinst2 (mvp_up_shapeb_sound args args' hsh) hws hle _).
  reflexivity.
Qed.

Lemma mvp_cv_ext_sound decls : mvp_cv_sound (mvp_cv_ext decls).
Proof.
  intros Γ s T B. rewrite mvp_cv_ext_orb -/(mvp_cv_ext_s4 decls Γ s T B).
  destruct (mvp_cv_ext_s4 decls Γ s T B) eqn:h.
  - intros _. exact (mvp_cv_ext_s4_sound decls Γ s T B h).
  - cbn [orb]. destruct (mvp_cv_xcv Γ s T B) eqn:hx.
    + intros _. exact (mvp_cv_xcv_sound Γ s T B hx).
    + exact (mvp_cv_upind_sound Γ s T B).
Qed.

Theorem mvp_inst_check_cv_sound cv (hcv : mvp_cv_sound cv) Γ ts Δ : mvp_inst_check_cv cv Γ ts Δ -> wf_local Σ Γ ->
  forallb (wf_universes Σ) ts -> forallb (fun d => wf_universes Σ d.(decl_type)) Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|[na [b|] T s] Δ]; cbn; try easy.
  { intros. constructor. }
  destruct mvp_infer_app as [[]|] eqn:hT; try discriminate.
  move=> /andP [hc hr] hw /andP [hut huts] /andP [huT huΔ].
  lazymatch type of hT with _ = Some (tSort ?s') => set (s0 := s') in * end.
  have tT : Σ ;;; Γ |- T : tSort s0 := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) T Γ _ hT hw huT.
  have tt' : Σ ;;; Γ |- t : T.
  { destruct (mvp_check_app lk oki Γ t T) eqn:hca;
      [exact (mvp_check_app_sound lk oki Σ hlk hoki Γ t T hca hw hut)|].
    move: hc. rewrite /= /mvp_check_cv. destruct (mvp_infer_app lk oki Γ t) as [T0|] eqn:ht; [|discriminate].
    intros hc. have t0 := mvp_infer_app_sound lk oki Σ hlk hoki (hup := hup) t Γ _ ht hw hut.
    exact (hcv Γ s0 T0 T hc hw t t0 tT). }
  constructor.
  - split; [exact tt'|]. exists s0. split; [exact tT|]. constructor. now split.
  - apply IH; [exact hr|exact hw|exact huts|].
    rewrite /subst_telescope. apply forallb_forall. intros d hd.
    apply In_nth_error in hd as [i hi]. rewrite nth_error_mapi in hi.
    destruct (nth_error Δ i) as [d'|] eqn:hd'; [|discriminate]. injection hi as <-.
    cbn [decl_type map_decl]. rewrite -/(wf_universes _ _) wf_universes_subst; [now constructor|].
    move/forallb_forall: huΔ. apply. exact (nth_error_In _ _ hd').
Qed.

(** *** Soundness of the inference with conversion *)
Lemma mvp_cmp_cv_sound cv (hcv : mvp_cv_sound cv) Γ s t T B : mvp_cmp_cv cv Γ s T B -> wf_local Σ Γ ->
  Σ ;;; Γ |- t : T -> Σ ;;; Γ |- B : tSort s -> Σ ;;; Γ |- t : B.
Proof.
  rewrite /mvp_cmp_cv. intros hc hw t0 tB.
  destruct (T == B) eqn:e; [apply eqb_eq in e; subst T; exact t0|]. cbn in hc.
  exact (hcv Γ s T B hc hw t t0 tB).
Qed.

(** The loop over a telescope: the entry's type is sorted at its recorded
    sort because the whole telescope is well formed over [Γ], and stays so
    after the substitution of a typed argument. *)
Lemma mvp_inst_loop_sound cv (hcv : mvp_cv_sound cv) Γ (hw : wf_local Σ Γ) args :
  All (fun t => forall Γ T, mvp_infer_cv cv Γ t = Some T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T) args ->
  forallb (wf_universes Σ) args ->
  forall Δ0, wf_local Σ (Γ ,,, Δ0) ->
  mvp_inst_loop (mvp_infer_cv cv Γ) (mvp_cmp_cv cv Γ) args (List.rev Δ0) ->
  ctx_inst (typing Σ) Γ args (List.rev Δ0).
Proof.
  intros X. induction X as [|a l ha hl IH]; intros hua Δ0 hwΔ hin.
  - destruct (List.rev Δ0); [constructor|discriminate].
  - cbn in hua. move/andP: hua => [hua hual].
    destruct (List.rev Δ0) as [|d Δ'] eqn:eΔ; [discriminate|].
    have e0 : Δ0 = List.rev Δ' ++ [d].
    { rewrite -(List.rev_involutive Δ0) eΔ. reflexivity. }
    subst Δ0. clear eΔ. cbn in hin.
    destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
    destruct (mvp_infer_cv cv Γ a) as [Ta|] eqn:ha'; [|discriminate].
    move/andP: hin => [hc hin].
    have hwd : wf_local Σ (Γ ,,, [vass na s ty] ,,, List.rev Δ').
    { move: hwΔ. rewrite /app_context -app_assoc. exact. }
    have hwd0 := (All_local_env_app_inv hwd).1.
    have tty : Σ ;;; Γ |- ty : tSort s.
    { inversion hwd0 as [|? ? ? ? hΓ hj|]; subst.
      destruct hj as [_ [s' [hs [[es _]]]]]. cbn in es, hs. subst s'. exact hs. }
    have ta : Σ ;;; Γ |- a : ty := mvp_cmp_cv_sound cv hcv Γ s a Ta ty hc hw (ha _ _ ha' hw hua) tty.
    constructor; [exact ta|].
    pose proof (substitution_wf_local (Γ' := [vass na s ty]) (subslet_ass_tip ta) hwd) as hws.
    specialize (IH hual (subst_context [a] 0 (List.rev Δ')) hws).
    rewrite -subst_telescope_subst_context List.rev_involutive in IH. exact (IH hin).
Qed.

Theorem mvp_infer_cv_sound cv (hcv : mvp_cv_sound cv) t : forall Γ T, mvp_infer_cv cv Γ t = Some T -> wf_local Σ Γ ->
  wf_universes Σ t -> Σ ;;; Γ |- t : T.
Proof.
  induction t using term_forall_list_ind; intros Γ T hi hw hu; cbn in hi; try discriminate.
  - destruct (nth_error Γ n) as [d|] eqn:hn; cbn in hi; [|discriminate].
    injection hi as <-. exact (type_Rel _ _ _ _ hw hn).
  - injection hi as <-. apply type_Sort; [exact hw|]. cbn in hu. now apply/wf_sort_reflect.
  - lazymatch goal with |- _ ;;; _ |- tProd ?n ?a ?b ?A ?B : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2 end.
    cbn in hu. move/and4P: hu => [_ _ huA huB].
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cv cv Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_cv cv (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    lazymatch type of hA with _ = Some (tSort ?x) => rename x into s end.
    lazymatch type of hB with _ = Some (tSort ?x) => rename x into s0 end.
    destruct (s == s1) eqn:e1; [|discriminate]. destruct (s0 == s2) eqn:e2; [|discriminate].
    apply eqb_eq in e1, e2. subst s s0.
    injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na t1 s1).
    { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    apply type_Prod; [exact lA|]. apply IHt2; [exact hB| |exact huB].
    apply All_local_env_snoc; [exact hw|exact lA].
  - (* gate gap (d1): the lambda, by [type_Lambda] *)
    lazymatch goal with |- _ ;;; _ |- tLambda ?n ?a ?b ?A ?B ?c : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into A0; rename B into B0; rename c into b0 end.
    cbn in hu. move/and5P: hu => [_ _ huA huB hub].
    destruct mvp_extb; [|discriminate]. cbn [andb] in hi.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cv cv Γ A0) as [TA|] eqn:hA; [|discriminate].
    destruct (mvp_infer_cv cv (Γ ,, vass na s1 A0) B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_cv cv (Γ ,, vass na s1 A0) b0) as [Tb|] eqn:hb; [|discriminate].
    destruct (TA == tSort s1) eqn:e1; [|discriminate]. destruct (TB == tSort s2) eqn:e2; [|discriminate].
    cbn in hi.
    destruct (mvp_cmp_cv cv _ s2 Tb B0) eqn:e3; [|discriminate].
    apply eqb_eq in e1, e2. subst TA TB. injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A0 s1).
    { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have hw' : wf_local Σ (Γ ,, vass na s1 A0) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have tB := IHt2 _ _ hB hw' huB.
    have tb := mvp_cmp_cv_sound cv hcv _ _ b0 Tb _ e3 hw' (IHt3 _ _ hb hw' hub) tB.
    exact (type_Lambda _ _ _ _ _ _ _ _ lA tB tb).
  - lazymatch goal with |- _ ;;; _ |- tApp ?n ?a ?b ?A ?B ?f ?x : _ =>
      rename n into na; rename a into sA; rename b into sB; rename A into A0; rename B into B0;
      rename f into f0; rename x into a0 end.
    cbn in hu. move/and5P: hu => [_ _ huA huB /andP [huf hua]].
    destruct (relevance_of_sort sA == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cv cv Γ A0) as [TA|] eqn:hA; [|discriminate].
    destruct (mvp_infer_cv cv (Γ ,, vass na sA A0) B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_cv cv Γ f0) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_cv cv Γ a0) as [Ta|] eqn:ha; [|discriminate].
    destruct (TA == tSort sA) eqn:e1; [|discriminate]. destruct (TB == tSort sB) eqn:e2; [|discriminate].
    cbn in hi.
    destruct (mvp_cmp_cv cv Γ _ Tf _) eqn:e3; [|discriminate]. destruct (mvp_cmp_cv cv Γ sA Ta A0) eqn:e4; [|discriminate].
    apply eqb_eq in e1, e2. subst TA TB. cbn in hi. injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A0 sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have tB : Σ ;;; Γ ,, vass na sA A0 |- B0 : tSort sB.
    { apply IHt2; [exact hB| |exact huB]. apply All_local_env_snoc; [exact hw|exact lA]. }
    have tP : Σ ;;; Γ |- tProd na sA sB A0 B0 : tSort (Sort.sort_of_product sA sB) := type_Prod _ _ _ _ _ _ _ lA tB.
    have tf := mvp_cmp_cv_sound cv hcv Γ _ f0 Tf _ e3 hw (IHt3 _ _ hf hw huf) tP.
    have ta := mvp_cmp_cv_sound cv hcv Γ _ a0 Ta _ e4 hw (IHt4 _ _ ha hw hua) tA.
    exact (type_App _ _ _ _ _ _ _ _ _ lA tB tf ta).
  - lazymatch goal with |- _ ;;; _ |- tConst ?c _ : _ => rename c into kc end.
    destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
    destruct (oki (cst_universes cb) u) eqn:ho; [|discriminate]. injection hi as <-.
    apply type_Const; [exact hw| |exact (hoki _ _ ho hu)].
    apply lookup_global_Some_if_In. have e := hlk kc. rewrite /lookup_env in e. rewrite -e. exact hl.
  - lazymatch goal with |- _ ;;; _ |- tInd ?i ?v ?l : _ => rename i into ind; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [hui hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (mvp_inst_loop _ _ args _) eqn:hin; [|discriminate]. injection hi as <-.
    have decl : declared_inductive Σ ind mdecl idecl.
    { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rewrite /lookup_env in e; rewrite -e; exact hl|exact hb]. }
    have hc := hoki _ _ ho hui.
    refine (type_Ind _ _ _ _ _ mdecl idecl hw decl hc _).
    exact (mvp_inst_loop_sound cv hcv Γ hw args X hua _ (conv_boundary_ind_telescope hw decl hc).1 hin).
  - lazymatch goal with |- _ ;;; _ |- tConstruct ?i ?k ?v ?l : _ =>
      rename i into ind; rename k into c; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [hui hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:hc; [|discriminate].
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (mvp_inst_loop _ _ args _) eqn:hin; [|discriminate]. injection hi as <-.
    have decl : declared_constructor Σ (ind, c) mdecl idecl cdecl.
    { split; [split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rewrite /lookup_env in e; rewrite -e; exact hl|exact hb]|exact hc]. }
    have hcu := hoki _ _ ho hui.
    refine (type_Construct _ _ _ _ _ _ mdecl idecl cdecl hw decl hcu _).
    exact (mvp_inst_loop_sound cv hcv Γ hw args X hua _ (conv_boundary_cstr_telescope hw decl hcu) hin).
  - (* E2: the lift, by [type_Up] *)
    cbn in hu. move/andP: hu => [/andP [_ hs'] huA].
    destruct (mvp_infer_cv cv Γ t) as [TA|] eqn:hA; [|discriminate].
    destruct (TA == tSort s) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst TA.
    destruct (mvp_upb s s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    apply type_Up; [exact (IHt _ _ hA hw huA)|now apply/wf_sort_reflect|].
    exact (mvp_up_sound_ext Σ hup _ _ e2).
  - (* run 23: the arity lift, by [type_UpA] *)
    cbn in hu. move/andP: hu => [/andP [huT hs'] huf].
    destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | |]; try discriminate.
    destruct (mvp_infer_cv cv Γ t2) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_cv cv Γ (tProd na sA sB A B)) as [[]|] eqn:hT; try discriminate.
    destruct (arity_concl B) as [sc|] eqn:hc; [|discriminate].
    destruct (Tf == _) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst Tf.
    destruct (arity_relevant _) eqn:er; [|discriminate].
    destruct (mvp_upb sc s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    have hws : wf_sort Σ s' by apply/wf_sort_reflect.
    pose proof (IHt1 _ _ hT hw huT) as hTT.
    refine (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (IHt2 _ _ hf hw huf) hTT hc er hws (mvp_up_sound_ext Σ hup _ _ e2) _).
    refine (mvp_arity_up_typed Σ s' _ _ _ hTT _ hws). cbn. by rewrite hc.
Qed.

Theorem mvp_inst_check_cvi_sound cv (hcv : mvp_cv_sound cv) Γ ts Δ : mvp_inst_check_cvi cv Γ ts Δ -> wf_local Σ Γ ->
  forallb (wf_universes Σ) ts -> forallb (fun d => wf_universes Σ d.(decl_type)) Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|[na [b|] T s] Δ]; cbn; try easy.
  { intros. constructor. }
  destruct (mvp_infer_cv cv Γ T) as [[]|] eqn:hT; try discriminate.
  move=> /andP [hc hr] hw /andP [hut huts] /andP [huT huΔ].
  lazymatch type of hT with _ = Some (tSort ?s') => set (s0 := s') in * end.
  have tT : Σ ;;; Γ |- T : tSort s0 := mvp_infer_cv_sound cv hcv T Γ _ hT hw huT.
  have tt' : Σ ;;; Γ |- t : T.
  { move: hc. rewrite /mvp_check_cvi. destruct (mvp_infer_cv cv Γ t) as [T0|] eqn:ht; [|discriminate].
    intros hc. exact (mvp_cmp_cv_sound cv hcv Γ s0 t T0 T hc hw (mvp_infer_cv_sound cv hcv t Γ _ ht hw hut) tT). }
  constructor.
  - split; [exact tt'|]. exists s0. split; [exact tT|]. constructor. now split.
  - apply IH; [exact hr|exact hw|exact huts|].
    rewrite /subst_telescope. apply forallb_forall. intros d hd.
    apply In_nth_error in hd as [i hi]. rewrite nth_error_mapi in hi.
    destruct (nth_error Δ i) as [d'|] eqn:hd'; [|discriminate]. injection hi as <-.
    cbn [decl_type map_decl]. rewrite -/(wf_universes _ _) wf_universes_subst; [now constructor|].
    move/forallb_forall: huΔ. apply. exact (nth_error_In _ _ hd').
Qed.
End Sound.
End Conv.

(** E2 stage 1.  With the inputs that refuse every lift, the inference up to
    conversion is the function it was before E2. *)
Lemma mvp_infer_cv_none lk oki cv t :
  forall Γ, mvp_infer_cv lk oki (orc := mvp_orc_none) cv Γ t = mvp_infer_cv_e1 lk oki cv Γ t.
Proof.
  induction t using term_forall_list_ind; intros Γ; cbn; try reflexivity.
  - rewrite IHt1 IHt2. reflexivity.
  - rewrite IHt1 IHt2 IHt3 IHt4. reflexivity.
  - destruct (lk _) as [d|]; [|reflexivity].
    destruct d as [|mdecl]; [reflexivity|]. destruct nth_error as [idecl|]; [|reflexivity].
    match goal with |- (if _ && ?b then _ else _) = (if _ && ?b' then _ else _) =>
      enough (hb : b = b') by (rewrite hb; reflexivity) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try reflexivity.
    rewrite Pa. destruct (decl_body d); [reflexivity|]. destruct (mvp_infer_cv_e1 lk oki cv Γ a); [|reflexivity].
    rewrite IHX. reflexivity.
  - destruct (lk _) as [d|]; [|reflexivity].
    destruct d as [|mdecl]; [reflexivity|]. destruct nth_error as [idecl|]; [|reflexivity].
    destruct nth_error as [cdecl|]; [|reflexivity].
    match goal with |- (if _ && ?b then _ else _) = (if _ && ?b' then _ else _) =>
      enough (hb : b = b') by (rewrite hb; reflexivity) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try reflexivity.
    rewrite Pa. destruct (decl_body d); [reflexivity|]. destruct (mvp_infer_cv_e1 lk oki cv Γ a); [|reflexivity].
    rewrite IHX. reflexivity.
  - destruct (mvp_infer_cv lk oki cv Γ t); [|reflexivity]. rewrite andb_false_r. reflexivity.
Qed.

(** ** The oracle of the capture gate

    The gate computes its traces from the declaration list (untrusted,
    structural, no fuel); only the trace checker is trusted.  The checks
    are stated over an arbitrary oracle, so replacing this definition (for
    instance by [mvp_cv_table]) is a one-argument change. *)
Definition mvp_gate_cv {orc : mvp_orc} (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body)
  : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_ext (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ.

Lemma mvp_gate_cv_of_delta {orc : mvp_orc} Σ kn md Γ s T B :
  mvp_cv_delta (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ Γ s T B -> mvp_gate_cv Σ kn md Γ s T B.
Proof. intros h. apply mvp_cv_ext_of_cong. exact (mvp_cv_cong_of_delta _ _ _ _ _ _ _ h). Qed.

(** With the empty table the oracle is the computed one. *)
(** At the inputs that refuse every lift, the comparison up to lifts accepts
    nothing. *)
Lemma mvp_cv_lift_none lk oki Γ s T B : mvp_cv_lift lk oki (orc := mvp_orc_none) Γ s T B = false.
Proof.
  have hl : forall X, mvp_isup X -> mvp_up_layersb (orc := mvp_orc_none) X = false.
  { intros X h. destruct X; try discriminate. reflexivity. }
  rewrite /mvp_cv_lift. destruct (mvp_isup T) eqn:eT; [by rewrite (hl _ eT)|].
  destruct (mvp_isup B) eqn:eB; [|reflexivity]. by rewrite (hl _ eB) andb_false_r.
Qed.

Lemma mvp_cv_ext_none lk oki decls Γ s T B :
  mvp_cv_ext lk oki (orc := mvp_orc_none) decls Γ s T B = mvp_cv_cong lk oki (orc := mvp_orc_none) decls Γ s T B.
Proof. rewrite mvp_cv_ext_orb /mvp_cv_alpha /mvp_cv_beta /mvp_cv_xcv /mvp_cv_upind mvp_cv_lift_none orb_false_r. cbn. rewrite !orb_false_r. reflexivity. Qed.

(** Run 23: with the [conv_up_Ind] mode off (every oracle before run 23),
    the comparison is exactly the run 22 one. *)
Lemma mvp_cv_upind_off lk oki {orc : mvp_orc} Γ s T B : @mvp_fasb orc = false ->
  mvp_cv_upind lk oki Γ s T B = false.
Proof. rewrite /mvp_cv_upind => ->. reflexivity. Qed.

(** The inference grows with the inputs (lift oracle and mode flag): what
    was inferred at E2 stage 4 ([mvp_orc_base], flag off) is inferred with
    the flag on, with the same answer. *)
Lemma mvp_infer_cv_up_mono lk oki (o1 o2 : mvp_orc) (hle : mvp_up_le o1 o2) cv t :
  forall Γ T, mvp_infer_cv lk oki (orc := o1) cv Γ t = Some T -> mvp_infer_cv lk oki (orc := o2) cv Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cv lk oki (orc := o1) cv Γ t1) as [T1|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_cv lk oki (orc := o1) cv _ t2) as [T2|] eqn:e2; [|destruct T1 as [| | | |? | | | | | | | | | | | | | |]; discriminate].
    rewrite (IHt2 _ _ e2). exact.
  - destruct (@mvp_extb o1) eqn:ex; [|discriminate]. rewrite (proj1 (proj2 hle) ex). cbn [andb].
    destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cv lk oki (orc := o1) cv Γ t1) as [TA|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_cv lk oki (orc := o1) cv _ t2) as [TB|] eqn:e2; [|discriminate]. rewrite (IHt2 _ _ e2).
    destruct (mvp_infer_cv lk oki (orc := o1) cv _ t3) as [Tb|] eqn:e3; [|discriminate]. rewrite (IHt3 _ _ e3). exact.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cv lk oki (orc := o1) cv Γ t1) as [TA|] eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer_cv lk oki (orc := o1) cv _ t2) as [TB|] eqn:e2; [|discriminate]. rewrite (IHt2 _ _ e2).
    destruct (mvp_infer_cv lk oki (orc := o1) cv Γ t3) as [Tf|] eqn:e3; [|discriminate]. rewrite (IHt3 _ _ e3).
    destruct (mvp_infer_cv lk oki (orc := o1) cv Γ t4) as [Ta|] eqn:e4; [|discriminate]. rewrite (IHt4 _ _ e4). exact.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cv lk oki (orc := o1) cv Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cv lk oki (orc := o1) cv Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite h1. exact (IHX _ h2).
  - destruct (mvp_infer_cv lk oki (orc := o1) cv Γ t) as [TA|] eqn:e1; [|discriminate]. rewrite (IHt _ _ e1).
    destruct (_ == _); [|discriminate]. cbn. destruct (@mvp_upb o1 s s') eqn:e2; [|discriminate].
    now rewrite (proj1 hle _ _ e2).
  - destruct (@mvp_fasb o1) eqn:ef; [|discriminate]. rewrite (proj2 (proj2 hle) ef).
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | |]; try discriminate.
    destruct (mvp_infer_cv lk oki (orc := o1) cv Γ t2) eqn:e1; [|discriminate]. rewrite (IHt2 _ _ e1).
    destruct (mvp_infer_cv lk oki (orc := o1) cv Γ (tProd na sA sB A B)) as [[]|] eqn:e3; try discriminate.
    rewrite (IHt1 _ _ e3).
    destruct (arity_concl B); [|discriminate].
    destruct (_ == _), (arity_relevant _); cbn; try discriminate.
    destruct (@mvp_upb o1 _ s') eqn:e2; [|discriminate]. now rewrite (proj1 hle _ _ e2).
Qed.
