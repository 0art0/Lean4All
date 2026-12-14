(* Distributed under the terms of the MIT license. *)
(** A Nat literal arithmetic shortcut for the locally nameless kernel
    conversion.  At a comparison request whose sides look like a literal
    and an arithmetic computation, the shortcut validates the request with
    the reference arithmetic checks and evaluates both sides with the native
    weak head evaluator.  It answers [Some true] when both results coincide
    syntactically; otherwise the request goes to the unchanged kernel step. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality
 TemplateNatBooleanType TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateLNShortcutValidation TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From MetaRocq.Common Require Import Kernames Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICAnnotatedTypingBoundary.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversionSoundness UntypedConversionStepSoundness.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback TemplateLNKernelSubstitution
  TemplateLNKernelConversion TemplateNatContextStage TemplateNatStagedContext TemplateNatOracleProposal
  TemplateLNSameHeadShortcut TemplateNatContextValidation.
From Partial Require Import Partial Util PFix.

Module TemplateLNNatShortcut.
(* No alias of the conversion module: extraction would extract it whole. *)
Import TemplateLNKernelConversion.TemplateLNKernelConversion.
Module K := TemplateLNKernelReadback.

(** The natural number type nominated by the literal side of a triggered
    comparison, with [true] when that side is a Boolean constructor. *)
Definition shortcut_family (t : Ast.term) : option (bool * inductive) :=
  match t with
  | Ast.tNat ind _ => Some (false, ind)
  | Ast.tConstruct ind _ _ =>
      if String.eqb ind.(inductive_mind).2 "[""Bool""]@0" then Some (true, oracle_natural ind)
      else Some (false, oracle_natural ind)
  | Ast.tApp (Ast.tConstruct ind _ _) _ => Some (false, oracle_natural ind)
  | Ast.tApp (Ast.tConst kn _) [_; Ast.tNat ind _; _] => Some (false, ind)
  | Ast.tApp (Ast.tConst kn _) [_; _] => Some (false, oracle_natural (mkInd kn 0))
  | _ => None
  end.

(** A heterogeneous arithmetic operation whose three carriers are the
    natural numbers, such as [HPow.hPow Nat Nat Nat inst a b].  The
    reference compares such applications before unfolding them; here the
    comparison is nominated at the carrier family. Names are matched up to
    their exported "@" suffix. *)
Definition shortcut_carrier_name (name : string) : bool :=
  existsb (fun head => String.prefix head name)
   ["[""HAdd"",""hAdd""]@"; "[""HMul"",""hMul""]@"; "[""HPow"",""hPow""]@";
    "[""HSub"",""hSub""]@"; "[""HDiv"",""hDiv""]@"; "[""HMod"",""hMod""]@"].

Definition shortcut_carrier (t : Ast.term) : option inductive :=
  match t with
  | Ast.tApp (Ast.tConst kn _) [Ast.tInd ind []; Ast.tInd _ []; Ast.tInd _ []; _; _; _] =>
      if shortcut_carrier_name kn.2 && String.eqb ind.(inductive_mind).2 "[""Nat""]@0"
      then Some ind else None
  | _ => None
  end.

(** Two applications of the same constant to as many arguments, whose type
    can be an indexed family such as [BitVec n], a Boolean decision
    procedure of a reflective proof or the integer evaluation of linear
    combinations.  The reference validation infers the type of the left side
    and checks the right side against it. *)
Definition shortcut_codomain := TemplateLNSameHeadShortcut.shortcut_codomain.

Definition shortcut_inductive_head declarations (kn : kername) (arity : nat) : bool :=
  match template_lookup declarations kn with
  | Some (Ast.Env.ConstantDecl body) =>
      match shortcut_codomain arity body.(Ast.Env.cst_type) with
      | Some (Ast.tInd _ []) => true
      | Some (Ast.tApp (Ast.tInd _ _) _)
      | Some (Ast.tApp (Ast.tConst _ _) _)
      (* The head of the result may itself be a parameter, as in ForIn.forIn. *)
      | Some (Ast.tApp (Ast.tRel _) _) => true
      | Some (Ast.tConst _ _)
      | Some (Ast.tRel _) => true
      | _ => false
      end
  | _ => false
  end.

Definition shortcut_same_head declarations (lhs rhs : Ast.term) : option (bool * inductive) :=
  match lhs, rhs with
  | Ast.tApp (Ast.tConst kn _) xs, Ast.tApp (Ast.tConst kn' _) ys =>
      if eqb kn kn' && Nat.eqb (length xs) (length ys) &&
         (shortcut_inductive_head declarations kn (length xs) ||
          existsb TemplateLNSameHeadShortcut.grind_argument xs ||
          existsb TemplateLNSameHeadShortcut.grind_argument ys)
      then Some (true, oracle_natural (mkInd kn 0))
      else None
  | _, _ => None
  end.

(** A closed call of an arithmetic operation of the oracle, such as
    [Nat.beq fixedVar fixedVar], buried under the head of a natural-number
    computation (for instance the scrutinee of a [Bool.rec] into [Nat]).
    The kernel would compute it in unary; the comparison is nominated at
    the natural-number family, the reference validation then accepts it
    only for natural-number computations. *)
Definition shortcut_operation_name (name : string) : bool :=
  oracle_operation_name name ||
  existsb (String.eqb name) ["[""Nat"",""beq""]@0"; "[""Nat"",""ble""]@0"].

Fixpoint shortcut_buried (depth : nat) (t : Ast.term) : option kername :=
  match depth with
  | 0 => None
  | S depth =>
    match t with
    | Ast.tApp (Ast.tConst kn _) [a; b] =>
        if shortcut_operation_name kn.2 && Ast.closedn 0 t then Some kn
        else match shortcut_buried depth a with
             | Some kn => Some kn
             | None => shortcut_buried depth b end
    | Ast.tApp f args =>
        match shortcut_buried depth f with
        | Some kn => Some kn
        | None => fold_right (fun a found => match found with
                    | Some kn => Some kn
                    | None => shortcut_buried depth a end) None args end
    | Ast.tProj _ c => shortcut_buried depth c
    | Ast.tCase _ _ c _ => shortcut_buried depth c
    | _ => None
    end
  end.

Definition shortcut_buried_depth := 6.

Definition shortcut_buried_operation (lhs rhs : Ast.term) : option (bool * inductive) :=
  match shortcut_buried shortcut_buried_depth lhs with
  | Some kn => Some (false, oracle_natural (mkInd kn 0))
  | None =>
    match shortcut_buried shortcut_buried_depth rhs with
    | Some kn => Some (false, oracle_natural (mkInd kn 0))
    | None => None end end.

Definition shortcut_nominate_direct declarations (lhs rhs : Ast.term) : option (bool * inductive) :=
  if oracle_trigger lhs rhs then
    if oracle_literal_shape lhs then shortcut_family lhs else shortcut_family rhs
  else
    match shortcut_carrier lhs, shortcut_carrier rhs with
    | Some ind, _ => if oracle_work_shape rhs then Some (false, ind) else None
    | None, Some ind => if oracle_work_shape lhs then Some (false, ind) else None
    | None, None =>
        match shortcut_same_head declarations lhs rhs with
        | Some nominated => Some nominated
        | None => if oracle_work_shape lhs && oracle_work_shape rhs
                  then shortcut_buried_operation lhs rhs else None
        end
    end.

(** Syntactically equal sides are left to the runner, which settles them
    without reading the context back. *)
(** Two instances of the same inductive type, such as the two equations of
    a proof by decision, are nominated when one pair of their arguments triggers the oracle:
    the comparison of the arguments then evaluates that pair.  The reference
    validation of both sides still decides the answer. *)
Definition shortcut_nominate_arithmetic declarations (lhs rhs : Ast.term) : option (bool * inductive) :=
  match shortcut_nominate_direct declarations lhs rhs with
  | Some nominated => Some nominated
  | None =>
      match lhs, rhs with
      | Ast.tApp (Ast.tInd ind _) xs, Ast.tApp (Ast.tInd ind' _) ys =>
          if eqb ind ind' && Nat.eqb (length xs) (length ys) &&
             existsb (fun pair => negb (eqb_template_term (fst pair) (snd pair)) &&
               oracle_trigger (fst pair) (snd pair)) (combine xs ys)
          then Some (true, oracle_natural ind)
          else None
      | _, _ => None
      end
  end.

(** A beta redex can hide the same constant on both sides. Nomination
    only selects a comparison. The context and pair checks still apply. *)
Definition shortcut_nominate_basic declarations lhs rhs :=
  match TemplateLNSameHeadShortcut.beta_pair lhs rhs with
  | Some kn => Some (true, oracle_natural (mkInd kn 0))
  | None =>
      match TemplateLNSameHeadShortcut.projected_pair lhs rhs with
      | Some kn => Some (true, oracle_natural (mkInd kn 0))
      | None =>
          match TemplateLNSameHeadShortcut.scalar_pair lhs rhs with
          | Some kn => Some (true, oracle_natural (mkInd kn 0))
          | None =>
              match lhs, rhs with
              | Ast.tApp (Ast.tConst kn _) _, Ast.tApp (Ast.tConst kn' _) _ =>
                  if negb (eqb kn kn') && TemplateLNSameHeadShortcut.native_pair declarations lhs rhs
                  then Some (true, oracle_natural (mkInd kn 0))
                  else shortcut_nominate_arithmetic declarations lhs rhs
              | _, _ => shortcut_nominate_arithmetic declarations lhs rhs
              end
          end
      end
  end.

Definition shortcut_nominate_heads declarations lhs rhs :=
  match TemplateLNSameHeadShortcut.guarded_pair lhs rhs with
  | Some kn => Some (true, oracle_natural (mkInd kn 0))
  | None =>
      match TemplateLNSameHeadShortcut.common_family declarations lhs rhs with
      | Some kn => Some (true, oracle_natural (mkInd kn 0))
      | None => shortcut_nominate_basic declarations lhs rhs
      end
  end.

(** Rechecking the entire instance hierarchy of a coercion or a distance
    projection can dominate the comparison. Leave these heads to the LN
    kernel, which can expose their projections directly. *)
Definition prefer_kernel t :=
  match TemplateLNSameHeadShortcut.spine_constant t with
  | Some k => String.eqb k.2 "[""DFunLike"",""coe""]@0"%bs ||
              String.eqb k.2 "[""Quot"",""lift""]@0"%bs ||
              String.eqb k.2 "[""Dist"",""dist""]@0"%bs
  | None => false
  end.

Definition shortcut_nominate_other declarations lhs rhs :=
  if prefer_kernel lhs || prefer_kernel rhs then None else
  match TemplateLNSameHeadShortcut.scalar_operation lhs rhs with
  | Some i => Some (true, oracle_natural i)
  | None =>
      if TemplateLNSameHeadShortcut.same_spine_head lhs rhs then
        match TemplateLNSameHeadShortcut.spine_constant lhs with
        | Some kn => Some (true, oracle_natural (mkInd kn 0))
        | None => None
        end
      else shortcut_nominate_heads declarations lhs rhs
  end.

(** Expose matching projections of a constructor before expanding the
    selected field. The oracle carrier only schedules the comparison. *)
Definition shortcut_nominate_projection declarations lhs rhs :=
  match lhs, rhs with
  | Ast.tProj p (Ast.tApp (Ast.tConstruct i _ _) _), Ast.tProj q _ =>
      if eqb p q then Some (true, oracle_natural i) else shortcut_nominate_other declarations lhs rhs
  | Ast.tProj p (Ast.tApp (Ast.tConst k _) _), Ast.tProj q _ =>
      (* Compare pending byte updates before expanding the array bounds
         and the word arithmetic in all earlier writes. *)
      if eqb p q && String.eqb k.2 "[""ByteArray"",""set!""]@0"%bs
      then Some (true, oracle_natural p.(proj_ind))
      else shortcut_nominate_other declarations lhs rhs
  | _, _ => shortcut_nominate_other declarations lhs rhs
  end.

(** A local definition and its explicit constructor can occur at the
    same argument position under a relation. Rechecking the entire
    relation may force unrelated arithmetic in its local context.
    Leave this comparison and the projection of an explicit set to LN. *)
Definition local_constructor_pair (t u : Ast.term) :=
  match t,u with
  | Ast.tRel _, Ast.tApp (Ast.tConstruct _ _ _) _
  | Ast.tApp (Ast.tConstruct _ _ _) _, Ast.tRel _ => true
  | _, _ => eqb_template_term t u
  end.

Definition defer_local_comparison (lhs rhs : Ast.term) :=
  match lhs,rhs with
  | Ast.tProj _ (Ast.tApp (Ast.tConstruct i _ _) _), _ =>
      String.eqb i.(inductive_mind).2 "[""Set""]@0"%bs
  | Ast.tApp f xs, Ast.tApp g ys =>
      eqb_template_term f g && Nat.eqb (length xs) (length ys) &&
      forallb (fun pair => local_constructor_pair (fst pair) (snd pair)) (combine xs ys)
  | _, _ => false
  end.

Definition shortcut_nominate_raw declarations lhs rhs :=
  if defer_local_comparison lhs rhs then None
  else match TemplateLNSameHeadShortcut.branch_pair lhs rhs with
       | Some k => Some (true, oracle_natural (mkInd k 0))
       | None => match TemplateLNSameHeadShortcut.word_pair lhs rhs with
       | Some k => Some (true, oracle_natural (mkInd k 0))
       | None => shortcut_nominate_projection declarations lhs rhs
         end
       end.

(** The Lean importer puts generated recursors under [Rec] and the
    inductive declarations in the parent module. Only adjust the candidate
    carrier. Registration still checks the actual declaration and the
    evaluator and validator receive both original operands. *)
Definition shortcut_nominate declarations lhs rhs :=
  match shortcut_nominate_raw declarations lhs rhs with
  | Some (b, i) =>
      match i.(inductive_mind) with
      | (MPdot parent suffix, label) =>
          if String.eqb suffix "Rec"%bs
          then Some (b, mkInd (parent, label) i.(inductive_ind))
          else Some (b, i)
      | _ => Some (b, i)
      end
  | None => None
  end.

(** Revalidating the operands of an algebraic comparison can traverse
    the entire local instance hierarchy. In these contexts the LN kernel
    already exposes the needed projections directly. This observation
    only declines the shortcut, so no type-class name is trusted. *)
Definition algebraic_context (locals : K.context) :=
  existsb (fun declaration =>
    match K.syntax declaration.(TemplateBasicAst.decl_type) with
    | Ast.tApp (Ast.tInd i _) _ =>
        (* Tensor products, intermediate fields and matrices can force
           validation of the whole hierarchy before reaching a common
           projection. Let the ordinary LN comparison expose it first. *)
        String.eqb i.(inductive_mind).2 "[""Algebra""]@0"%bs ||
        String.eqb i.(inductive_mind).2 "[""RCLike""]@0"%bs ||
        String.eqb i.(inductive_mind).2 "[""CommSemiring""]@0"%bs ||
        String.eqb i.(inductive_mind).2 "[""NormedAddCommGroup""]@0"%bs
    | Ast.tApp (Ast.tConst k _) _ =>
        (* A matrix can have only seminormed coefficients. Compare the
           instance projections in LN before rechecking the construction
           of the underlying real numbers. *)
        String.eqb k.2 "[""Matrix""]@0"%bs
    | _ => false end) locals.

Definition boolean_constructor t :=
  match t with
  | Ast.tConstruct i _ _ => String.eqb i.(inductive_mind).2 "[""Bool""]@0"%bs
  | _ => false
  end.

(** A strict bound on a nonnegative norm can be compared both before
    and after projecting the underlying value. Try congruence at both
    heads before unfolding the norm and its instance hierarchy. *)
Definition projected_norm t :=
  match t with
  | Ast.tApp (Ast.tConst k _) [_; _; Ast.tApp (Ast.tConst n _) _] =>
      String.eqb k.2 "[""Subtype"",""val""]@0"%bs &&
      String.eqb n.2 "[""NNNorm"",""nnNorm""]@0"%bs
  | _ => false
  end.

Definition norm_bound t :=
  match t with
  | Ast.tApp (Ast.tConst k _) [_; _; x; _] =>
      String.eqb k.2 "[""LT"",""lt""]@0"%bs && projected_norm x
  | _ => false
  end.

(** Measure bounds compare extended reals as well as real norms.
    Try congruence at the order head. Leave arbitrary subtype projections
    to the kernel, since a nested projection may contain a full proof of
    membership in a space of almost-everywhere equivalence classes. *)
Definition measure_context (locals : K.context) :=
  existsb (fun declaration =>
    match K.syntax declaration.(TemplateBasicAst.decl_type) with
    | Ast.tApp (Ast.tInd i _) _ =>
        String.eqb i.(inductive_mind).2 "[""MeasurableSpace""]@0"%bs
    | _ => false end) locals.

Definition order_or_value_pair locals lhs rhs :=
  match TemplateLNSameHeadShortcut.spine_constant lhs,
        TemplateLNSameHeadShortcut.spine_constant rhs with
  | Some l, Some r =>
      if String.eqb l.2 "[""LT"",""lt""]@0"%bs then
        eqb l r && (norm_bound lhs && norm_bound rhs || measure_context locals)
      else projected_norm lhs && projected_norm rhs && eqb l r
  | _, _ => false
  end.

(** In norm-square comparisons, unfolding complex multiplication can
    expose the quotient representation of each real component. Give the
    guarded argument comparison a chance before expanding these products.
    The names only schedule the attempt, never certify the operands. *)
Definition complex_product t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (Ast.tInd i _ :: _) =>
      String.eqb k.2 "[""HMul"",""hMul""]@0"%bs &&
      String.eqb i.(inductive_mind).2 "[""Complex""]@0"%bs
  | _ => false
  end.

(** A membership comparison in a measure space can unfold the predicate
    into almost-everywhere equivalence and quotient operations. Try comparing
    the spines first when both containers are sets. *)
Definition set_membership t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (_ :: Ast.tApp (Ast.tInd i _) _ :: _) =>
      String.eqb k.2 "[""Membership"",""mem""]@0"%bs &&
      String.eqb i.(inductive_mind).2 "[""Set""]@0"%bs
  | _ => false
  end.

(** Comparing norm bounds across the EuclideanSpace abbreviation by
    unfolding the order can reach Cauchy sequences. Keep both inequalities
    folded for the guarded comparison of their arguments. *)
Definition euclidean_norm_bound t :=
  match t with
  | Ast.tApp (Ast.tConst k _)
      [Ast.tInd i _; _; Ast.tApp (Ast.tConst n _) (carrier :: _); _] =>
      String.eqb k.2 "[""LE"",""le""]@0"%bs &&
      String.eqb i.(inductive_mind).2 "[""Real""]@0"%bs &&
      String.eqb n.2 "[""Norm"",""norm""]@0"%bs &&
      match TemplateLNSameHeadShortcut.spine_constant carrier with
      | Some c => String.eqb c.2 "[""PiLp""]@0"%bs ||
                  String.eqb c.2 "[""EuclideanSpace""]@0"%bs
      | None => false
      end
  | _ => false
  end.

(** Unfolding polynomial addition exposes the finite support sums. A
    cardinality of roots can similarly expand into list computations
    before the two polynomial arguments have been compared. *)
Definition polynomial_sum t :=
  match t with
  | Ast.tApp (Ast.tConst k _) (Ast.tApp (Ast.tConst p _) _ :: _) =>
      String.eqb k.2 "[""HAdd"",""hAdd""]@0"%bs &&
      String.eqb p.2 "[""Polynomial""]@0"%bs
  | _ => false
  end.

Definition root_count t :=
  match t with
  | Ast.tApp (Ast.tConst k _) [_; Ast.tApp (Ast.tConst p _) _] =>
      String.eqb k.2 "[""Multiset"",""card""]@0"%bs &&
      (String.eqb p.2 "[""Polynomial"",""roots""]@0"%bs ||
       String.eqb p.2 "[""Polynomial"",""aroots""]@0"%bs)
  | _ => false
  end.

(** Keep the integrals on each side of an interval identity folded
    while comparing their functions and restricted measures. *)
Definition integral_pair lhs rhs :=
  match TemplateLNSameHeadShortcut.spine_constant lhs,
        TemplateLNSameHeadShortcut.spine_constant rhs with
  | Some l, Some r =>
      (String.eqb l.2 "[""MeasureTheory"",""integral""]@0"%bs ||
       String.eqb l.2 "[""MeasureTheory"",""HasFiniteIntegral""]@0"%bs) &&
      eqb l r
  | _, _ => false
  end.

(** Inner products of projected vectors benefit from comparing the
    arguments before reducing the inner product to an integral.
    Ring certificates compare a computed Boolean with a constructor.
    Keep arithmetic evaluation available for these comparisons even when
    the surrounding theorem has a large instance hierarchy. *)
(** Real multiplication can appear twice in a reflected calculation,
    once on the reals and again pointwise on the rational sequence.
    Compare matching multiplications before exposing quotient lifts. *)
Definition real_product_pair lhs rhs :=
  match lhs, rhs with
  | Ast.tApp (Ast.tConst k _) (carrier :: _), Ast.tApp (Ast.tConst l _) _ =>
    String.eqb k.2 "[""HMul"",""hMul""]@0"%bs && eqb k l &&
    match carrier with
    | Ast.tInd i _ => String.eqb i.(inductive_mind).2 "[""Real""]@0"%bs
    | Ast.tApp (Ast.tLambda _ _ (Ast.tInd i _)) _ =>
        String.eqb i.(inductive_mind).2 "[""Rat""]@0"%bs
    | _ => false
    end
  | _, _ => false
  end.

Definition basis_membership (locals : K.context) lhs :=
  TemplateLNSameHeadShortcut.membership_call lhs &&
  existsb (fun declaration =>
    match K.syntax declaration.(TemplateBasicAst.decl_type) with
    | Ast.tApp (Ast.tConst c _) _ => String.eqb c.2 "[""FiniteDimensional""]@0"%bs
    | _ => false end) locals.

(** A norm bound on a finite family of linear maps can carry the
    topology of the whole space through a product or a filter. Expose
    these operations in LN before validating a larger comparison. *)
Definition finite_map_operation (locals : K.context) lhs :=
  let has_instance name := existsb (fun declaration =>
    match K.syntax declaration.(TemplateBasicAst.decl_type) with
    | Ast.tApp (Ast.tInd i _) _ => String.eqb i.(inductive_mind).2 name
    | _ => false end) locals in
  match lhs with
  | Ast.tApp (Ast.tConst k _) _ =>
    (String.eqb k.2 "[""HMul"",""hMul""]@0"%bs ||
     String.eqb k.2 "[""Membership"",""mem""]@0"%bs) &&
    has_instance "[""ContinuousLinearMap""]@0"%bs &&
    has_instance "[""Fintype""]@0"%bs
  | _ => false
  end.

(** A comparison under a change of measurable space may recheck
    every set in the trimmed measure. Equalizer projections can likewise
    recheck their entire subgroup predicate, and a semiring action can
    expose the entire action through a quotient. Let the kernel expose these
    terms directly. No additional conversion rule is used. *)
Definition defer_projection_context (locals : K.context) :=
  let has_type test := existsb (fun declaration =>
    test (K.syntax declaration.(TemplateBasicAst.decl_type))) locals in
  (* In a scalar tower, validating a coercion of a tensor product
     can repeatedly traverse the free monoid defining its quotient. *)
  (has_type (fun t =>
    match t with
    | Ast.tApp (Ast.tInd i _) _ => String.eqb i.(inductive_mind).2 "[""IsScalarTower""]@0"%bs
    | _ => false end) &&
   has_type TemplateLNSameHeadShortcut.tensor_type) ||
  has_type (fun t =>
    match t with
    | Ast.tApp (Ast.tInd i _) _ =>
        String.eqb i.(inductive_mind).2 "[""NormedAddGroupHom""]@0"%bs ||
        String.eqb i.(inductive_mind).2 "[""MulSemiringAction""]@0"%bs
    | _ => false end) ||
  (has_type (fun t =>
    match t with
    | Ast.tApp (Ast.tConst k _) _ => String.eqb k.2 "[""Measurable""]@0"%bs
    | _ => false end) &&
   has_type (fun t =>
    match t with
    | Ast.tApp (Ast.tConst k _) (Ast.tApp (Ast.tInd i _) _ :: _) =>
        String.eqb k.2 "[""LE"",""le""]@0"%bs &&
        String.eqb i.(inductive_mind).2 "[""MeasurableSpace""]@0"%bs
    | _ => false end)).

Definition defer_algebraic_comparison locals lhs rhs :=
  if finite_map_operation locals lhs || defer_projection_context locals then true else
  negb (boolean_constructor lhs || boolean_constructor rhs ||
        order_or_value_pair locals lhs rhs ||
        TemplateLNSameHeadShortcut.matching_calls TemplateLNSameHeadShortcut.measurable_name lhs rhs ||
        TemplateLNSameHeadShortcut.matching_calls TemplateLNSameHeadShortcut.eigenvalue_name lhs rhs ||
        basis_membership locals lhs ||
        TemplateLNSameHeadShortcut.folded_application lhs rhs ||
        TemplateLNSameHeadShortcut.exponent_branch lhs rhs ||
        TemplateLNSameHeadShortcut.radius_pair lhs rhs ||
        real_product_pair lhs rhs ||
        complex_product lhs && complex_product rhs ||
        polynomial_sum lhs && polynomial_sum rhs ||
        root_count lhs && root_count rhs ||
        integral_pair lhs rhs ||
        euclidean_norm_bound lhs && euclidean_norm_bound rhs ||
        set_membership lhs && set_membership rhs && measure_context locals) &&
  match TemplateLNSameHeadShortcut.spine_constant lhs with
  | Some kn => negb (String.eqb kn.2 "[""Inner"",""inner""]@0"%bs) &&
               algebraic_context locals
  | None => algebraic_context locals
  end.

(** If a character conversion has the same offset on both sides, the
    remaining difference may be entirely in the range proof. Let the
    kernel project through the representation to the offset. Validating
    the entire record here can expand a reflected sum one successor at a
    time. These predicates only decline a speculative comparison. *)
Definition character_offset t :=
  match t with
  | Ast.tApp (Ast.tConst k _) [_; _; _; _; Ast.tApp (Ast.tConst sub _) _; _] =>
      String.eqb k.2 "[""HAdd"",""hAdd""]@0"%bs &&
      String.eqb sub.2 "[""HSub"",""hSub""]@0"%bs
  | _ => false
  end.

Fixpoint contains_character_offset (t : Ast.term) : bool :=
  match t with
  | Ast.tApp (Ast.tConstruct i _ _) (x :: rest) =>
      let name := i.(inductive_mind).2 in
      if String.eqb name "[""Char""]@0"%bs || String.eqb name "[""UInt32""]@0"%bs
      then contains_character_offset x
      else match rest with
      | y :: _ =>
          if String.eqb name "[""BitVec""]@0"%bs then contains_character_offset y
          else String.eqb name "[""Fin""]@0"%bs && character_offset y
      | _ => false
      end
  | Ast.tApp (Ast.tConst k _) (_ :: x :: _) =>
      String.eqb k.2 "[""BitVec"",""ofNatLT""]@0"%bs && character_offset x
  | _ => false
  end.

Definition defer_character_offset lhs rhs :=
  match lhs, rhs with
  | Ast.tApp (Ast.tConst k _) (x :: _), Ast.tApp (Ast.tConst l _) (y :: _) =>
      String.eqb k.2 "[""Char"",""ofNatAux""]@0"%bs && eqb k l &&
      character_offset x && eqb_template_term x y
  | Ast.tProj p t, Ast.tProj q _ => eqb p q && contains_character_offset t
  | _, _ => false
  end.

(** A dependent loop equation can expose an applied branch or a
    pair eliminator. Take the small LN step first when the loop carries
    big integers or a dependent pair indexed by a machine word or a name.
    Rechecking the entire branch here duplicates its arithmetic proofs. *)
(** A dependent calendar calculation repeatedly compares a counter
    under a pair eliminator. Revalidating the arithmetic here traverses
    the same local bounds at every recursive call. Let LN expose them. *)
Definition calendar_counter (locals : K.context) lhs :=
  match lhs with
  | Ast.tApp (Ast.tConst k _) _ =>
    existsb (String.eqb k.2)
      ["[""HAdd"",""hAdd""]@0"%bs; "[""Nat"",""beq""]@0"%bs;
       "[""LE"",""le""]@0"%bs; "[""LT"",""lt""]@0"%bs;
       "[""Bool"",""Reflects""]@0"%bs] &&
    existsb (fun declaration =>
      match K.syntax declaration.(TemplateBasicAst.decl_type) with
      | Ast.tConst c _ | Ast.tApp (Ast.tConst c _) _ =>
          String.prefix "[""Std"",""Time"","%bs c.2
      | _ => false
      end) locals
  | _ => false
  end.

(** A dependent loop over big naturals carries arithmetic on the
    indices through its body. Let the kernel compare the indices
    before validating the entire loop at each sum or difference. *)
Definition big_loop_arithmetic (locals : K.context) (lhs : Ast.term) :=
  match lhs with
  | Ast.tApp (Ast.tConst k _) _ =>
    (String.eqb k.2 "[""HAdd"",""hAdd""]@0"%bs ||
     String.eqb k.2 "[""HSub"",""hSub""]@0"%bs) &&
    existsb (fun declaration =>
      match K.syntax declaration.(TemplateBasicAst.decl_type) with
      | Ast.tInd i _ =>
          String.eqb i.(inductive_mind).2 "[""Lean"",""Runtime"",""Big"",""BigNat""]@0"%bs
      | _ => false end) locals &&
    existsb (fun declaration =>
      match K.syntax declaration.(TemplateBasicAst.decl_type) with
      | Ast.tApp (Ast.tInd i _) _ =>
          String.eqb i.(inductive_mind).2 "[""PSigma""]@0"%bs
      | _ => false end) locals
  | _ => false
  end.

Definition defer_loop_branch (locals : K.context) (lhs : Ast.term) :=
  big_loop_arithmetic locals lhs || calendar_counter locals lhs ||
  match lhs with
  | Ast.tApp (Ast.tLambda _ _ _) (Ast.tApp (Ast.tConstruct i _ _) _ :: _) =>
      String.eqb i.(inductive_mind).2 "[""PSigma""]@0"%bs
  | _ => false
  end ||
  (match lhs with
  | Ast.tApp (Ast.tLambda _ _ _) _ => true
  | Ast.tApp (Ast.tConst k _) _ => String.prefix "[""PSigma"",""casesOn""]@"%bs k.2
  | _ => false
  end &&
  existsb (fun declaration =>
    match K.syntax declaration.(TemplateBasicAst.decl_type) with
    | Ast.tInd i _ => String.prefix "[""Lean"",""Runtime"",""Big"","%bs i.(inductive_mind).2
    | Ast.tApp (Ast.tInd sigma _) (Ast.tInd index _ :: _) =>
        String.eqb sigma.(inductive_mind).2 "[""PSigma""]@0"%bs &&
        (String.eqb index.(inductive_mind).2 "[""USize""]@0"%bs ||
         String.eqb index.(inductive_mind).2 "[""Lean"",""Name""]@0"%bs)
    | _ => false
    end) locals).

(** A large mutual recursor passes a block of motives and branches
    to two beta redexes. The kernel can expose the selected branch
    before trying arithmetic. Validating every branch first repeats
    the same work under each motive. *)
Definition large_beta_spine t :=
  match t with
  | Ast.tApp (Ast.tLambda _ _ _) (Ast.tLambda _ _ _ :: rest) =>
      Nat.leb 15 (length rest)
  | _ => false
  end.

Definition defer_large_beta t u :=
  large_beta_spine t && large_beta_spine u.

Definition shortcut_plan declarations (locals : K.context) (lhs rhs : K.term) : option (bool * inductive) :=
  if eqb_template_term (K.syntax lhs) (K.syntax rhs) then None else
  if defer_large_beta (K.syntax lhs) (K.syntax rhs) then None else
  if defer_loop_branch locals (K.syntax lhs) then None else
  if defer_character_offset (K.syntax lhs) (K.syntax rhs) then None else
  if defer_algebraic_comparison locals (K.syntax lhs) (K.syntax rhs) then None else
  match shortcut_nominate declarations (K.syntax lhs) (K.syntax rhs) with
  | Some nominated =>
    match TemplateLNKernelSubstitution.term_relevance declarations locals lhs, TemplateLNKernelSubstitution.term_relevance declarations locals rhs with
    | Some Relevant, Some Relevant => Some nominated
    | _, _ => None
    end
  | None => None
  end.

(** The shared context validator uses a fixed conservative guard. *)
Definition shortcut_guard (_ : bool) (_ : Ast.Env.context) (_ : TemplateBasicAst.mfixpoint Ast.term) : bool :=
  false.

(** The second stage of the validation of a context: its entries are checked
    with the driver of the context stage, arithmetic oracle included, whose
    own validation of the contexts it meets is the first stage. *)
Definition shortcut_validate_guarded
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    declarations universes valid_sort valid_instance context :=
  arithmetic_context_with_backend declarations universes
    (@TemplateNatContextStage.arithmetic_worker_driver TemplateNatStagedContext.arithmetic_stage_context
       declarations universes valid_sort valid_instance guard)
    valid_sort valid_instance context.

(** Machine-word bounds in a local hypothesis can require the same
    arithmetic decisions as the comparison itself. Use the second stage
    here, with the fixed rejecting guard. Evidence for the first stage
    is kept separate, since the two backends can answer differently. *)
Definition share_shortcut_context declarations universes valid_sort valid_instance context
    (checked : { result : partial (option unit) |
      result = shortcut_validate_guarded shortcut_guard declarations universes
        valid_sort valid_instance context }) := proj1_sig checked.

Definition shortcut_validate declarations universes valid_sort valid_instance context :=
  share_shortcut_context declarations universes valid_sort valid_instance context
    (@exist _ (fun result => result = shortcut_validate_guarded shortcut_guard
      declarations universes valid_sort valid_instance context)
      (shortcut_validate_guarded shortcut_guard declarations universes
        valid_sort valid_instance context) eq_refl).

(** Whether two raw terms evaluate to the same form. *)
Definition same_evaluation (eval : Ast.Env.context -> Ast.term -> option Ast.term)
    context lhs rhs : bool :=
  match eval context lhs, eval context rhs with
  | Some w, Some w' => eqb_template_term w w'
  | _, _ => false
  end.

Lemma same_evaluation_true eval context lhs rhs :
  same_evaluation eval context lhs rhs = true ->
  exists w, eval context lhs = Some w /\ eval context rhs = Some w.
Proof.
  unfold same_evaluation.
  destruct (eval context lhs) as [w|]; [|discriminate].
  destruct (eval context rhs) as [w'|]; [|discriminate].
  destruct (eqb_template_term_spec w w') as [<-|]; [|discriminate].
  intros _. exists w. split; reflexivity.
Qed.

(** The depth of the comparison of the arguments of two applications of the
    same head: each level is one constructor or one application. *)
Definition shortcut_same_head_depth : nat := 64.

(** Unfolding extrema can repeatedly reconstruct the same set of bounds
    and its choice proof. Limit speculative congruence in this case. A
    failed probe leaves conversion to the ordinary LN comparison. *)
Fixpoint near_extremum (depth : nat) (t : Ast.term) : bool :=
  match t with
  | Ast.tConst k _ =>
      existsb (fun prefix => String.prefix prefix k.2)
        ["[""InfSet"","%bs; "[""SupSet"","%bs; "[""upperBounds""]@"%bs;
         "[""lowerBounds""]@"%bs; "[""IsLUB""]@"%bs; "[""IsGLB""]@"%bs;
         "[""BddBelow""]@"%bs; "[""BddAbove""]@"%bs; "[""Set"",""image""]@"%bs]
  | Ast.tApp head args =>
      match depth with
      | 0 => false
      | S d => (match head with Ast.tConst _ _ => near_extremum d head | _ => false end) || existsb (near_extremum d) args
      end
  | _ => false
  end.

Definition comparison_depth lhs rhs :=
  if near_extremum 3 lhs || near_extremum 3 rhs then 12 else shortcut_same_head_depth.

(** The depth of the evaluation of open arguments, which keeps recursive
    definitions and the oracle's operations folded. *)
Definition shortcut_peek_depth : nat := 32.

(** Decisions on rationals or bounded integers can force dependent matches while
    computing their fields. Keep the registered arithmetic rule
    available inside the singleton guard. This probe has its own depth
    bound and never populates the ordinary weak-head cache. *)
Definition decidable_call t :=
  match TemplateLNSameHeadShortcut.spine_constant t with
  | Some kn => String.eqb kn.2 "[""Decidable"",""decide""]@0"%bs
  | None => false
  end.

(** A hash operation can nominate a pair for comparison at a common
    head. Keep ordinary reduction for its array and bucket matches. *)
Definition hash_call t :=
  match TemplateLNSameHeadShortcut.integer_head t with
  | Some k => TemplateLNSameHeadShortcut.hash_operation k
  | None => false
  end.

Definition guarded_arithmetic lhs rhs :=
  negb (hash_call lhs || hash_call rhs) &&
  (decidable_call lhs || decidable_call rhs ||
   match TemplateLNSameHeadShortcut.guarded_pair lhs rhs with
   | Some _ => true | None => false
   end).

(** Nested bounded decisions can cross several recursive spines before
    reaching a registered operation. Keep the larger allowance local to
    this form of decision. Exhaustion still declines the shortcut. *)
Definition bounded_decision t :=
  match t with
  | Ast.tApp (Ast.tConst k _) [_; Ast.tApp (Ast.tConst d _) _] =>
      String.eqb k.2 "[""Decidable"",""decide""]@0"%bs &&
      String.eqb d.2 "[""Nat"",""decidableBallLT""]@0"%bs
  | _ => false
  end.

Definition guarded_depth lhs rhs : nat :=
  if bounded_decision lhs || bounded_decision rhs then 4096 else 1024.

Definition shortcut_evaluator declarations universes ind flags fuel lhs rhs :=
  if guarded_arithmetic lhs rhs then
    TemplateLNSameHeadShortcut.guarded_rule_eval declarations universes
      (oracle_keep ind flags) (nat_rule (oracle_ops ind flags) ind (oracle_boolean ind) fuel) (guarded_depth lhs rhs)
  else oracle_eval declarations universes ind flags fuel.

Definition shortcut_answer_at fuel declarations universes ind flags context lhs rhs : bool :=
  oracle_rule_scope ind flags (fun _ =>
    TemplateLNSameHeadShortcut.same_head_compare declarations universes
      (shortcut_evaluator declarations universes ind flags fuel lhs rhs)
      (TemplateLNSameHeadShortcut.lazy_eval declarations universes (oracle_keep ind flags) shortcut_peek_depth)
      (comparison_depth lhs rhs) context lhs rhs ||
    same_evaluation (shortcut_evaluator declarations universes ind flags fuel lhs rhs) context lhs rhs).


(** The partial part: the reference validations of the context and of both
    sides, the registration of the operations, and the evaluation of both
    sides.  The validations run only once the answer is yes: they are what
    the agreement with the kernel needs, and checking a side the evaluator
    does not settle can itself be slow.  No round trip of the request
    through the de Bruijn syntax is needed: the validated closed request is
    scoped, and reading back a scoped closed request gives the request
    itself ([read_close_context_scoped], [read_close_scoped]). *)
(** The shortcut can register just the Nat operations before Bool is
    available. Its native replay slot therefore belongs to this producer. *)
Definition shortcut_registration_share := oracle_registration_share.

Definition shortcut_register declarations universes valid_sort valid_instance ind :=
  let bool_ind := oracle_boolean ind in
  shortcut_registration_share valid_sort valid_instance declarations universes ind bool_ind
    (match template_boolean_literal_type declarations bool_ind with
     | Some _ => oracle_registration declarations universes valid_sort valid_instance ind bool_ind
     | None => oracle_nat_registration declarations universes valid_sort valid_instance ind
     end).

Section OperandValidation.
(** The operand validator can encounter a fixpoint exposed by LN reduction.
    Use the declaration's recursion guard here. Context validation remains
    independent of this guard so its evidence can still be shared. *)
Context (operand_guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Definition shortcut_check_over
    (validate : Ast.Env.context -> partial (option unit))
    (answer : inductive -> oracle_flags -> Ast.Env.context -> Ast.term -> Ast.term -> bool)
    declarations universes valid_sort valid_instance
    (boolean : bool) (ind : inductive) (locals : K.context) (lhs rhs : K.term)
    : partial (option bool) :=
  let size := length locals in
  let context := K.close_context locals in
  let left := K.close size lhs in
  let right := K.close size rhs in
  match template_nat_literal_type declarations ind with
  | Some _ =>
    p_bind (shortcut_register declarations universes valid_sort valid_instance ind) (fun flags =>
    if answer ind flags context left right then
    direct_bind (validate context) (fun _ =>
    direct_bind (shortcut_pair_check declarations universes valid_sort valid_instance
       operand_guard context left right) (fun _ =>
    p_ret (Some true)))
    else p_ret (Some false))
  | None => p_ret None
  end.

(** The check with the fixed rejecting guard for context validation. *)
Definition shortcut_check_with
    (answer : inductive -> oracle_flags -> Ast.Env.context -> Ast.term -> Ast.term -> bool)
    declarations universes valid_sort valid_instance :=
  shortcut_check_over (shortcut_validate declarations universes valid_sort valid_instance)
    answer declarations universes valid_sort valid_instance.

(** The check with the evaluation of the arithmetic oracle as its answer. *)
Definition shortcut_check fuel declarations universes valid_sort valid_instance :=
  shortcut_check_with (shortcut_answer_at fuel declarations universes) declarations universes
    valid_sort valid_instance.

(** The same check whose context validation is the second stage, with the
    recursion guard of the checker. *)
Definition shortcut_check_guarded guard fuel declarations universes valid_sort valid_instance :=
  shortcut_check_over (shortcut_validate_guarded guard declarations universes valid_sort valid_instance)
    (shortcut_answer_at fuel declarations universes) declarations universes valid_sort valid_instance.

(** The check on a context closed beforehand: the runner below remembers
    the last closed context instead of closing it again at each request. *)
Definition shortcut_check_closed
    (answer : inductive -> oracle_flags -> Ast.Env.context -> Ast.term -> Ast.term -> bool)
    declarations universes valid_sort valid_instance (context : Ast.Env.context)
    (boolean : bool) (ind : inductive) (locals : K.context) (lhs rhs : K.term)
    : partial (option bool) :=
  let size := length locals in
  let left := K.close size lhs in
  let right := K.close size rhs in
  match template_nat_literal_type declarations ind with
  | Some _ =>
    p_bind (shortcut_register declarations universes valid_sort valid_instance ind) (fun flags =>
    if answer ind flags context left right then
    direct_bind (shortcut_validate declarations universes valid_sort valid_instance context) (fun _ =>
    direct_bind (shortcut_pair_check declarations universes valid_sort valid_instance
       operand_guard context left right) (fun _ =>
    p_ret (Some true)))
    else p_ret (Some false))
  | None => p_ret None
  end.

Lemma shortcut_check_closed_close answer declarations universes valid_sort valid_instance
    boolean ind locals lhs rhs :
  shortcut_check_closed answer declarations universes valid_sort valid_instance
    (K.close_context locals) boolean ind locals lhs rhs =
  shortcut_check_with answer declarations universes valid_sort valid_instance boolean ind locals lhs rhs.
Proof. reflexivity. Qed.

(** The step of a comparison request once the shortcut is planned, on a
    closed context given beforehand. *)
Definition shortcut_fire_closed fuel declarations universes unfolds valid_sort valid_instance
    (context : Ast.Env.context) (boolean : bool) (ind : inductive) (locals : K.context) (lhs rhs : K.term)
    : orec kernel_request kernel_response (kernel_response (comparison_request (compare locals lhs rhs))) :=
  orec_bind (o_lift (shortcut_check_closed (shortcut_answer_at fuel declarations universes)
    declarations universes valid_sort valid_instance context boolean ind locals lhs rhs)) (fun fired =>
  match fired with
  | Some true => o_ret (Some true)
  | _ => kernel_step declarations universes unfolds (comparison_request (compare locals lhs rhs))
  end).

Definition shortcut_step fuel declarations universes unfolds valid_sort valid_instance
    (q : kernel_request) : orec kernel_request kernel_response (kernel_response q) :=
  match q as q' return orec kernel_request kernel_response (kernel_response q') with
  | comparison_request (compare locals lhs rhs) =>
      match shortcut_plan declarations locals lhs rhs with
      | Some (boolean, ind) =>
          orec_bind (o_lift (shortcut_check fuel declarations universes valid_sort valid_instance
            boolean ind locals lhs rhs)) (fun fired =>
          match fired with
          | Some true => o_ret (Some true)
          | _ => kernel_step declarations universes unfolds
              (comparison_request (compare locals lhs rhs))
          end)
      | None => kernel_step declarations universes unfolds
          (comparison_request (compare locals lhs rhs))
      end
  | q' => kernel_step declarations universes unfolds q'
  end.

Section ShortCache.
Context (step : forall q : kernel_request, orec kernel_request kernel_response (kernel_response q)).

Definition short_cached_kernel_step (q : cached_request) :
    orec cached_request cached_response (cached_response q) :=
  match q as state return orec cached_request cached_response (cached_response state) with
  | (request, entries) =>
      match request as req return orec cached_request cached_response (kernel_response req * exposure_cache) with
      | exposure_request locals Relevant subject =>
          match find_exposure locals subject entries with
          | Some residual => o_ret (residual, entries)
          | None => TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache (step (exposure_request locals Relevant subject)) entries
              (fun residual updated => (residual, remember_exposure locals subject residual updated))
          end
      | req => TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache (step req) entries pair
      end
  end.

Definition short_exposure_cache_valid (entries : exposure_cache) : Prop :=
  Forall (fun entry => graph step (exposure_request entry.(cached_locals) Relevant entry.(cached_subject))
    entry.(cached_residual)) entries.

Local Lemma short_find_exposure_sound locals subject entries residual :
  short_exposure_cache_valid entries ->
  find_exposure locals subject entries = Some residual ->
  graph step (exposure_request locals Relevant subject) residual.
Proof.
  intros valid. induction valid as [|[ctx input answer] entries known valid IH]; cbn; [discriminate|].
  destruct (eqb_template_term (K.syntax subject) (K.syntax input) &&
    TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context locals ctx) eqn:matches; [|exact IH].
  intros [= <-]. apply andb_true_iff in matches as [term_equal context_equal].
  apply (ReflectEq.elimP (eqb_template_term_spec _ _)) in term_equal.
  apply TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context_sound in context_equal. subst ctx.
  destruct subject, input. cbn in term_equal. now subst.
Qed.

Local Lemma short_remember_exposure_valid locals subject residual entries :
  graph step (exposure_request locals Relevant subject) residual ->
  short_exposure_cache_valid entries ->
  short_exposure_cache_valid (remember_exposure locals subject residual entries).
Proof.
  intros known valid. constructor; [exact known|].
  unfold short_exposure_cache_valid in *. generalize 7.
  induction valid; destruct n; cbn; auto.
Qed.

Local Definition short_cache_reply_sound (q : cached_request) (answer : cached_response q) : Prop :=
  short_exposure_cache_valid (snd q) -> graph step (fst q) (fst answer) /\ short_exposure_cache_valid (snd answer).

Inductive short_cached_returns {T} : orec cached_request cached_response T -> T -> Prop :=
| short_cached_return result : short_cached_returns (o_ret result) result
| short_cached_guard (P : hProp) next result (witness : P) :
    short_cached_returns (next witness) result -> short_cached_returns (o_grd P next) result
| short_cached_call q next answer result :
    short_cache_reply_sound q answer ->
    short_cached_returns (next answer) result -> short_cached_returns (o_rec q next) result.

Derive Signature for short_cached_returns.

Local Lemma short_thread_exposure_cache_sound {A B} (tree : orec kernel_request kernel_response A)
    entries (finish : A -> exposure_cache -> B) result :
  short_exposure_cache_valid entries ->
  short_cached_returns (TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache tree entries finish) result ->
  exists answer updated, orec_returns step tree answer /\ short_exposure_cache_valid updated /\
    result = finish answer updated.
Proof.
  revert entries result.
  induction tree as [answer|P next IH|q next IH]; intros entries result valid execution;
    cbn [TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache] in execution; depelim execution.
  - exists answer, entries. repeat split; constructor || assumption.
  - destruct (IH witness entries _ valid execution) as (answer & updated & observed & ready & ->).
    exists answer, updated. repeat split; auto. econstructor; exact observed.
  - destruct answer as [value updated]. cbn in H, execution.
    destruct (H valid) as [observed ready].
    destruct (IH value updated _ ready execution) as (answer & final & rest & final_valid & ->).
    exists answer, final. repeat split; auto. econstructor; eassumption.
Qed.

Local Lemma short_cached_kernel_step_sound q answer :
  short_cached_returns (short_cached_kernel_step q) answer -> short_cache_reply_sound q answer.
Proof.
  destruct q as [q entries], q as [compare|ctx lhs rhs|locals rel subject].
  1,2: (
    intros execution valid;
    apply (short_thread_exposure_cache_sound _ _ _ _ valid) in execution
      as (result & updated & observed & ready & ->);
    split; [now apply orec_returns_graph|exact ready]).
  - destruct rel.
    + cbn [short_cached_kernel_step].
      destruct (find_exposure locals subject entries) as [cached|] eqn:found.
      * intros execution valid. depelim execution.
        split; [eapply short_find_exposure_sound; eassumption|exact valid].
      * intros execution valid.
        apply (short_thread_exposure_cache_sound _ _ _ _ valid) in execution
          as (result & updated & observed & ready & ->).
        assert (head : graph step (exposure_request locals Relevant subject) result)
          by now apply orec_returns_graph.
        split; [exact head|now apply short_remember_exposure_valid].
    + intros execution valid.
      apply (short_thread_exposure_cache_sound _ _ _ _ valid) in execution
        as (result & updated & observed & ready & ->).
      split; [now apply orec_returns_graph|exact ready].
Qed.

Local Lemma short_cached_graph_returns q tree answer :
  @orec_graph cached_request cached_response short_cached_kernel_step q tree answer ->
  short_cached_returns tree answer.
Proof.
  intros execution. induction execution.
  - constructor.
  - eapply short_cached_guard; eassumption.
  - econstructor; [eapply short_cached_kernel_step_sound|]; eassumption.
Qed.

Theorem short_cached_kernel_sound q entries answer updated :
  short_exposure_cache_valid entries ->
  graph short_cached_kernel_step (q, entries) (answer, updated) ->
  graph step q answer /\ short_exposure_cache_valid updated.
Proof.
  intros valid execution.
  exact (short_cached_kernel_step_sound _ _ (short_cached_graph_returns _ _ _ execution) valid).
Qed.

Local Lemma short_cached_kernel_step_complete q result :
  (forall B entries (finish : kernel_response q -> exposure_cache -> B),
    short_exposure_cache_valid entries ->
    exists updated, short_exposure_cache_valid updated /\
      orec_returns short_cached_kernel_step
        (TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache (step q) entries finish) (finish result updated)) ->
  forall entries, short_exposure_cache_valid entries -> graph step q result ->
  exists updated, short_exposure_cache_valid updated /\
    graph short_cached_kernel_step (q, entries) (result, updated).
Proof.
  intros execute entries valid observed.
  unfold graph.
  destruct q as [compare|ctx lhs rhs|locals rel subject].
  1,2: (
    destruct (execute _ entries pair valid) as [updated [ready run]];
    exists updated; split; [exact ready|now apply orec_returns_graph]).
  - destruct rel.
    + cbn [short_cached_kernel_step].
      destruct (find_exposure locals subject entries) as [cached|] eqn:found.
      * pose proof (hit := short_find_exposure_sound locals subject entries cached valid found).
        pose proof (same := graph_functional step (exposure_request locals Relevant subject)
          cached result hit observed).
        change (cached = result) in same. subst cached.
        exists entries. split; [exact valid|constructor].
      * destruct (execute _ entries
          (fun head cache => (head, remember_exposure locals subject head cache)) valid)
          as [updated [ready run]].
        exists (remember_exposure locals subject result updated). split.
        -- now apply short_remember_exposure_valid.
        -- now apply orec_returns_graph.
    + destruct (execute _ entries pair valid) as [updated [ready run]].
      exists updated. split; [exact ready|now apply orec_returns_graph].
Qed.

Local Lemma short_thread_exposure_cache_complete q
    (tree : orec kernel_request kernel_response (kernel_response q)) result :
  @orec_graph kernel_request kernel_response step q tree result ->
  forall B entries (finish : kernel_response q -> exposure_cache -> B),
    short_exposure_cache_valid entries ->
    exists updated, short_exposure_cache_valid updated /\
      orec_returns short_cached_kernel_step (TemplateLNKernelConversion.TemplateLNKernelConversion.thread_exposure_cache tree entries finish) (finish result updated).
Proof.
  intros execution. induction execution; intros B entries finish valid.
  - exists entries. split; [exact valid|constructor].
  - destruct (IHexecution B entries finish valid) as [updated [ready run]].
    exists updated. split; [exact ready|]. econstructor. exact run.
  - edestruct (short_cached_kernel_step_complete _ _ IHexecution1 entries valid) as [next [ready called]];
      [eassumption|].
    destruct (IHexecution2 B next finish ready) as [updated [final run]].
    exists updated. split; [exact final|].
    exact (@returns_call cached_request cached_response short_cached_kernel_step B (x, entries)
      _ (v, next) (finish w updated) called run).
Qed.

Theorem short_cached_kernel_complete q entries result :
  short_exposure_cache_valid entries ->
  graph step q result ->
  exists updated, short_exposure_cache_valid updated /\ graph short_cached_kernel_step (q, entries) (result, updated).
Proof.
  intros valid observed. eapply short_cached_kernel_step_complete; [|exact valid|exact observed].
  exact (short_thread_exposure_cache_complete q _ _ observed).
Qed.

Definition short_run_cached_request (q : kernel_request) : partial (kernel_response q) :=
  p_bind (computational_pfix short_cached_kernel_step (q, []))
    (fun answer => p_ret (fst answer)).

Theorem short_run_cached_request_spec q result :
  short_run_cached_request q ↦ result <-> computational_pfix step q ↦ result.
Proof.
  unfold short_run_cached_request. split.
  - intros observed.
    destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer updated] [cached computed]].
    apply arithmetic_validation_return_inv in computed. cbn in computed. subst answer.
    apply (proj1 (computational_pfix_graph_iff step q result)).
    apply (proj2 (computational_pfix_graph_iff short_cached_kernel_step (q, []) (result, updated))) in cached.
    exact (proj1 (short_cached_kernel_sound q [] result updated (Forall_nil _) cached)).
  - intros observed. apply (proj2 (computational_pfix_graph_iff step q result)) in observed.
    destruct (short_cached_kernel_complete q [] result (Forall_nil _) observed) as [updated [_ cached]].
    eapply hasdef_bind.
    + exact (proj1 (computational_pfix_graph_iff short_cached_kernel_step (q, []) (result, updated)) cached).
    + apply hasdef_ret.
Qed.
End ShortCache.

(** * The runner with a memo of the last closed context

    Consecutive shortcut requests of one run mostly share their local
    context, and closing it dominated the shortcut.  The runner carries,
    next to the exposure cache, the last context it closed; a request on
    the same context, or on an extension of it, closes only the new
    entries.  The memo changes no answer: a remembered closed context is
    the closing of the remembered context ([close_memo_valid]), so each
    step of the runner is the step of [shortcut_step]. *)

Definition close_memo := option (K.context * Ast.Env.context).

Definition close_memo_valid (memo : close_memo) : Prop :=
  match memo with
  | Some (known, closed) => closed = K.close_context known
  | None => True
  end.

(** Closes [locals], reusing [closed] for the suffix equal to [known]. *)
Fixpoint close_from (known : K.context) (closed : Ast.Env.context) (locals : K.context) : Ast.Env.context :=
  if Nat.eqb (length locals) (length known) && TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context locals known then closed else
  match locals with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl (K.close (length tail)) declaration :: close_from known closed tail
  end.

Definition close_with_memo (memo : close_memo) (locals : K.context) : Ast.Env.context :=
  match memo with
  | Some (known, closed) => close_from known closed locals
  | None => K.close_context locals
  end.

Lemma close_from_spec known locals :
  close_from known (K.close_context known) locals = K.close_context locals.
Proof.
  induction locals as [|declaration tail IH]; cbn [close_from];
    (destruct (_ && _) eqn:hit;
     [apply andb_true_iff in hit as [_ same]; apply TemplateLNKernelConversion.TemplateLNKernelConversion.same_encoded_context_sound in same; now subst|]).
  - reflexivity.
  - cbn [K.close_context]. now rewrite IH.
Qed.

Lemma close_with_memo_spec memo locals :
  close_memo_valid memo -> close_with_memo memo locals = K.close_context locals.
Proof.
  destruct memo as [[known closed]|]; cbn; [intros ->; apply close_from_spec|reflexivity].
Qed.

(** A completed inner request depends on its request and checker options.
    The threaded memo state only saves work. On a replay the runtime keeps
    the current memo state instead of importing the state of the earlier call. *)
Definition share_inner_request {state : Type}
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (fuel : nat) (declarations : Ast.Env.global_declarations)
    (universes : template_universe_comparison) (unfolds : kername -> bool)
    (valid_sort : Sort.t -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (request : kernel_request) (memo : state)
    (run : unit -> orec (kernel_request * state)
      (fun q => (kernel_response (fst q) * state)%type)
      (kernel_response request * state)) := run tt.

Section ShortMemo.
Context (fuel : nat) (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (valid_sort : Sort.t -> bool) (valid_instance : universes_decl -> Instance.t -> bool).
Local Abbreviation step := (shortcut_step fuel declarations universes unfolds valid_sort valid_instance).

Definition memo_state := (exposure_cache * close_memo)%type.
Definition memo_request := (kernel_request * memo_state)%type.
Definition memo_response (q : memo_request) := (kernel_response (fst q) * memo_state)%type.

Fixpoint thread_memo {A B} (tree : orec kernel_request kernel_response A) (state : memo_state)
    (finish : A -> memo_state -> B) : orec memo_request memo_response B :=
  match tree with
  | o_ret result => o_ret (finish result state)
  | o_grd ready next => o_grd ready (fun witness => thread_memo (next witness) state finish)
  | o_rec q next =>
      o_rec (q, state) (fun '(result, updated) => thread_memo (next result) updated finish)
  end.

Local Definition memo_kernel_step_uncached (q : memo_request) : orec memo_request memo_response (memo_response q) :=
  match q as state return orec memo_request memo_response (memo_response state) with
  | (request, (entries, memo)) =>
      match request as req return orec memo_request memo_response (kernel_response req * memo_state) with
      | exposure_request locals Relevant subject =>
          match find_exposure locals subject entries with
          | Some residual => o_ret (residual, (entries, memo))
          | None => thread_memo (step (exposure_request locals Relevant subject)) (entries, memo)
              (fun residual updated =>
                (residual, (remember_exposure locals subject residual (fst updated), snd updated)))
          end
      | comparison_request (compare locals lhs rhs) =>
          match shortcut_plan declarations locals lhs rhs with
          | Some (boolean, ind) =>
              let context := close_with_memo memo locals in
              thread_memo (shortcut_fire_closed fuel declarations universes unfolds valid_sort valid_instance
                context boolean ind locals lhs rhs) (entries, Some (locals, context)) pair
          | None => thread_memo (step (comparison_request (compare locals lhs rhs))) (entries, memo) pair
          end
      | req => thread_memo (step req) (entries, memo) pair
      end
  end.

Definition memo_kernel_step (q : memo_request) : orec memo_request memo_response (memo_response q) :=
  share_inner_request operand_guard fuel declarations universes unfolds valid_sort valid_instance
    (fst q) (snd q) (fun _ => memo_kernel_step_uncached q).

Lemma shortcut_fire_memo memo boolean ind locals lhs rhs :
  close_memo_valid memo ->
  shortcut_plan declarations locals lhs rhs = Some (boolean, ind) ->
  shortcut_fire_closed fuel declarations universes unfolds valid_sort valid_instance
    (close_with_memo memo locals) boolean ind locals lhs rhs =
  step (comparison_request (compare locals lhs rhs)).
Proof.
  intros valid planned. rewrite (close_with_memo_spec memo locals valid).
  cbn [shortcut_step]. now rewrite planned.
Qed.

Definition memo_state_valid (state : memo_state) : Prop :=
  short_exposure_cache_valid step (fst state) /\ close_memo_valid (snd state).

Local Definition memo_reply_sound (q : memo_request) (answer : memo_response q) : Prop :=
  memo_state_valid (snd q) -> graph step (fst q) (fst answer) /\ memo_state_valid (snd answer).

Inductive memo_returns {T} : orec memo_request memo_response T -> T -> Prop :=
| memo_return result : memo_returns (o_ret result) result
| memo_guard (P : hProp) next result (witness : P) :
    memo_returns (next witness) result -> memo_returns (o_grd P next) result
| memo_call q next answer result :
    memo_reply_sound q answer ->
    memo_returns (next answer) result -> memo_returns (o_rec q next) result.

Derive Signature for memo_returns.

Local Lemma thread_memo_sound {A B} (tree : orec kernel_request kernel_response A)
    state (finish : A -> memo_state -> B) result :
  memo_state_valid state ->
  memo_returns (thread_memo tree state finish) result ->
  exists answer updated, orec_returns step tree answer /\ memo_state_valid updated /\
    result = finish answer updated.
Proof.
  revert state result.
  induction tree as [answer|P next IH|q next IH]; intros state result valid execution;
    cbn [thread_memo] in execution; depelim execution.
  - exists answer, state. split; [constructor|split; [exact valid|reflexivity]].
  - destruct (IH witness state _ valid execution) as (answer & updated & observed & ready & ->).
    exists answer, updated. split; [econstructor; exact observed|split; [exact ready|reflexivity]].
  - destruct answer as [value updated]. cbn in H, execution.
    destruct (H valid) as [observed ready].
    destruct (IH value updated _ ready execution) as (answer & final & rest & final_valid & ->).
    exists answer, final. split; [econstructor; eassumption|split; [exact final_valid|reflexivity]].
Qed.

Local Lemma memo_kernel_step_sound q answer :
  memo_returns (memo_kernel_step q) answer -> memo_reply_sound q answer.
Proof.
  destruct q as [q [entries memo]], q as [[locals lhs rhs|locals lhs rhs]|ctx lhs rhs|locals rel subject].
  - cbn [memo_kernel_step share_inner_request memo_kernel_step_uncached].
    destruct (shortcut_plan declarations locals lhs rhs) as [[boolean ind]|] eqn:planned.
    + intros execution valid. destruct valid as [ready_entries ready_memo]. cbn [fst snd] in *.
      rewrite (shortcut_fire_memo memo boolean ind locals lhs rhs ready_memo planned) in execution.
      assert (state_valid : memo_state_valid (entries, Some (locals, close_with_memo memo locals))).
      { split; [exact ready_entries|cbn; now apply close_with_memo_spec]. }
      apply (thread_memo_sound _ _ _ _ state_valid) in execution
        as (result & updated & observed & ready & ->).
      split; [now apply orec_returns_graph|exact ready].
    + intros execution valid.
      apply (thread_memo_sound _ _ _ _ valid) in execution
        as (result & updated & observed & ready & ->).
      split; [now apply orec_returns_graph|exact ready].
  - intros execution valid.
    apply (thread_memo_sound _ _ _ _ valid) in execution
      as (result & updated & observed & ready & ->).
    split; [now apply orec_returns_graph|exact ready].
  - intros execution valid.
    apply (thread_memo_sound _ _ _ _ valid) in execution
      as (result & updated & observed & ready & ->).
    split; [now apply orec_returns_graph|exact ready].
  - destruct rel.
    + cbn [memo_kernel_step share_inner_request memo_kernel_step_uncached].
      destruct (find_exposure locals subject entries) as [cached|] eqn:found.
      * intros execution valid. depelim execution.
        split; [eapply short_find_exposure_sound; [apply valid|eassumption]|exact valid].
      * intros execution valid.
        apply (thread_memo_sound _ _ _ _ valid) in execution
          as (result & updated & observed & ready & ->).
        assert (head : graph step (exposure_request locals Relevant subject) result)
          by now apply orec_returns_graph.
        destruct ready as [ready_entries ready_memo].
        split; [exact head|split; [now apply short_remember_exposure_valid|exact ready_memo]].
    + intros execution valid.
      apply (thread_memo_sound _ _ _ _ valid) in execution
        as (result & updated & observed & ready & ->).
      split; [now apply orec_returns_graph|exact ready].
Qed.

Local Lemma memo_graph_returns q tree answer :
  @orec_graph memo_request memo_response memo_kernel_step q tree answer ->
  memo_returns tree answer.
Proof.
  intros execution. induction execution.
  - constructor.
  - eapply memo_guard; eassumption.
  - econstructor; [eapply memo_kernel_step_sound|]; eassumption.
Qed.

Theorem memo_kernel_sound q state answer updated :
  memo_state_valid state ->
  graph memo_kernel_step (q, state) (answer, updated) ->
  graph step q answer /\ memo_state_valid updated.
Proof.
  intros valid execution.
  exact (memo_kernel_step_sound _ _ (memo_graph_returns _ _ _ execution) valid).
Qed.

Local Lemma memo_kernel_step_complete q result :
  (forall B state (finish : kernel_response q -> memo_state -> B),
    memo_state_valid state ->
    exists updated, memo_state_valid updated /\
      orec_returns memo_kernel_step (thread_memo (step q) state finish) (finish result updated)) ->
  forall state, memo_state_valid state -> graph step q result ->
  exists updated, memo_state_valid updated /\ graph memo_kernel_step (q, state) (result, updated).
Proof.
  intros execute [entries memo] valid observed.
  unfold graph.
  destruct q as [[locals lhs rhs|locals lhs rhs]|ctx lhs rhs|locals rel subject].
  - cbn [memo_kernel_step share_inner_request memo_kernel_step_uncached].
    destruct (shortcut_plan declarations locals lhs rhs) as [[boolean ind]|] eqn:planned.
    + destruct valid as [ready_entries ready_memo]. cbn [fst snd] in *.
      rewrite (shortcut_fire_memo memo boolean ind locals lhs rhs ready_memo planned).
      assert (state_valid : memo_state_valid (entries, Some (locals, close_with_memo memo locals))).
      { split; [exact ready_entries|cbn; now apply close_with_memo_spec]. }
      destruct (execute _ _ pair state_valid) as [updated [ready run]].
      exists updated. split; [exact ready|now apply orec_returns_graph].
    + destruct (execute _ _ pair valid) as [updated [ready run]].
      exists updated. split; [exact ready|now apply orec_returns_graph].
  - destruct (execute _ _ pair valid) as [updated [ready run]].
    exists updated. split; [exact ready|now apply orec_returns_graph].
  - destruct (execute _ _ pair valid) as [updated [ready run]].
    exists updated. split; [exact ready|now apply orec_returns_graph].
  - destruct rel.
    + cbn [memo_kernel_step share_inner_request memo_kernel_step_uncached].
      destruct (find_exposure locals subject entries) as [cached|] eqn:found.
      * pose proof (hit := short_find_exposure_sound step locals subject entries cached (proj1 valid) found).
        pose proof (same := graph_functional step (exposure_request locals Relevant subject)
          cached result hit observed).
        change (cached = result) in same. subst cached.
        exists (entries, memo). split; [exact valid|constructor].
      * destruct (execute _ (entries, memo)
          (fun residual updated =>
            (residual, (remember_exposure locals subject residual (fst updated), snd updated))) valid)
          as [updated [ready run]].
        exists (remember_exposure locals subject result (fst updated), snd updated). split.
        -- destruct ready as [ready_entries ready_memo].
           split; [now apply short_remember_exposure_valid|exact ready_memo].
        -- now apply orec_returns_graph.
    + destruct (execute _ _ pair valid) as [updated [ready run]].
      exists updated. split; [exact ready|now apply orec_returns_graph].
Qed.

Local Lemma thread_memo_complete q
    (tree : orec kernel_request kernel_response (kernel_response q)) result :
  @orec_graph kernel_request kernel_response step q tree result ->
  forall B state (finish : kernel_response q -> memo_state -> B),
    memo_state_valid state ->
    exists updated, memo_state_valid updated /\
      orec_returns memo_kernel_step (thread_memo tree state finish) (finish result updated).
Proof.
  intros execution. induction execution; intros B state finish valid.
  - exists state. split; [exact valid|constructor].
  - destruct (IHexecution B state finish valid) as [updated [ready run]].
    exists updated. split; [exact ready|]. econstructor. exact run.
  - edestruct (memo_kernel_step_complete _ _ IHexecution1 state valid) as [next [ready called]];
      [eassumption|].
    destruct (IHexecution2 B next finish ready) as [updated [final run]].
    exists updated. split; [exact final|].
    exact (@returns_call memo_request memo_response memo_kernel_step B (x, state)
      _ (v, next) (finish w updated) called run).
Qed.

Theorem memo_kernel_complete q state result :
  memo_state_valid state ->
  graph step q result ->
  exists updated, memo_state_valid updated /\ graph memo_kernel_step (q, state) (result, updated).
Proof.
  intros valid observed. eapply memo_kernel_step_complete; [|exact valid|exact observed].
  exact (thread_memo_complete q _ _ observed).
Qed.

(** A cached response is independent of the memo state in which it was
    computed. Retaining the current valid state also preserves the memo
    invariant. This is the contract of the exact-request runtime table. *)
Theorem memo_completed_answer_replay q before after current answer :
  memo_state_valid before ->
  memo_state_valid current ->
  graph memo_kernel_step (q, before) (answer, after) ->
  graph step q answer /\ memo_state_valid current /\
  exists updated, memo_state_valid updated /\
    graph memo_kernel_step (q, current) (answer, updated).
Proof.
  intros before_valid current_valid observed.
  destruct (memo_kernel_sound q before answer after before_valid observed) as [known _].
  split; [exact known|].
  split; [exact current_valid|].
  exact (memo_kernel_complete q current answer current_valid known).
Qed.

Definition memo_run_request (q : kernel_request) : partial (kernel_response q) :=
  p_bind (computational_pfix memo_kernel_step (q, ([], None)))
    (fun answer => p_ret (fst answer)).

Lemma memo_state_valid_initial : memo_state_valid ([], None).
Proof. split; [apply Forall_nil|exact I]. Qed.

Theorem memo_run_request_spec q result :
  memo_run_request q ↦ result <-> computational_pfix step q ↦ result.
Proof.
  unfold memo_run_request. split.
  - intros observed.
    destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer updated] [cached computed]].
    apply arithmetic_validation_return_inv in computed. cbn in computed. subst answer.
    apply (proj1 (computational_pfix_graph_iff step q result)).
    apply (proj2 (computational_pfix_graph_iff memo_kernel_step (q, ([], None)) (result, updated))) in cached.
    exact (proj1 (memo_kernel_sound q _ result updated memo_state_valid_initial cached)).
  - intros observed. apply (proj2 (computational_pfix_graph_iff step q result)) in observed.
    destruct (memo_kernel_complete q _ result memo_state_valid_initial observed) as [updated [_ cached]].
    eapply hasdef_bind.
    + exact (proj1 (computational_pfix_graph_iff memo_kernel_step (q, ([], None)) (result, updated)) cached).
    + apply hasdef_ret.
Qed.
End ShortMemo.

Definition run_short_request fuel declarations universes unfolds valid_sort valid_instance :=
  memo_run_request fuel declarations universes unfolds valid_sort valid_instance.

Theorem run_short_request_spec fuel declarations universes unfolds valid_sort valid_instance q result :
  run_short_request fuel declarations universes unfolds valid_sort valid_instance q ↦ result <->
  computational_pfix (shortcut_step fuel declarations universes unfolds valid_sort valid_instance) q ↦ result.
Proof. apply memo_run_request_spec. Qed.

Definition run_short fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs :=
  run_short_request fuel declarations universes unfolds valid_sort valid_instance
    (comparison_request (compare locals lhs rhs)).

(** The cumulativity runner with the shortcut in its comparisons; the
    exposures stay those of the cached kernel. *)
Definition run_short_cumul fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs
    : partial (option bool) :=
  computational_pfix
    (cumul_step_with universes (expose_cached declarations universes unfolds)
      (run_short fuel declarations universes unfolds valid_sort valid_instance))
    (cumul locals lhs rhs).

(** The same runner on the sorted comparison path of the kernel: the
    cumulativity comparisons are sorted requests, whose product children
    stay sorted.  The shortcut fires on the comparison requests below them. *)
Definition run_short_sorted fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs :=
  run_short_request fuel declarations universes unfolds valid_sort valid_instance
    (sorted_comparison_request locals lhs rhs).

(** Both runners compute the same comparison given a valid closing hint. *)
Definition share_ln_cumul (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (fuel : nat) (declarations : Ast.Env.global_declarations)
    (universes : template_universe_comparison) (unfolds : kername -> bool)
    (valid_sort : Sort.t -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (locals : K.context) (lhs rhs : K.term)
    (run : unit -> partial (option bool)) : partial (option bool) := run tt.

Definition run_short_sorted_cumul fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs
    : partial (option bool) :=
  share_ln_cumul operand_guard fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs
    (fun _ =>
    computational_pfix
      (cumul_step_with universes (expose_cached declarations universes unfolds)
        (run_short_sorted fuel declarations universes unfolds valid_sort valid_instance))
      (cumul locals lhs rhs)).

(** * The runner with a closed context given beforehand

    A run starts with an empty memo, so its first shortcut request closes
    the whole context.  The typing front end knows the closing of its
    context: it extends it binder by binder.  The runner below takes it as
    a hint, which only the first closing of a run consults.  The hint
    changes nothing: closing with a valid hint is closing
    ([close_with_memo_spec]), so each definition below is its counterpart
    above by computation ([run_short_sorted_cumul_hinted_exact]). *)
(** Sharing of positive comparison answers in the runner that is executed.
    In Rocq [comparison_recall] is [false] and [comparison_record] returns its
    answer, so [hinted_kernel_step] is its reference by computation and
    [run_short_sorted_cumul_hinted_exact] stays a reflexivity proof.  The
    extraction replaces both by the native table of
    [pipeline/ln_comparison_memo.ml]: [comparison_record] stores a key when
    the completed comparison answered [Some true], and [comparison_recall]
    answers [true] for a stored key.  The justification of that table,
    including the part of the local context its key covers, is trusted and is
    stated in that file and in TO_REVIEW.md; it is not a Rocq theorem. *)
Definition comparison_recall (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (fuel : nat) (declarations : Ast.Env.global_declarations)
    (universes : template_universe_comparison) (unfolds : kername -> bool)
    (valid_sort : Sort.t -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (locals : K.context) (lhs rhs : K.term) : bool := false.

Definition comparison_record (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (fuel : nat) (declarations : Ast.Env.global_declarations)
    (universes : template_universe_comparison) (unfolds : kername -> bool)
    (valid_sort : Sort.t -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (locals : K.context) (lhs rhs : K.term) (answer : option bool) : option bool := answer.

Section ShortHint.
Context (fuel : nat) (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (valid_sort : Sort.t -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (hint : close_memo) (hint_valid : close_memo_valid hint).
Local Abbreviation step := (shortcut_step fuel declarations universes unfolds valid_sort valid_instance).

Definition close_hinted (locals : K.context) : Ast.Env.context :=
  TemplateSyntaxSharing.syntax_equal (fun _ => K.close_context locals)
    (fun _ => close_with_memo hint locals)
    (fun _ => close_with_memo_spec hint locals hint_valid).

Local Definition hinted_kernel_step_uncached (q : memo_request) : orec memo_request memo_response (memo_response q) :=
  match q as state return orec memo_request memo_response (memo_response state) with
  | (request, (entries, memo)) =>
      match request as req return orec memo_request memo_response (kernel_response req * memo_state) with
      | exposure_request locals Relevant subject =>
          match find_exposure locals subject entries with
          | Some residual => o_ret (residual, (entries, memo))
          | None => thread_memo (step (exposure_request locals Relevant subject)) (entries, memo)
              (fun residual updated =>
                (residual, (remember_exposure locals subject residual (fst updated), snd updated)))
          end
      | comparison_request (compare locals lhs rhs) =>
          if comparison_recall operand_guard fuel declarations universes unfolds valid_sort valid_instance
               locals lhs rhs
          then o_ret (Some true, (entries, memo))
          else
            let record answer updated :=
              (comparison_record operand_guard fuel declarations universes unfolds valid_sort valid_instance
                 locals lhs rhs answer, updated) in
            match shortcut_plan declarations locals lhs rhs with
            | Some (boolean, ind) =>
                let context :=
                  match memo with
                  | Some (known, closed) => close_from known closed locals
                  | None => close_hinted locals
                  end in
                thread_memo (shortcut_fire_closed fuel declarations universes unfolds valid_sort valid_instance
                  context boolean ind locals lhs rhs) (entries, Some (locals, context)) record
            | None => thread_memo (step (comparison_request (compare locals lhs rhs))) (entries, memo) record
            end
      | req => thread_memo (step req) (entries, memo) pair
      end
  end.

Definition hinted_kernel_step (q : memo_request) : orec memo_request memo_response (memo_response q) :=
  share_inner_request operand_guard fuel declarations universes unfolds valid_sort valid_instance
    (fst q) (snd q) (fun _ => hinted_kernel_step_uncached q).

Definition hinted_run_request (q : kernel_request) : partial (kernel_response q) :=
  p_bind (computational_pfix hinted_kernel_step (q, ([], None)))
    (fun answer => p_ret (fst answer)).

Definition run_short_sorted_cumul_hinted locals lhs rhs : partial (option bool) :=
  share_ln_cumul operand_guard fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs
    (fun _ =>
    computational_pfix
      (cumul_step_with universes (expose_cached declarations universes unfolds)
        (fun locals lhs rhs => hinted_run_request (sorted_comparison_request locals lhs rhs)))
      (cumul locals lhs rhs)).

Lemma run_short_sorted_cumul_hinted_exact locals lhs rhs :
  run_short_sorted_cumul_hinted locals lhs rhs =
  run_short_sorted_cumul fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs.
Proof. reflexivity. Qed.
End ShortHint.

Section ShortSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool) (fuel : nat)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation step := (shortcut_step fuel declarations universes unfolds valid_sort valid_instance).

Local Lemma short_returns_guard {T} (P : hProp) next (result : T) :
  kernel_returns (Σ := Σ) (o_grd P next) result -> exists witness, kernel_returns (Σ := Σ) (next witness) result.
Proof. intros execution. depelim execution. eauto. Qed.

Local Lemma short_returns_ret {T} (value result : T) :
  kernel_returns (Σ := Σ) (o_ret value) result -> value = result.
Proof. intros execution. now depelim execution. Qed.

(** Two relevant sides evaluated to the same weak head form are joined. *)
Local Lemma evaluated_join (eval : Ast.Env.context -> Ast.term -> option Ast.term) Γ0 lhs0 rhs0
  (left_eval : whnf_sound (Σ := Σ) Γ0 lhs0 (eval Γ0 lhs0))
  (right_eval : whnf_sound (Σ := Σ) Γ0 rhs0 (eval Γ0 rhs0))
  Γ t1 u1 A B w (left_typed : Σ ⨾ Γ ⊢ t1 : A) (right_typed : Σ ⨾ Γ ⊢ u1 : B) comparable :
  Γ0 = trans_local Γ -> lhs0 = trans t1 -> rhs0 = trans u1 ->
  TemplateLNKernelSubstitution.term_relevance declarations (K.read_context (trans_local Γ)) (K.read (length (trans_local Γ)) (trans t1)) = Some Relevant ->
  TemplateLNKernelSubstitution.term_relevance declarations (K.read_context (trans_local Γ)) (K.read (length (trans_local Γ)) (trans u1)) = Some Relevant ->
  eval Γ0 lhs0 = Some w -> eval Γ0 rhs0 = Some w ->
  comparable_join (Σ := Σ) Γ t1 u1 A B comparable.
Proof.
  intros -> -> -> rel_left rel_right left_value right_value.
  pose proof (view_env := TemplateConversionEnvironmentModel.template_completed_environment_view wfΣ declarations translated).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left_typed) as [sA sorted_left].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) right_typed) as [sB sorted_right].
  rewrite trans_local_length in rel_left, rel_right.
  rewrite (TemplateLNKernelSubstitution.term_relevance_typed wfΣ hInj hNorm declarations Γ t1 A sA view_env left_typed sorted_left) in rel_left.
  rewrite (TemplateLNKernelSubstitution.term_relevance_typed wfΣ hInj hNorm declarations Γ u1 B sB view_env right_typed sorted_right) in rel_right.
  assert (left_sort : Sort.is_sprop sA = false).
  { destruct sA; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence. }
  assert (right_sort : Sort.is_sprop sB = false).
  { destruct sB; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence. }
  destruct (left_eval Γ t1 A sA eq_refl eq_refl left_typed sorted_left
    left_sort w left_value) as [[t0 [left_erased left_conv]]].
  destruct (right_eval Γ u1 B sB eq_refl eq_refl right_typed sorted_right
    right_sort w right_value) as [[u0 [right_erased right_conv]]].
  pose proof (joined := shortcut_sound wfΣ hInj hHeads hNorm hComparison (trans_local Γ) w w
    (TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive w)
    eq_refl Γ t0 u0 eq_refl (eq_sym left_erased) (eq_sym right_erased)).
  apply (comparable_join_conversions wfΣ hInj hNorm comparable left_typed right_typed left_conv right_conv).
  apply joined.
  - exact (conv_typing wfΣ _ _ _ _ left_conv).2.
  - exact (conv_typing wfΣ _ _ _ _ right_conv).2.
Qed.

(** A fired shortcut is sound: both sides are converted to their evaluated
    forms, which coincide. *)
(** A fired check provides a sound evaluator under which both sides of the
    closed request evaluate to the same form. *)
(** The evaluator of a registered family is sound. *)
Lemma shortcut_oracle_rule_sound ind nat_type flags depth :
  template_nat_literal_type declarations ind = Some nat_type ->
  shortcut_register declarations universes valid_sort valid_instance ind ↦ flags ->
  rule_sound (Σ := Σ) (nat_rule (oracle_ops ind flags) ind (oracle_boolean ind) depth).
Proof.
  intros nat_checked registered.
  destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] ind (NatLit.of_N 0) nat_type
    translated (ltac:(constructor)) nat_checked) as [[typed_native _]].
  destruct (literal_typed_metadata Σ [] (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
    as [md [[view found] member]].
  destruct ind as [key index]; cbn in member; subst index.
  unfold shortcut_register, shortcut_registration_share, oracle_registration_share in registered.
  destruct (template_boolean_literal_type declarations (oracle_boolean (mkInd key 0))) as [bool_type|] eqn:bool_checked.
  - destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
    pose proof (oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
      bview bfound valid_sort valid_instance sorts instances flags registered) as ops_sound.
    exact (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ depth ops_sound).
  - assert (rule_sound (Σ := Σ)
        (nat_rule (oracle_ops (mkInd key 0) flags) (mkInd key 0)
          (oracle_boolean (mkInd key 0)) depth)) as sound.
    { apply (nat_rule_sound_with_bool wfΣ hInj hHeads hNorm hComparison view found).
      - intros kn f op. exfalso. eapply oracle_nat_registration_no_bool; eassumption.
      - eapply oracle_nat_registration_sound; eassumption. }
    exact sound.
Qed.

Lemma shortcut_oracle_eval_sound ind nat_type flags depth lhs rhs :
  template_nat_literal_type declarations ind = Some nat_type ->
  shortcut_register declarations universes valid_sort valid_instance ind ↦ flags ->
  eval_sound (Σ := Σ) (shortcut_evaluator declarations universes ind flags depth lhs rhs).
Proof.
  intros checked registered.
  pose proof (shortcut_oracle_rule_sound ind _ flags depth checked registered) as rules.
  unfold shortcut_evaluator. destruct (guarded_arithmetic lhs rhs).
  - exact (TemplateLNSameHeadShortcut.guarded_rule_eval_sound wfΣ hInj hHeads hNorm hComparison
      translated _ _ rules _).
  - exact (evaluator_sound wfΣ hInj hHeads hNorm translated _ _ rules _).
Qed.

(** The inversion of a fired check, for any answer. *)
Lemma shortcut_check_over_fires validate answer boolean ind locals lhs rhs :
  shortcut_check_over validate answer declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists nat_type flags,
    template_nat_literal_type declarations ind = Some nat_type /\
    shortcut_register declarations universes valid_sort valid_instance ind ↦ flags /\
    answer ind flags (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs) = true.
Proof.
  intros observed. unfold shortcut_check_over in observed. cbv zeta in observed.
  destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [flags [registered observed]].
  destruct (answer _ _ _ _ _) eqn:answered;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  clear observed.
  exists nat_type, flags.
  split; [first [exact nat_checked|reflexivity]|]. split; [exact registered|].
  exact answered.
Qed.

Lemma shortcut_check_with_fires answer boolean ind locals lhs rhs :
  shortcut_check_with answer declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists nat_type flags,
    template_nat_literal_type declarations ind = Some nat_type /\
    shortcut_register declarations universes valid_sort valid_instance ind ↦ flags /\
    answer ind flags (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs) = true.
Proof. apply shortcut_check_over_fires. Qed.

Lemma shortcut_check_over_validated validate answer boolean ind locals lhs rhs :
  shortcut_check_over validate answer declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  (exists nat_type, template_nat_literal_type declarations ind = Some nat_type) /\
  (exists c, validate (K.close_context locals) ↦ Some c) /\
  (exists c, shortcut_pair_check declarations universes valid_sort valid_instance operand_guard
     (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs) ↦ Some c).
Proof.
  intros observed. unfold shortcut_check_over in observed. cbv zeta in observed.
  destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [flags [_ observed]].
  destruct (answer _ _ _ _ _);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [[checked|] [validated observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  apply arithmetic_validation_bind_inv in observed.
  destruct observed as [[pair_result|] [pair_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
  split; [eexists; first [exact nat_checked|reflexivity]|].
  split; [eexists; exact validated|]. eexists; exact pair_checked.
Qed.

Lemma shortcut_check_with_validated answer boolean ind locals lhs rhs :
  shortcut_check_with answer declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  (exists nat_type, template_nat_literal_type declarations ind = Some nat_type) /\
  (exists c, shortcut_validate declarations universes valid_sort valid_instance (K.close_context locals) ↦ Some c) /\
  (exists c, shortcut_pair_check declarations universes valid_sort valid_instance operand_guard
     (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs) ↦ Some c).
Proof. apply shortcut_check_over_validated. Qed.

Lemma shortcut_check_over_evaluates validate boolean ind locals lhs rhs :
  shortcut_check_over validate (shortcut_answer_at fuel declarations universes)
    declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists eval peek, eval_sound (Σ := Σ) eval /\ eval_sound (Σ := Σ) peek /\
    (TemplateLNSameHeadShortcut.same_head_compare declarations universes eval peek
      (comparison_depth (K.close (length locals) lhs) (K.close (length locals) rhs))
      (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs) ||
     same_evaluation eval (K.close_context locals) (K.close (length locals) lhs)
      (K.close (length locals) rhs)) = true.
Proof.
  intros observed.
  destruct (shortcut_check_over_fires _ _ boolean ind locals lhs rhs observed)
    as [nat_type [flags [nat_checked [registered answered]]]].
  exists (shortcut_evaluator declarations universes ind flags fuel
    (K.close (length locals) lhs) (K.close (length locals) rhs)),
    (TemplateLNSameHeadShortcut.lazy_eval declarations universes (oracle_keep ind flags) shortcut_peek_depth).
  split; [exact (shortcut_oracle_eval_sound ind _ flags fuel _ _ nat_checked registered)|].
  split; [exact (TemplateLNSameHeadShortcut.lazy_eval_sound wfΣ hInj hHeads hNorm translated _ _)
    |exact answered].
Qed.

Lemma shortcut_check_evaluates boolean ind locals lhs rhs :
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists eval peek, eval_sound (Σ := Σ) eval /\ eval_sound (Σ := Σ) peek /\
    (TemplateLNSameHeadShortcut.same_head_compare declarations universes eval peek
      (comparison_depth (K.close (length locals) lhs) (K.close (length locals) rhs))
      (K.close_context locals) (K.close (length locals) lhs) (K.close (length locals) rhs) ||
     same_evaluation eval (K.close_context locals) (K.close (length locals) lhs)
      (K.close (length locals) rhs)) = true.
Proof. apply shortcut_check_over_evaluates. Qed.

(** A fired check is sound whatever validates its context: the validations
    serve the agreement with the kernel, not the soundness of the answer. *)
Lemma shortcut_check_over_sound validate boolean ind locals lhs rhs :
  shortcut_plan declarations locals lhs rhs = Some (boolean, ind) ->
  shortcut_check_over validate (shortcut_answer_at fuel declarations universes)
    declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  TemplateLNKernelConversion.TemplateLNKernelConversion.reply_sound (Σ := Σ) (compare locals lhs rhs) (Some true).
Proof.
  intros plan observed Γ0 t u -> -> -> _ Γ t1 u1 -> -> -> A B left_typed right_typed comparable.
  unfold shortcut_plan in plan.
  destruct (eqb_template_term _ _); [discriminate plan|].
  destruct (defer_large_beta _ _); [discriminate plan|].
  destruct (defer_loop_branch _ _); [discriminate plan|].
  destruct (defer_character_offset _ _); [discriminate plan|].
  destruct (defer_algebraic_comparison _ _ _); [discriminate plan|].
  destruct (shortcut_nominate _ _ _); [|discriminate plan].
  destruct (TemplateLNKernelSubstitution.term_relevance declarations _ (K.read _ (trans t1))) as [[|]|] eqn:rel_left;
    try discriminate plan.
  destruct (TemplateLNKernelSubstitution.term_relevance declarations _ (K.read _ (trans u1))) as [[|]|] eqn:rel_right;
    try discriminate plan.
  clear plan.
  destruct (shortcut_check_over_evaluates validate boolean ind _ _ _ observed) as [eval [peek [evaluation [peeking answered]]]].
  rewrite K.read_context_length, K.close_read_context, !K.close_read in answered.
  apply orb_true_iff in answered as [compared|answered].
  1: exact (TemplateLNSameHeadShortcut.same_head_compare_sound wfΣ hInj hHeads hNorm hComparison translated
    eval evaluation peek peeking _ _ _ _ compared eq_refl Γ t1 u1 eq_refl eq_refl eq_refl A B left_typed right_typed comparable).
  destruct (same_evaluation_true _ _ _ _ answered) as [w [left_value right_value]].
  exact (evaluated_join _ _ _ _ (proj1 (evaluation (trans_local Γ) (trans t1))) (proj1 (evaluation (trans_local Γ) (trans u1)))
    Γ t1 u1 A B w left_typed right_typed comparable eq_refl eq_refl eq_refl rel_left rel_right left_value right_value).
Qed.

Lemma shortcut_check_sound boolean ind locals lhs rhs :
  shortcut_plan declarations locals lhs rhs = Some (boolean, ind) ->
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  TemplateLNKernelConversion.TemplateLNKernelConversion.reply_sound (Σ := Σ) (compare locals lhs rhs) (Some true).
Proof. apply shortcut_check_over_sound. Qed.

Lemma shortcut_check_guarded_sound guard boolean ind locals lhs rhs :
  shortcut_plan declarations locals lhs rhs = Some (boolean, ind) ->
  shortcut_check_guarded guard fuel declarations universes valid_sort valid_instance
    boolean ind locals lhs rhs ↦ Some true ->
  TemplateLNKernelConversion.TemplateLNKernelConversion.reply_sound (Σ := Σ) (compare locals lhs rhs) (Some true).
Proof. apply shortcut_check_over_sound. Qed.

Local Lemma shortcut_step_sound q result :
  kernel_returns (Σ := Σ) (step q) result ->
  TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_reply_sound (Σ := Σ) q result.
Proof.
  destruct q as [[locals lhs rhs|locals lhs rhs]|ctx lhs rhs|ctx rel subject];
    try exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result).
  unfold step, shortcut_step.
  destruct (shortcut_plan declarations locals lhs rhs) as [[boolean ind]|] eqn:plan;
    [|exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result)].
  intros execution. cbn [o_lift orec_bind] in execution.
  apply short_returns_guard in execution as [ready execution].
  destruct (value _ ready) as [[|]|] eqn:fired.
  - apply short_returns_ret in execution. subst result.
    apply (shortcut_check_sound boolean ind locals lhs rhs plan).
    apply (proj2 (hasdef_equiv _ _ ready)). exact fired.
  - exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result execution).
  - exact (TemplateLNKernelConversion.TemplateLNKernelConversion.kernel_step_sound
      wfΣ hInj hHeads hNorm hComparison translated unfolds _ result execution).
Qed.

Local Lemma shortcut_graph_replies q tree result :
  @orec_graph kernel_request kernel_response step q tree result ->
  kernel_returns (Σ := Σ) tree result.
Proof.
  intros execution. induction execution.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [eapply shortcut_step_sound|]; eassumption.
Qed.

Theorem run_short_sound Γ lhs rhs result :
  run_short fuel declarations universes unfolds valid_sort valid_instance (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  intros observed. unfold run_short in observed.
  apply run_short_request_spec in observed.
  set (q := comparison_request (compare (K.read_context Γ) (K.read (length Γ) lhs) (K.read (length Γ) rhs))) in *.
  apply (proj2 (computational_pfix_graph_iff step q result)) in observed.
  pose proof (shortcut_step_sound q result (shortcut_graph_replies q _ result observed)) as sound.
  exact (sound Γ lhs rhs eq_refl eq_refl eq_refl).
Qed.

Theorem run_short_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  run_short_cumul fuel declarations universes unfolds valid_sort valid_instance (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans B))
    (K.read (length (trans_local Γ)) (trans A)) ↦ Some true ->
  ∥ PCUICArityRaise.Raise Σ Γ B A ∥.
Proof.
  unfold run_short_cumul.
  apply (run_cumul_with_sound wfΣ hInj hHeads hNorm hComparison).
  - exact (expose_cached_relevant_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds).
  - intros Δ X Y sX sY hX hY observed.
    refine (run_short_sound (trans_local Δ) (trans X) (trans Y)
      (Some true) _ eq_refl Δ X Y eq_refl eq_refl eq_refl
      (tSort sX) (tSort sY) hX hY (inl (inr _))).
    + now rewrite trans_local_length.
    + exists sX, sY. split; reflexivity.
Qed.

Theorem run_short_sorted_sound Γ lhs rhs result :
  run_short_sorted fuel declarations universes unfolds valid_sort valid_instance (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  intros observed. unfold run_short_sorted in observed.
  apply run_short_request_spec in observed.
  set (q := sorted_comparison_request (K.read_context Γ) (K.read (length Γ) lhs) (K.read (length Γ) rhs)) in *.
  apply (proj2 (computational_pfix_graph_iff step q result)) in observed.
  pose proof (shortcut_step_sound q result (shortcut_graph_replies q _ result observed)) as sound.
  exact (sound Γ lhs rhs eq_refl eq_refl eq_refl).
Qed.

Theorem run_short_sorted_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  run_short_sorted_cumul fuel declarations universes unfolds valid_sort valid_instance
    (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans B))
    (K.read (length (trans_local Γ)) (trans A)) ↦ Some true ->
  ∥ PCUICArityRaise.Raise Σ Γ B A ∥.
Proof.
  unfold run_short_sorted_cumul.
  apply (run_cumul_with_sound wfΣ hInj hHeads hNorm hComparison).
  - exact (expose_cached_relevant_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds).
  - intros Δ X Y sX sY hX hY observed.
    refine (run_short_sorted_sound (trans_local Δ) (trans X) (trans Y)
      (Some true) _ eq_refl Δ X Y eq_refl eq_refl eq_refl
      (tSort sX) (tSort sY) hX hY (inl (inr _))).
    + now rewrite trans_local_length.
    + exists sX, sY. split; reflexivity.
Qed.
End ShortSoundness.

(** * Completeness: the shortcut runner agrees with the kernel runner *)

Lemma shortcut_guard_valid {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {Σ : global_env_ext} :
  direct_recursive_guard_spec (Σ := Σ) shortcut_guard.
Proof. unfold direct_recursive_guard_spec, shortcut_guard. intros. discriminate. Qed.

(** Reading back a closed term gives the term itself as soon as the closed
    term is scoped in the context: the only name that closing does not
    invert is the unused name zero, which closing sends out of scope. *)
Lemma map_free_cancel_scoped (f g : nat -> nat) size (inverse : forall n, f n < size -> g (f n) = n) :
  forall raw depth, Ast.closedn (size + depth) (K.map_free f depth raw) = true ->
  K.map_free g depth (K.map_free f depth raw) = raw.
Proof.
  fix IH 1. intros raw depth scoped.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|names payload body];
    cbn [Ast.closedn K.map_free K.map_free_step] in *; try reflexivity.
  - destruct (i <? depth) eqn:bound; cbn [K.map_free K.map_free_step]; [now rewrite bound|].
    apply Nat.ltb_ge in bound. apply Nat.ltb_lt in scoped.
    replace (depth + f (i - depth) <? depth) with false by (symmetry; apply Nat.ltb_ge; lia).
    replace (depth + f (i - depth) - depth) with (f (i - depth)) by lia.
    rewrite inverse by lia. f_equal. lia.
  - f_equal. rewrite map_map.
    induction args as [|arg args tail]; cbn [map forallb] in *; [reflexivity|].
    apply andb_true_iff in scoped as [arg_scoped args_scoped].
    now rewrite (IH arg depth arg_scoped), (tail args_scoped).
  - apply andb_true_iff in scoped as [left right].
    now rewrite (IH t depth left), (IH A depth right).
  - apply andb_true_iff in scoped as [left right].
    replace (S (size + depth)) with (size + S depth) in right by lia.
    now rewrite (IH A depth left), (IH B (S depth) right).
  - apply andb_true_iff in scoped as [left right].
    replace (S (size + depth)) with (size + S depth) in right by lia.
    now rewrite (IH A depth left), (IH b (S depth) right).
  - repeat rewrite andb_true_iff in scoped. destruct scoped as [[value ty] body].
    replace (S (size + depth)) with (size + S depth) in body by lia.
    now rewrite (IH v depth value), (IH A depth ty), (IH b (S depth) body).
  - apply andb_true_iff in scoped as [head_scoped args_scoped].
    rewrite (IH head depth head_scoped). f_equal. rewrite map_map.
    clear head_scoped.
    induction args as [|arg args tail]; cbn [map forallb] in *; [reflexivity|].
    apply andb_true_iff in args_scoped as [arg_scoped args_scoped].
    now rewrite (IH arg depth arg_scoped), (tail args_scoped).
  - repeat rewrite andb_true_iff in scoped.
    destruct scoped as [[predicate_scoped scrutinee_scoped] branches_scoped].
    rewrite (IH c depth scrutinee_scoped). f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate in *.
      unfold Ast.test_predicate in predicate_scoped. cbn in *.
      repeat rewrite andb_true_iff in predicate_scoped.
      destruct predicate_scoped as [[params_scoped ret_scoped] invert_scoped].
      replace (length context + (size + depth)) with (size + (length context + depth))
        in ret_scoped by lia.
      rewrite (IH ret _ ret_scoped). f_equal.
      * rewrite map_map. clear ret_scoped invert_scoped.
        induction params as [|arg params tail]; cbn [map forallb] in *; [reflexivity|].
        apply andb_true_iff in params_scoped as [arg_scoped params_scoped].
        now rewrite (IH arg depth arg_scoped), (tail params_scoped).
      * destruct invert as [indices|]; cbn [option_map] in *; [|reflexivity].
        f_equal. rewrite map_map. clear ret_scoped params_scoped.
        induction indices as [|arg indices tail]; cbn [map forallb] in *; [reflexivity|].
        apply andb_true_iff in invert_scoped as [arg_scoped invert_scoped].
        now rewrite (IH arg depth arg_scoped), (tail invert_scoped).
    + rewrite map_map. clear predicate_scoped scrutinee_scoped.
      induction branches as [|[context body] branches tail]; cbn [map forallb] in *;
        [reflexivity|].
      apply andb_true_iff in branches_scoped as [body_scoped branches_scoped].
      rewrite (tail branches_scoped). unfold Ast.map_branches_k, Ast.map_branch in *.
      cbn in body_scoped |- *.
      replace (length context + (size + depth)) with (size + (length context + depth))
        in body_scoped by lia.
      now rewrite (IH body _ body_scoped).
  - now rewrite (IH c depth scoped).
  - f_equal. rewrite length_map, map_map. revert scoped. rewrite length_map. generalize (length defs) as count.
    induction defs as [|[name ty body rarg] defs tail];
      intros count bounded; cbn [map forallb TemplateBasicAst.test_def] in *; [reflexivity|].
    apply andb_true_iff in bounded as [def_scoped defs_scoped].
    apply andb_true_iff in def_scoped as [ty_scoped body_scoped].
    rewrite (tail count defs_scoped). unfold TemplateBasicAst.map_def. cbn in *.
    replace (count + (size + depth)) with (size + (count + depth)) in body_scoped by lia.
    now rewrite (IH ty depth ty_scoped), (IH body _ body_scoped).
  - f_equal. rewrite length_map, map_map. revert scoped. rewrite length_map. generalize (length defs) as count.
    induction defs as [|[name ty body rarg] defs tail];
      intros count bounded; cbn [map forallb TemplateBasicAst.test_def] in *; [reflexivity|].
    apply andb_true_iff in bounded as [def_scoped defs_scoped].
    apply andb_true_iff in def_scoped as [ty_scoped body_scoped].
    rewrite (tail count defs_scoped). unfold TemplateBasicAst.map_def. cbn in *.
    replace (count + (size + depth)) with (size + (count + depth)) in body_scoped by lia.
    now rewrite (IH ty depth ty_scoped), (IH body _ body_scoped).
  - repeat rewrite andb_true_iff in scoped. destruct scoped as [[values_scoped def_scoped] ty_scoped].
    rewrite (IH default depth def_scoped), (IH A depth ty_scoped). f_equal. rewrite map_map.
    clear def_scoped ty_scoped.
    induction values as [|arg values tail]; cbn [map forallb] in *; [reflexivity|].
    apply andb_true_iff in values_scoped as [arg_scoped values_scoped].
    now rewrite (IH arg depth arg_scoped), (tail values_scoped).
  - now rewrite (IH body depth scoped).
Qed.

Lemma read_close_scoped size (t : K.term) :
  Ast.closedn size (K.close size t) = true -> K.read size (K.close size t) = t.
Proof.
  destruct t as [raw]. intros scoped.
  change (K.encode (K.map_free (K.name_index size) 0 (K.map_free (K.relative_index size) 0 raw)) = K.encode raw).
  f_equal. apply (map_free_cancel_scoped _ _ size); [|rewrite Nat.add_0_r; exact scoped].
  intros n bound. unfold K.relative_index, K.name_index in *.
  destruct (n =? 0) eqn:zero; [lia|]. apply Nat.eqb_neq in zero.
  destruct (n <=? size) eqn:below.
  - apply Nat.leb_le in below.
    replace (size - n <? size) with true by (symmetry; apply Nat.ltb_lt; lia). lia.
  - apply Nat.leb_gt in below. lia.
Qed.

Lemma close_context_length locals : length (K.close_context locals) = length locals.
Proof. induction locals; cbn; congruence. Qed.

Lemma read_close_context_scoped locals : forall Γ,
  K.close_context locals = trans_local Γ -> closed_ctx Γ = true ->
  K.read_context (K.close_context locals) = locals.
Proof.
  induction locals as [|[name body ty] tail IH]; intros Γ closed_eq scoped; [reflexivity|].
  destruct Γ as [|[name' body' ty'] Γ]; [discriminate closed_eq|].
  cbn [K.close_context trans_local map] in closed_eq.
  injection closed_eq as name_eq body_eq ty_eq tail_eq.
  change (K.close_context tail = trans_local Γ) in tail_eq.
  rewrite PCUICClosed.closedn_ctx_cons in scoped. apply andb_true_iff in scoped as [tail_scoped head_scoped].
  unfold test_decl in head_scoped. cbn [decl_body decl_type Nat.add] in head_scoped.
  apply andb_true_iff in head_scoped as [body_scoped ty_scoped].
  assert (size : length tail = length Γ).
  { rewrite <- close_context_length, tail_eq. apply trans_local_length. }
  cbn [K.close_context K.read_context]. rewrite (IH Γ tail_eq tail_scoped), close_context_length.
  unfold TemplateBasicAst.map_decl. cbn [TemplateBasicAst.decl_name TemplateBasicAst.decl_body TemplateBasicAst.decl_type].
  rewrite read_close_scoped; [|rewrite ty_eq, size; now apply TemplateNestedPositivitySoundness.nested_trans_closed].
  f_equal. destruct body as [value|], body' as [value'|]; cbn in body_eq |- *; try discriminate body_eq; [|reflexivity].
  injection body_eq as value_eq.
  rewrite read_close_scoped; [reflexivity|rewrite value_eq, size; now apply TemplateNestedPositivitySoundness.nested_trans_closed].
Qed.

Section ShortCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (fuel : nat)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u)
  (head_progress : coupled_certified_head_progress (Σ := Σ) (declarations := declarations)
    (fun _ : kername => true)).
Local Abbreviation universes := (template_universes Σ).
Context (operand_guard_valid : direct_recursive_guard_spec (Σ := Σ) operand_guard).
Local Abbreviation kstep := (kernel_step declarations universes (fun _ : kername => true)).
Local Abbreviation sstep :=
  (shortcut_step fuel declarations universes (fun _ : kername => true) valid_sort valid_instance).

(* A notation rather than a definition: the correctness instance mentions
   proofs in a product, which extraction cannot handle. *)
Local Abbreviation shortcut_stage :=
  (TemplateNatStagedContext.staged_context_correct wfΣ (retro := retro) hInj hHeads hNorm hComparison
    declarations translated valid_sort valid_instance sorts instances).

(** The second stage of the context validation is total and sound, by the
    contract of the certified backend of the context stage over the first
    stage. *)
Lemma shortcut_validate_guarded_correct guard
    (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard) raw :
  exists result,
    shortcut_validate_guarded guard declarations universes valid_sort valid_instance raw ↦ result /\
    match result with
    | Some _ => ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥
    | None => True
    end.
Proof.
  exact (arithmetic_context_with_backend_correct wfΣ hInj hNorm hComparison
    declarations translated valid_sort valid_instance sorts instances
    (TemplateNatContextStage.ProofStage8.arithmetic_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison
      declarations translated valid_sort valid_instance sorts instances guard guard_valid
      (context_validation := TemplateNatStagedContext.arithmetic_stage_context)
      (validation_correct := shortcut_stage)) raw).
Qed.

(** The check is total over any total and sound validation of contexts. *)
Lemma shortcut_check_over_total (validate : Ast.Env.context -> partial (option unit))
    (validate_correct : forall raw, exists result, validate raw ↦ result /\
      match result with
      | Some _ => ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥
      | None => True
      end)
    boolean ind locals lhs rhs :
  exists result, shortcut_check_over validate (shortcut_answer_at fuel declarations universes)
    declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ result.
Proof.
  unfold shortcut_check_over. cbv zeta.
  destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
    [|eexists; apply hasdef_ret].
  destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] ind (NatLit.of_N 0) nat_type
    translated (ltac:(constructor)) nat_checked) as [[typed_native _]].
  destruct (literal_typed_metadata Σ [] (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
    as [md [[view found] member]].
  destruct ind as [key index]; cbn in member; subst index.
  assert (exists flags, shortcut_register declarations universes valid_sort valid_instance (mkInd key 0) ↦ flags)
    as [flags registered].
  { unfold shortcut_register, shortcut_registration_share, oracle_registration_share.
    destruct (template_boolean_literal_type declarations (oracle_boolean (mkInd key 0))) as [bool_type|] eqn:bool_checked.
    - destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
      eapply (oracle_registration_total wfΣ (retro := retro) hInj hHeads hNorm hComparison
        translated view found bview bfound valid_sort valid_instance sorts instances).
    - eapply (oracle_nat_registration_total wfΣ (retro := retro) hInj hHeads hNorm hComparison
        translated view found valid_sort valid_instance sorts instances). }
  match goal with |- exists r, p_bind _ ?k ↦ r =>
    enough (exists r, k flags ↦ r) as [r run] by (exists r; eapply hasdef_bind; [exact registered|exact run]) end.
  cbv beta. destruct (shortcut_answer_at _ _ _ _ _ _ _ _); [|eexists; apply hasdef_ret].
  destruct (validate_correct (K.close_context locals)) as [[checked|] [validation validated]];
    [|eexists; apply direct_bind_none; exact validation].
  destruct validated as [[Γ [local eq_context]]].
  rewrite <- eq_context.
  destruct (shortcut_pair_check_correct wfΣ (retro := retro) hInj hHeads hNorm hComparison
    translated valid_sort valid_instance sorts instances operand_guard operand_guard_valid
    Γ (K.close (length locals) lhs) (K.close (length locals) rhs) local) as [[pair_checked|] [pair_run _]].
  - eexists. eapply direct_bind_some; [rewrite eq_context; exact validation|].
    eapply direct_bind_some; [exact pair_run|]. apply hasdef_ret.
  - eexists. eapply direct_bind_some; [rewrite eq_context; exact validation|].
    apply direct_bind_none. exact pair_run.
Qed.

Lemma shortcut_check_total boolean ind locals lhs rhs :
  exists result, shortcut_check fuel declarations universes valid_sort valid_instance
    boolean ind locals lhs rhs ↦ result.
Proof.
  apply shortcut_check_over_total. intro raw.
  exact (shortcut_validate_guarded_correct shortcut_guard shortcut_guard_valid raw).
Qed.

Lemma shortcut_check_guarded_total guard
    (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard) boolean ind locals lhs rhs :
  exists result, shortcut_check_guarded guard fuel declarations universes valid_sort valid_instance
    boolean ind locals lhs rhs ↦ result.
Proof.
  apply shortcut_check_over_total. intro raw.
  exact (shortcut_validate_guarded_correct guard guard_valid raw).
Qed.

Lemma shortcut_check_typed boolean ind locals lhs rhs :
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  exists Γ T s l r, ∥ (Σ ⨾ Γ ⊢ l : T) × (Σ ⨾ Γ ⊢ r : T) × (Σ ⨾ Γ ⊢ T : tSort s) ∥ /\
    locals = K.read_context (trans_local Γ) /\ lhs = K.read (length Γ) (trans l) /\
    rhs = K.read (length Γ) (trans r).
Proof.
  intros fired.
  destruct (shortcut_check_with_validated (Σ := Σ) (declarations := declarations)
    valid_sort valid_instance _ boolean ind locals lhs rhs fired)
    as [[nat_type nat_checked] [[c validated] [cp pair_checked]]].
  clear fired.
  destruct (shortcut_validate_guarded_correct shortcut_guard shortcut_guard_valid (K.close_context locals)) as [result [validation spec]].
  cbv [shortcut_validate share_shortcut_context proj1_sig] in validated.
  rewrite (direct_hasdef_unique _ _ _ validation validated) in spec.
  destruct spec as [[Γ [local eq_context]]].
  assert (size : length locals = length Γ).
  { rewrite <- close_context_length, <- eq_context. apply trans_local_length. }
  pose proof (read_close_context_scoped locals Γ (eq_sym eq_context)
    (PCUICClosedTyp.closed_wf_local wfΣ local)) as context_round.
  rewrite <- eq_context in pair_checked.
  destruct (shortcut_pair_check_accepted wfΣ (retro := retro) hInj hHeads hNorm hComparison
    translated valid_sort valid_instance sorts instances operand_guard operand_guard_valid
    Γ _ _ cp local pair_checked) as [[l [r [T [[[left_typed right_typed] left_trans] right_trans]]]]].
  assert (left_round : K.read (length locals) (K.close (length locals) lhs) = lhs).
  { apply read_close_scoped. rewrite <- left_trans, size.
    exact (TemplateNestedPositivitySoundness.nested_trans_closed _ _ (PCUICClosedTyp.subject_closed (wfΣ := wfΣ) left_typed)). }
  assert (right_round : K.read (length locals) (K.close (length locals) rhs) = rhs).
  { apply read_close_scoped. rewrite <- right_trans, size.
    exact (TemplateNestedPositivitySoundness.nested_trans_closed _ _ (PCUICClosedTyp.subject_closed (wfΣ := wfΣ) right_typed)). }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left_typed) as [s sorted].
  exists Γ, T, s, l, r. split; [exact (sq (left_typed, (right_typed, sorted)))|].
  repeat split.
  - rewrite eq_context. symmetry. exact context_round.
  - rewrite left_trans, <- size. symmetry. exact left_round.
  - rewrite right_trans, <- size. symmetry. exact right_round.
Qed.

Lemma shortcut_fired_agrees boolean ind locals lhs rhs result :
  shortcut_plan declarations locals lhs rhs = Some (boolean, ind) ->
  shortcut_check fuel declarations universes valid_sort valid_instance boolean ind locals lhs rhs ↦ Some true ->
  graph kstep (comparison_request (compare locals lhs rhs)) result -> result = Some true.
Proof.
  intros plan fired execution.
  pose proof (shortcut_check_sound wfΣ (retro := retro) hInj hHeads hNorm hComparison translated fuel
    valid_sort valid_instance sorts instances boolean ind locals lhs rhs plan fired) as sound.
  destruct (shortcut_check_typed boolean ind locals lhs rhs fired)
    as [Γ [T [s [l [r [[[left_typed [right_typed sorted]]] [-> [-> ->]]]]]]]].
  destruct (run_coupled_complete_from_certificates wfΣ hInj hHeads hNorm hComparison translated head_progress
    Γ l r T s left_typed right_typed sorted) as [answer [run verdict]].
  assert (converted : ∥ Σ ⨾ Γ ⊢ l ≡ r : T ∥).
  { pose proof (same := PCUICConversionChain.chain_nil Σ Γ T).
    refine (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
      wfΣ hInj hHeads hNorm hComparison
      (sound (trans_local Γ) (trans l) (trans r) eq_refl _ _ eq_refl Γ l r eq_refl eq_refl eq_refl
        T T left_typed right_typed (inl (inl same))) left_typed right_typed same);
      now rewrite trans_local_length. }
  apply (proj2 verdict) in converted. subst answer.
  unfold run_coupled in run.
  pose proof (proj2 (computational_pfix_graph_iff kstep _ _) run) as run_graph.
  exact (graph_functional kstep _ _ _ execution run_graph).
Qed.

Lemma shortcut_step_compare locals lhs rhs :
  sstep (comparison_request (compare locals lhs rhs)) =
  match shortcut_plan declarations locals lhs rhs with
  | Some (boolean, ind) =>
      orec_bind (o_lift (shortcut_check fuel declarations universes valid_sort valid_instance
        boolean ind locals lhs rhs)) (fun fired =>
      match fired with
      | Some true => o_ret (Some true)
      | _ => kstep (comparison_request (compare locals lhs rhs))
      end)
  | None => kstep (comparison_request (compare locals lhs rhs))
  end.
Proof. reflexivity. Qed.

Lemma shortcut_node q result :
  graph kstep q result -> orec_graph sstep (kstep q) result ->
  orec_graph sstep (sstep q) result.
Proof.
  intros execution simulated.
  destruct q as [[locals lhs rhs|locals lhs rhs]|ctx lhs rhs|ctx rel subject]; try exact simulated.
  rewrite shortcut_step_compare.
  destruct (shortcut_plan declarations locals lhs rhs) as [[boolean ind]|] eqn:plan; [|exact simulated].
  destruct (shortcut_check_total boolean ind locals lhs rhs) as [fired run].
  pose proof run as [ready values].
  cbn [o_lift orec_bind].
  refine (@grd_graph _ _ _ _ _ _ _ ready _).
  rewrite (values ready).
  destruct fired as [[|]|]; [|exact simulated|exact simulated].
  rewrite (shortcut_fired_agrees boolean ind locals lhs rhs result plan run execution).
  constructor.
Qed.

Lemma shortcut_simulates q tree result :
  @orec_graph _ _ kstep q tree result -> @orec_graph _ _ sstep q tree result.
Proof.
  intros execution. induction execution.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [apply shortcut_node; eassumption|eassumption].
Qed.

Theorem run_short_of_coupled locals lhs rhs result :
  run_coupled declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_coupled in observed. unfold run_short.
  apply (proj2 (run_short_request_spec _ _ _ _ _ _ _ _)).
  apply (proj1 (computational_pfix_graph_iff sstep _ _)).
  pose proof (proj2 (computational_pfix_graph_iff kstep _ _) observed) as kgraph.
  exact (shortcut_node _ _ kgraph (shortcut_simulates _ _ _ kgraph)).
Qed.

Theorem run_short_of_cached locals lhs rhs result :
  run_cached declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_cached in observed.
  apply (proj1 (run_cached_request_spec _ _ _ _ _)) in observed.
  exact (run_short_of_coupled locals lhs rhs result observed).
Qed.

Theorem run_short_cumul_of_cached locals lhs rhs result :
  run_cached_cumul declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_cumul fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  unfold run_cached_cumul, run_short_cumul. intros observed.
  apply (proj1 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_short fuel declarations universes (fun _ => true) valid_sort valid_instance)) _ result)).
  pose proof (proj2 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_cached declarations universes (fun _ => true))) _ result) observed) as cgraph.
  unfold graph in *.
  eapply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_graph_replays; [|exact cgraph|].
  all: apply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_steps_replay;
    [intros; assumption|intros; apply run_short_of_cached; assumption].
Qed.

(** The sorted request never fires the shortcut itself: it is replayed by
    the kernel, whose children reach the shortcut through the simulation. *)
Theorem run_short_sorted_of_coupled locals lhs rhs result :
  run_coupled_sorted declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_sorted fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_coupled_sorted in observed. unfold run_short_sorted.
  apply (proj2 (run_short_request_spec _ _ _ _ _ _ _ _)).
  apply (proj1 (computational_pfix_graph_iff sstep _ _)).
  pose proof (proj2 (computational_pfix_graph_iff kstep _ _) observed) as kgraph.
  exact (shortcut_node _ _ kgraph (shortcut_simulates _ _ _ kgraph)).
Qed.

Theorem run_short_sorted_of_cached locals lhs rhs result :
  run_cached_sorted declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_sorted fuel declarations universes (fun _ => true) valid_sort valid_instance locals lhs rhs ↦ result.
Proof.
  intros observed. unfold run_cached_sorted in observed.
  apply (proj1 (run_cached_request_spec _ _ _ _ _)) in observed.
  exact (run_short_sorted_of_coupled locals lhs rhs result observed).
Qed.

Theorem run_short_sorted_cumul_of_cached locals lhs rhs result :
  run_cached_sorted_cumul declarations universes (fun _ => true) locals lhs rhs ↦ result ->
  run_short_sorted_cumul fuel declarations universes (fun _ => true) valid_sort valid_instance
    locals lhs rhs ↦ result.
Proof.
  unfold run_cached_sorted_cumul, run_short_sorted_cumul. intros observed.
  apply (proj1 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_short_sorted fuel declarations universes (fun _ => true) valid_sort valid_instance)) _ result)).
  pose proof (proj2 (computational_pfix_graph_iff (cumul_step_with universes
    (expose_cached declarations universes (fun _ => true))
    (run_cached_sorted declarations universes (fun _ => true))) _ result) observed) as cgraph.
  unfold graph in *.
  eapply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_graph_replays; [|exact cgraph|].
  all: apply TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_steps_replay;
    [intros; assumption|intros; apply run_short_sorted_of_cached; assumption].
Qed.
End ShortCompleteness.

End OperandValidation.
End TemplateLNNatShortcut.
