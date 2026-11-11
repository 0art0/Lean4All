(** Quoting Rocq template-polymorphic inductives by translation.

    The quoter emits a Rocq template inductive as a universe-polymorphic
    cumulative block with one universe variable per template level, marked
    [Variance.Irrelevant] (or [Variance.Invariant] when the level occurs in a
    constructor argument, a constructor index or a projection type, which the
    irrelevant variance condition forbids), and gives every occurrence the
    instance Rocq's kernel computes from the sorts of the parameter arguments.
    These tests quote Rocq's [prod], [list], [option], [sum], [sigT], [eq] and
    local template inductives, check the variances and the decision
    [template_variance_okb], run the Template direct kernel checker on the
    quoted declarations, and show that an occurrence Rocq lowers to [Prop] is
    quoted through a copy of its block specialised at [Prop] (the checker
    runs on those copies are in [TemplateQuoteTemplatePropTests]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductive TemplateDirectKernelEnvironment TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectConstructorCheck TemplateConstructorReadback TemplateStaged TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend TemplateDirectPositivity TemplateDirectCheck TemplateDirectDeclarationTests TemplateDirectInductiveTests TemplateConversionTestFixtures.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateDirectQuotTests.
From Partial Require Import Util Partial.

Set Default Goal Selector "!".

(** * The fixture *)

#[universes(template)] Inductive wrap (A : Type) : Type := mkw : A -> wrap A.
(** [wrap A] in a constructor argument carries the template level of [nest]
    in its instance, so that level is [Invariant]. *)
#[universes(template)] Inductive nest (A : Type) : Type := mkn : wrap A -> nest A.
#[universes(template), projections(primitive)] Record box (A : Type) : Type := { unbox : A }.
(** Two occurrences of [wrap] with different instances. *)
Definition both (A : Type) (x : wrap A) (y : wrap nat) : wrap A := x.

MetaRocq Quote Recursively Definition quoted :=
  (both, nest, box, list (list nat), sigT (fun n : nat => n = n), sum nat bool, option nat).

Definition quoted_decls := Eval vm_compute in Ast.Env.declarations (fst quoted).
Definition quoted_univs := Eval vm_compute in Ast.Env.universes (fst quoted).
Definition quoted_retro := Eval vm_compute in Ast.Env.retroknowledge (fst quoted).

Definition here name : kername := (MPfile ["TemplateQuoteTemplateTests"; "SafeChecker"; "MetaRocq"], name).
Definition corelib file name : kername := (MPfile [file; "Init"; "Corelib"], name).

Fixpoint decl_and_before (kn : kername) (l : Ast.Env.global_declarations)
  : option (Ast.Env.global_decl × Ast.Env.global_declarations) :=
  match l with
  | [] => None
  | (k, d) :: l => if eqb k kn then Some (d, l) else decl_and_before kn l
  end.

Definition block_variance (kn : kername) : option (option (list Variance.t) × bool) :=
  match decl_and_before kn quoted_decls with
  | Some (Ast.Env.InductiveDecl m, _) => Some (m.(Ast.Env.ind_variance), template_variance_okb m)
  | _ => None
  end.

(** * Variances, and the irrelevant variance condition *)

Example wrap_variance : block_variance (here "wrap") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example nest_variance : block_variance (here "nest") = Some (Some [Variance.Invariant], true).
Proof. vm_compute. reflexivity. Qed.
Example box_variance : block_variance (here "box") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example prod_variance :
  block_variance (corelib "Datatypes" "prod") = Some (Some [Variance.Irrelevant; Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example list_variance : block_variance (corelib "Datatypes" "list") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example option_variance : block_variance (corelib "Datatypes" "option") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example sum_variance :
  block_variance (corelib "Datatypes" "sum") = Some (Some [Variance.Irrelevant; Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example sigT_variance :
  block_variance (corelib "Specif" "sigT") = Some (Some [Variance.Irrelevant; Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
(** [eq] is template in its type parameter and concludes in [Prop]. *)
Example eq_variance : block_variance (corelib "Logic" "eq") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
(** A non-template block is unchanged. *)
Example nat_variance : block_variance (corelib "Datatypes" "nat") = Some (None, true).
Proof. vm_compute. reflexivity. Qed.

(** * Occurrence instances *)

Definition lvl (l : Level.t) : Universe.t := Universe.make (LevelExpr.make l).

MetaRocq Quote Definition quoted_prod_nat := (prod nat nat).
Example prod_nat_instance :
  match quoted_prod_nat with tApp (tInd _ u) _ => Some u | _ => None end = Some [lvl Level.lzero; lvl Level.lzero].
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Definition quoted_list_list := (list (list nat)).
Example list_list_instance :
  match quoted_list_list with tApp (tInd _ u) [tApp (tInd _ u') _] => Some (u, u') | _ => None end
  = Some ([lvl Level.lzero], [lvl Level.lzero]).
Proof. vm_compute. reflexivity. Qed.

(** Under a binder the instance is the binder's level, and [list A : Type@{max(Set,u)}]
    gives the outer occurrence an algebraic instance. *)
MetaRocq Quote Definition quoted_list_fun := (fun A : Type => list (list A)).
Example list_fun_instances :
  match quoted_list_fun with
  | tLambda _ (tSort (sType s)) (tApp (tInd _ [u]) [tApp (tInd _ [u']) _]) =>
      Universe.eqb u' s && Universe.eqb u (Universe.sup (lvl Level.lzero) s)
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** [both] mentions [wrap] at its binder's level and at [Set]. *)
Example both_instances :
  match decl_and_before (here "both") quoted_decls with
  | Some (Ast.Env.ConstantDecl {| Ast.Env.cst_body := Some
      (tLambda _ (tSort (sType s)) (tLambda _ (tApp (tInd _ [u]) _) (tLambda _ (tApp (tInd _ [u']) _) _))) |}, _) =>
      Universe.eqb u s && Universe.eqb u' (lvl Level.lzero)
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** A case on a template inductive carries the instance of its parameters. *)
MetaRocq Quote Definition quoted_fst := (fun p : nat * bool => match p with (a, _) => a end).
Example fst_case_instance :
  match quoted_fst with tLambda _ _ (tCase _ p _ _) => Some p.(puinst) | _ => None end
  = Some [lvl Level.lzero; lvl Level.lzero].
Proof. vm_compute. reflexivity. Qed.

(** * Prop lowering: specialised copies

    Rocq types [prod True True] in [Prop]: when every template parameter
    argument is a proposition, the occurrence lives in [Prop].  No universe
    instance of the translated [prod] expresses this, so the quoter emits a
    copy of the block specialised at [Prop], named [prod@Prop] ([@] cannot
    occur in a Rocq identifier, so the name cannot clash), and quotes the
    occurrence as an occurrence of the copy. *)

Check (prod True True : Prop).
Definition prod_true_kn := corelib "Datatypes" "prod@Prop".
Definition ind_of kn := {| inductive_mind := kn; inductive_ind := 0 |}.
Definition true_ind := tInd (ind_of (corelib "Logic" "True")) [].

MetaRocq Quote Recursively Definition quoted_prod_true := (prod True True).
Example prod_true_term :
  snd quoted_prod_true = tApp (tInd (ind_of prod_true_kn) []) [true_ind; true_ind].
Proof. vm_compute. reflexivity. Qed.

(** The copy: both parameters at [Prop], conclusion [Prop], no universe
    left (monomorphic, no variance), all eliminations (as Rocq's kernel
    computes for the instantiated block), constructors renamed only through
    the block. *)
Definition copy_shape (kn : kername) (p : Ast.Env.program) :=
  match decl_and_before kn (Ast.Env.declarations (fst p)) with
  | Some (Ast.Env.InductiveDecl m, before) =>
      Some (map (fun d => d.(decl_type)) m.(Ast.Env.ind_params), m.(Ast.Env.ind_universes),
        m.(Ast.Env.ind_variance), template_variance_okb m,
        map (fun b => (b.(Ast.Env.ind_name), b.(Ast.Env.ind_sort), b.(Ast.Env.ind_kelim),
          map Ast.Env.cstr_name b.(Ast.Env.ind_ctors))) m.(Ast.Env.ind_bodies),
        map fst before)
  | _ => None
  end.
Example prod_true_copy :
  copy_shape prod_true_kn quoted_prod_true =
  Some ([tSort sProp; tSort sProp], Monomorphic_ctx, None, true,
        [("prod@Prop", sProp, IntoAny, ["pair"])],
        (** emitted after the original block and its dependencies *)
        [corelib "Datatypes" "prod"]).
Proof. vm_compute. reflexivity. Qed.

(** [mkw True I : wrap True], and [wrap True : Prop]. *)
Check (mkw True I : wrap True).
Check (wrap True : Prop).
MetaRocq Quote Recursively Definition quoted_mkw_true := (mkw True I).
Example mkw_true_term :
  snd quoted_mkw_true =
  tApp (tConstruct (ind_of (here "wrap@Prop")) 0 [])
    [true_ind; tConstruct (ind_of (corelib "Logic" "True")) 0 []].
Proof. vm_compute. reflexivity. Qed.

(** Partial lowering: the parameter [B] of [tm2] does not reach the
    conclusion sort, so [tm2 True nat : Prop]; the copy specialises [A] and
    keeps [B]'s level polymorphic and [Irrelevant]. *)
#[universes(template)] Inductive tm2 (A B : Type) : Type := mkt2 : A -> tm2 A B.
Check (tm2 True nat : Prop).
MetaRocq Quote Recursively Definition quoted_tm2_true := (tm2 True nat).
Example tm2_true_term :
  snd quoted_tm2_true =
  tApp (tInd (ind_of (here "tm2@Prop")) [lvl Level.lzero])
    [true_ind; tInd (ind_of (corelib "Datatypes" "nat")) []].
Proof. vm_compute. reflexivity. Qed.
Example tm2_true_copy :
  option_map (fun x => fst (fst x)) (copy_shape (here "tm2@Prop") quoted_tm2_true) =
  Some ([tSort (sType (lvl (Level.lvar 0))); tSort sProp],
        Polymorphic_ctx ([nAnon], UnivConstraintSet.empty), Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.

(** One relevant parameter is enough: [prod nat True : Set] is not lowered. *)
MetaRocq Quote Definition quoted_prod_nat_true := (prod nat True).
Example prod_nat_true_term :
  match quoted_prod_nat_true with tApp (tInd i _) _ => i.(inductive_mind) | _ => here "" end =
  corelib "Datatypes" "prod".
Proof. vm_compute. reflexivity. Qed.

(** A term mixing [prod nat nat] and [prod True True]: two different
    blocks, and the copy is emitted once. *)
MetaRocq Quote Recursively Definition quoted_mixed :=
  (fun (x : prod nat nat) (y z : prod True True) => (fst x, fst y, snd z)).
Definition heads (t : term) :=
  match t with
  | tLambda _ (tApp (tInd i u) _) (tLambda _ (tApp (tInd j v) _) _) =>
      Some (i.(inductive_mind), u, j.(inductive_mind), v)
  | _ => None
  end.
Example mixed_heads :
  heads (snd quoted_mixed) =
  Some (corelib "Datatypes" "prod", [lvl Level.lzero; lvl Level.lzero], prod_true_kn, []).
Proof. vm_compute. reflexivity. Qed.
Example mixed_copy_once :
  #|filter (fun kn => eqb kn prod_true_kn) (map fst (Ast.Env.declarations (fst quoted_mixed)))| = 1.
Proof. vm_compute. reflexivity. Qed.

(** Matches on a lowered occurrence use the copy: into [Prop], and into
    [Set] (singleton elimination, which Rocq allows on [True * True] and the
    copy's [IntoAny] reflects). *)
Definition fst_true (p : True * True) : True := match p with (a, _) => a end.
Definition wrap_true_nat (x : wrap True) : nat := match x with mkw _ => 0 end.
MetaRocq Quote Definition quoted_fst_true := Eval cbv delta [fst_true] in fst_true.
MetaRocq Quote Definition quoted_wrap_true_nat := Eval cbv delta [wrap_true_nat] in wrap_true_nat.
Definition case_target (t : term) :=
  match t with tLambda _ _ (tCase ci p _ _) => Some (ci.(ci_ind).(inductive_mind), p.(puinst)) | _ => None end.
Example fst_true_case : case_target quoted_fst_true = Some (prod_true_kn, []).
Proof. vm_compute. reflexivity. Qed.
Example wrap_true_nat_case : case_target quoted_wrap_true_nat = Some (here "wrap@Prop", []).
Proof. vm_compute. reflexivity. Qed.

(** A primitive projection out of a lowered occurrence uses the copy. *)
Check (box True : Prop).
Definition unbox_true (b : box True) : True := unbox _ b.
MetaRocq Quote Definition quoted_unbox_true := Eval cbv delta [unbox_true] in unbox_true.
Example unbox_true_proj :
  match quoted_unbox_true with tLambda _ _ (tProj p _) => Some p.(proj_ind).(inductive_mind) | _ => None end
  = Some (here "box@Prop").
Proof. vm_compute. reflexivity. Qed.

(** Read-back maps a copy to its original block (template instances are
    erased), so unquoting gives the original term back. *)
MetaRocq Quote Definition quoted_mkw_pair :=
  (fun p : True * True => (mkw True (fst p), match p with (a, b) => (b, a) end)).
MetaRocq Unquote Definition unquoted_mkw_pair := quoted_mkw_pair.
Example mkw_pair_read_back :
  unquoted_mkw_pair = (fun p : True * True => (mkw True (fst p), match p with (a, b) => (b, a) end)).
Proof. reflexivity. Qed.

(** No [SProp] lowering on this Rocq version: the kernel rejects an
    [SProp] argument for a template parameter, so no [@SProp] copy arises
    (the quoter keeps a clear error for that case). *)
Fail Check (fun P : SProp => prod P P).

(** * The Template direct kernel checker accepts the quoted declarations

    Each declaration is quoted on its own (small universe set) and checked
    in the environment of the declarations it depends on.  [wrap] has an
    [Irrelevant] template level, [nest] an [Invariant] one, and [both] uses
    [wrap] at two different instances.  ([prod] and [list] are accepted as
    well but take minutes each, so they are not part of the build.) *)

Definition dummy_decl : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl (Ast.Env.Build_mutual_inductive_body Finite 0 0 [] [] Monomorphic_ctx None).

MetaRocq Quote Recursively Definition q_wrap := wrap.
Definition wrap_univs := Ast.Env.universes (fst q_wrap).
Definition wrap_retro := Ast.Env.retroknowledge (fst q_wrap).
Definition wrap_split := Eval vm_compute in decl_and_before (here "wrap") (Ast.Env.declarations (fst q_wrap)).
Definition wrap_decl := Eval vm_compute in option_get dummy_decl (option_map fst wrap_split).
Definition wrap_before := Eval vm_compute in option_get [] (option_map snd wrap_split).
Example wrap_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker wrap_univs wrap_retro
    wrap_before (here "wrap") wrap_decl ↦ Some wrap_decl.
Proof. quot_step. Qed.
MetaRocq Quote Recursively Definition q_nest := nest.
Definition nest_univs := Ast.Env.universes (fst q_nest).
Definition nest_retro := Ast.Env.retroknowledge (fst q_nest).
Definition nest_split := Eval vm_compute in decl_and_before (here "nest") (Ast.Env.declarations (fst q_nest)).
Definition nest_decl := Eval vm_compute in option_get dummy_decl (option_map fst nest_split).
Definition nest_before := Eval vm_compute in option_get [] (option_map snd nest_split).
Example nest_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker nest_univs nest_retro
    nest_before (here "nest") nest_decl ↦ Some nest_decl.
Proof. quot_step. Qed.
MetaRocq Quote Recursively Definition q_both := both.
Definition both_univs := Ast.Env.universes (fst q_both).
Definition both_retro := Ast.Env.retroknowledge (fst q_both).
Definition both_split := Eval vm_compute in decl_and_before (here "both") (Ast.Env.declarations (fst q_both)).
Definition both_decl := Eval vm_compute in option_get dummy_decl (option_map fst both_split).
Definition both_before := Eval vm_compute in option_get [] (option_map snd both_split).
Example both_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker both_univs both_retro
    both_before (here "both") both_decl ↦ Some both_decl.
Proof. quot_step. Qed.

(** * Let bound parameters (TO_REVIEW note 116.2) *)

(** The irrelevant variance condition rejects a level declared [Irrelevant]
    that occurs in the body of a let bound parameter of a block with a
    constructor.  Rocq does not produce one in these fixtures: it does not
    make a level template when such a body mentions it ([letw] has no
    template level at all), and its variance inference for a cumulative block
    finds the level of the body [Covariant] when a constructor reads the
    parameter ([letI]).  A body that is a variable mentions no level
    ([letJ]). *)
#[universes(template), warnings="-no-template-universe"]
Inductive letw (A : Type) (B := wrap A) : Type := mklw : B -> letw A.
#[universes(polymorphic, cumulative)]
Inductive letI@{u v | u < v} (A : Type@{v} := Type@{u}) : Type@{v} := mkI : A -> letI.
#[universes(polymorphic, cumulative)]
Inductive letJ@{u} (A : Type@{u}) (B := A) : Type@{u} := mkJ : B -> letJ A.

MetaRocq Quote Recursively Definition quoted_let := (letw, letI, letJ).
Definition quoted_let_decls := Eval vm_compute in Ast.Env.declarations (fst quoted_let).

Definition let_block_variance (kn : kername) : option (option (list Variance.t) × bool) :=
  match decl_and_before kn quoted_let_decls with
  | Some (Ast.Env.InductiveDecl m, _) => Some (m.(Ast.Env.ind_variance), template_variance_okb m)
  | _ => None
  end.

Example letw_variance : let_block_variance (here "letw") = Some (Some [], true).
Proof. vm_compute. reflexivity. Qed.
Example letI_variance :
  let_block_variance (here "letI") = Some (Some [Variance.Covariant; Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example letJ_variance : let_block_variance (here "letJ") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
