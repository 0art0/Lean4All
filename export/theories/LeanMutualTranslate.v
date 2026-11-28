(* Distributed under the terms of the MIT license. *)
(** Translation of supported Lean mutual blocks.

    Reuse the singleton resolver's expression representation with an explicit
    family registry. Shared Template blocks preserve member indices and common
    parameters. Recursors use native mutual fixpoints, retaining all
    motives/minors and validating each major-premise family's rule inventory.

    [LeanImport] selects this translator for mutual registries, and [LeanStream]
    resolves the same registry without retaining parsed records. Its output must
    pass the ordinary kernel checker. A general source-translation/Lean round-trip
    theorem and recursive termination certification are not asserted here.
    Parameter/universe layouts outside the supported shared form and
    unsafe declarations are refused. No recursor signature is emitted as an
    axiom. All translation recursion uses the existing partial fixpoint. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes UnivConstraintType Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanMutualNativeFix.
From MetaRocq.Export Require LeanNorm.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

Definition mutual_with_recs (i : xind) rs : xind :=
 {| xi_name := xi_name i; xi_univs := xi_univs i; xi_type := xi_type i;
    xi_nparams := xi_nparams i; xi_nindices := xi_nindices i;
    xi_recursive := xi_recursive i; xi_ctors := xi_ctors i; xi_recs := rs |}.

Fixpoint mutual_resolve_members st (types : list linductive_val) ctors : ires (rstate * list xind) :=
 match types with
 | [] => IOk (st,[])
 | i::rest =>
   ilet _ := r_unsafe (iv_isUnsafe i) in
   ilet name := r_name st (iv_name i) in
   ilet st := reserve st name in
   let mine := filter (fun c => N.eqb (cv_induct c) (iv_name i)) ctors in
   if negb (forallb2 N.eqb (map cv_name mine) (iv_ctors i))
   then IReject "mutual constructor inventory mismatch" else
   ilet (st,cs) := r_ctors name i (st,[]) mine 0 in
   ilet ty := r_expr st (iv_type i) in
   ilet us := r_params st (iv_levelParams i) in
   let member := {| xi_name := name; xi_univs := us; xi_type := ty;
      xi_nparams := N.to_nat (iv_numParams i); xi_nindices := N.to_nat (iv_numIndices i);
      xi_recursive := iv_isRec i; xi_ctors := cs; xi_recs := [] |} in
   ilet (st,members) := mutual_resolve_members st rest ctors in
   IOk (st,member::members)
 end.

Definition mutual_recursion_flags_agree flags :=
 match flags with
 | [] => true
 | first::rest => forallb (Bool.eqb first) rest
 end.

(** [Finite] is required by native mutual fixpoints even for nonrecursive
    Lean source blocks. Source [isRec] is therefore recovered from the checked
    constructor fields, rather than from PCUIC's different finiteness flag. *)
Fixpoint mutual_ind_occurs (key : kername) (t : term) : bool :=
 match t with
 | tInd ii _ | tConstruct ii _ _ => Kername.eqb key (inductive_mind ii)
 | tProd _ a b | tLambda _ a b | tCast a _ b => mutual_ind_occurs key a || mutual_ind_occurs key b
 | tLetIn _ a ty b => mutual_ind_occurs key a || mutual_ind_occurs key ty || mutual_ind_occurs key b
 | tApp f xs => mutual_ind_occurs key f || existsb (mutual_ind_occurs key) xs
 | tCase ci p c bs => Kername.eqb key (inductive_mind (ci_ind ci)) ||
     existsb (mutual_ind_occurs key) (pparams p) || mutual_ind_occurs key (preturn p) ||
     (match pinvert p with Some xs => existsb (mutual_ind_occurs key) xs | None => false end) ||
     mutual_ind_occurs key c || existsb (fun b => mutual_ind_occurs key (bbody b)) bs
 | tProj p c => Kername.eqb key (inductive_mind (proj_ind p)) || mutual_ind_occurs key c
 | tFix ds _ | tCoFix ds _ => existsb (fun d => mutual_ind_occurs key (dtype d) || mutual_ind_occurs key (dbody d)) ds
 | tArray _ xs default ty => existsb (mutual_ind_occurs key) xs || mutual_ind_occurs key default || mutual_ind_occurs key ty
 | _ => false
 end.

Definition mutual_block_recursive key bodies :=
 existsb (fun b => existsb (fun c => existsb
   (fun d => mutual_ind_occurs key (decl_type d) ||
     match decl_body d with Some body => mutual_ind_occurs key body | None => false end)
   c.(Env.cstr_args)) b.(Env.ind_ctors)) bodies.

Definition mutual_resolve_block st types ctors recs : ires (rstate * list xind) :=
 if negb (mutual_recursion_flags_agree (map iv_isRec types) &&
     forallb (fun i => forallb2 N.eqb (iv_all i) (map iv_name types)) types &&
     forallb (fun r => forallb2 N.eqb (rv_all r) (map iv_name types)) recs)
 then IReject "mutual family inventory mismatch" else
 if negb (forallb (fun c => existsb (fun i => N.eqb (cv_induct c) (iv_name i)) types) ctors)
 then IReject "mutual constructor owner mismatch" else
 ilet (st,members) := mutual_resolve_members st types ctors in
 ilet (st,rs) := r_nested_recs (st,[]) recs in
 ilet first := hd_i members in
 ilet source_first := hd_i types in
 let count := List.length members in
 let nested := List.length rs - count in
 let total := count + nested in
 let auxiliary_names := map (nested_rec_name (xi_name first)) (seq 1 nested) in
 let auxiliary := filter (fun r => existsb (name_eqb (xrec_name r)) auxiliary_names) rs in
 let minors := fold_left (fun n r => n + List.length (xrec_rules r)) rs 0 in
 if negb (N.eqb (iv_numNested source_first) (N.of_nat nested) &&
    forallb (fun i => N.eqb (iv_numNested i) (iv_numNested source_first)) types &&
    (Nat.eqb nested 0 || xi_recursive first) &&
    Nat.eqb (List.length rs) total &&
    Nat.eqb (List.length auxiliary) nested &&
    forallb (fun n => existsb (fun r => name_eqb (xrec_name r) n) auxiliary) auxiliary_names &&
    forallb (fun r => Nat.eqb (xrec_nmotives r) total &&
      Nat.eqb (xrec_nparams r) (xi_nparams first) &&
      Nat.eqb (xrec_nminors r) minors) rs &&
    forallb (fun i => existsb (fun r => name_eqb (xrec_name r) (xi_name i ++ [NStr "rec"])%list &&
      Nat.eqb (xrec_nindices r) (xi_nindices i) &&
      forallb2 (fun q c => name_eqb (xru_ctor q) (xk_name c) &&
        Nat.eqb (xru_nfields q) (xk_nfields c)) (xrec_rules r) (xi_ctors i)) rs) members)
 then IReject "mutual recursor inventory mismatch" else
 let members := map (fun i => mutual_with_recs i
      (filter (fun r => name_eqb (xrec_name r) (xi_name i ++ [NStr "rec"])%list ||
        (name_eqb (xi_name i) (xi_name first) &&
         existsb (name_eqb (xrec_name r)) auxiliary_names)) rs)) members in
 IOk (fold_left (fun st i => push_decl st (XDInd i)) members st,members).

Fixpoint mutual_resolve_lines st groups lines : ires (rstate * list (list xind)) :=
 match lines with
 | [] => IOk (st,List.rev groups)
 | LDecl (LInductive (i::j::rest) ctors recs)::ls =>
   ilet (st,group) := mutual_resolve_block st (i::j::rest) ctors recs in
   mutual_resolve_lines st (group::groups) ls
 | l::ls => ilet st := r_line st l in mutual_resolve_lines st groups ls
 end.

Definition mutual_group_for (groups : list (list xind)) n :=
 find (fun group => existsb (fun i => name_eqb (xi_name i) n) group) groups.
Fixpoint mutual_member_index n (members : list xind) : option nat :=
 match members with [] => None | i::rest =>
   if name_eqb n (xi_name i) then Some 0 else option_map S (mutual_member_index n rest)
 end.

Lemma mutual_member_index_sound name members j :
 mutual_member_index name members = Some j ->
 exists member, nth_error members j = Some member /\ xi_name member = name.
Proof.
 revert j. induction members as [|member rest IH]; intros j selected; cbn in selected; [discriminate|].
 destruct (name_eqb name (xi_name member)) eqn:same.
 - inversion selected; subst. exists member. split; [reflexivity|].
   symmetry. now apply LeanNorm.name_eqb_eq.
 - destruct (mutual_member_index name rest) as [k|] eqn:found; cbn in selected; [|discriminate].
   inversion selected; subst. destruct (IH k eq_refl) as [member' [place correct]].
   exists member'. split; [exact place|exact correct].
Qed.

Definition mutual_build_ctor (env : uenv) (uctx : universes_decl) (mask : N) (k : kername) (member : nat) (nparams : nat)
    (params : Env.context) (st : istate) (c : xctor) : M (Env.constructor_body * istate) :=
  mlet (cty, st) := translate_annotated st env (xk_type c) in
  let cparams := firstn nparams (fst (products cty)) in
  if negb (Nat.eqb (List.length cparams) nparams) then mreject "constructor parameter telescope mismatch" else
  mlet st := (if existsb (fun '(p, c) => negb (same_term (decl_type p) (decl_type c))) (combine params cparams)
    then
      mlet last := mlift (nth_i params (nparams - 1)) in
      mlet claimed := annotate (st_globals st) [] (prods params (lift0 1 (decl_type last))) in
      mlet body := annotate (st_globals st) []
        (lambdas (map (fun '(p, c) => Env.vass (decl_name p) (decl_type c)) (combine params cparams)) (rel 0)) in
      mlet s := sort_of (st_globals st) [] claimed in
      mret (push st (ctor_params_name (xk_name c) mask) (Env.ConstantDecl {| Env.cst_type := claimed;
        Env.cst_body := Some body; Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None; Env.cst_height := definition_height st (Some body); Env.cst_abbrev := false  |}))
    else mret st) in
  mlet cty := mlift (rename params cty) in
  let '(cds, result) := products cty in
  mlet fields := mlift (drop nparams cds) in
  if negb (Nat.eqb (List.length fields) (xk_nfields c)) then mreject "constructor field count mismatch" else
  let '(h, args) := deapp result in
  mlet _ := (match h with
    | tInd j _ => if eq_inductive j (mkInd k member) then mret tt else mreject "constructor result is not its inductive"
    | _ => mreject "constructor result is not its inductive"
    end) in
  mlet indices := mlift (drop nparams args) in
  mret ({| Env.cstr_name := show_name (xk_name c); Env.cstr_args := List.rev fields;
           Env.cstr_indices := indices; Env.cstr_type := cty; Env.cstr_arity := xk_nfields c |}, st).


Definition mutual_finish_body (body : Env.one_inductive_body) ctors :=
 let covered cd := forallb (fun '(j,d) => is_irrelevant d ||
     existsb (is_rel j) (Env.cstr_indices cd))
     (combine (seq 0 (List.length (Env.cstr_args cd))) (Env.cstr_args cd)) in
 {| Env.ind_name := Env.ind_name body; Env.ind_indices := Env.ind_indices body;
    Env.ind_sort := Env.ind_sort body; Env.ind_type := Env.ind_type body;
    Env.ind_kelim := if negb (Sort.is_sprop (Env.ind_sort body)) ||
      (Nat.leb (List.length ctors) 1 && forallb covered ctors) then IntoAny else IntoSProp;
    Env.ind_ctors := ctors; Env.ind_projs := []; Env.ind_relevance := Env.ind_relevance body |}.

Definition mutual_build_arities st env first members : M (list Env.one_inductive_body * Env.context * istate) :=
 mlet (first_ty,st) := translate_annotated st env (xi_type first) in
 let params := firstn (xi_nparams first) (fst (products first_ty)) in
 mlet (bodies,st) := smap (fun st i =>
   if negb (Nat.eqb (xi_nparams i) (xi_nparams first) &&
      forallb2 name_eqb (xi_univs i) (xi_univs first))
   then mdecline "mutual parameter/universe mismatch" else
   mlet (ty,st) := translate_annotated st env (xi_type i) in
   let '(ds,result) := products ty in
   if negb (Nat.eqb (List.length ds) (xi_nparams i + xi_nindices i) &&
     forallb2 (fun p q => same_term (decl_type p) (decl_type q)) params (firstn (xi_nparams i) ds))
   then mdecline "mutual arity telescope mismatch" else
   mlet ty := mlift (rename params ty) in
   mlet indices := mlift (drop (xi_nparams i) ds) in
   mlet s := (match result with tSort s => mret s | _ => mreject "mutual arity not a sort" end) in
   mret ({| Env.ind_name := show_name (xi_name i); Env.ind_indices := List.rev indices;
      Env.ind_sort := s; Env.ind_type := ty; Env.ind_kelim := IntoSProp;
      Env.ind_ctors := []; Env.ind_projs := []; Env.ind_relevance := relevance_of_sort s |},st)
 ) st members in mret (bodies,params,st).

Definition mutual_build_inductive st env uctx mask first members : M istate :=
 let owner := kn (xi_name first) mask in
 let keys := map (fun i => kn (xi_name i) mask) members in
 let st := set_busy st (fold_left (fun s k => KernameSet.add k s) keys (st_busy st)) in
 mlet (bodies,params,st) := mutual_build_arities st env first members in
 let make bodies := Env.InductiveDecl {| Env.ind_finite := Finite;
    Env.ind_npars := xi_nparams first; Env.ind_npars_rec := xi_nparams first;
    Env.ind_params := List.rev params; Env.ind_bodies := bodies;
    Env.ind_universes := uctx; Env.ind_variance := None |} in
 let st := add_global st owner (make bodies) in
 mlet (finished,st) := smap2 (fun st '(j,i) body =>
   mlet (ctors,st) := smap (mutual_build_ctor env uctx mask owner j (xi_nparams first) params) st (xi_ctors i) in
   mret (mutual_finish_body body ctors,st)) st (combine (seq 0 (List.length members)) members) bodies in
 if negb (Bool.eqb (mutual_block_recursive owner finished) (xi_recursive first))
 then mreject "mutual recursion metadata mismatch" else
 let st := push st owner (make finished) in
 let st := set_busy st (fold_left (fun s k => KernameSet.remove k s) keys (st_busy st)) in
 let keys := (keys ++ flat_map (fun i => map (fun c => kn (xk_name c) mask) (xi_ctors i)) members)%list in
 mret (set_done st (fold_left (fun s k => KernameSet.add k s) keys (st_done st))).

(** Direct representation of a recursor group by a native mutual fixpoint. *)
Definition mutual_fix_defs := native_mutual_definitions.

Definition build_mutual_recursors (st : istate) (env : uenv) (uctx : universes_decl)
    (mask : N) (i : xind) (members : list xind) : M istate :=
  let main := kn_rec (nested_rec_name (xi_name i) 0) mask in
  let is_main := fun r => Kername.eqb (kn_rec (xrec_name r) mask) main in
  let rs := (filter is_main (xi_recs i) ++ filter (fun r => negb (is_main r)) (xi_recs i))%list in
  let keys := map (fun r => kn (xrec_name r) mask) rs in
  let rec_keys := map (fun r => kn_rec (xrec_name r) mask) rs in
  let st := set_busy st (fold_left (fun b k => KernameSet.add k b) keys (st_busy st)) in
  mlet (types, st) := smap (nested_rec_signature env uctx mask) st rs in
  mlet (bodies, st) := smap2 (nested_rec_body i env) st rs types in
  mlet own := mlift (instance_of (map snd env)) in
  if existsb (fun d => existsb (fun k => bad_self_reference k own (dbody d)) rec_keys) bodies
  then mdecline "universe-changing nested recursor call" else
  let group := combine rec_keys bodies in
  let primary_keys := map (fun m => kn_rec (xi_name m ++ [NStr "rec"])%list mask) members in
  let primary := filter (fun kd => existsb (Kername.eqb (fst kd)) primary_keys) group in
  mlet auxiliary := order_nested_helpers (st_globals st)
    (filter (fun kd => negb (existsb (Kername.eqb (fst kd)) primary_keys)) group) in
  mlet inline := nested_inline_keys (st_globals st) auxiliary in
  (** Container majors belong to different inductive blocks. Close those
      helpers inside the primary mutual fixpoint, preserving the kernel's
      same-block restriction and leaving primary calls for simultaneous closure. *)
  mlet primary := mlift (imap (fun kd =>
    let '(k,d) := kd in
    ilet body := fold_left (fun acc child =>
      ilet body := acc in
      if nested_occurs (fst child) body then
        ilet helper := close_nested_rec (nested_closure_fuel (List.length auxiliary)) inline auxiliary child in
        IOk (nested_replace (fst child) helper 0 body)
      else IOk body) auxiliary (IOk (dbody d)) in
    IOk (k, {| dname := dname d; dtype := dtype d; dbody := body; rarg := rarg d |})) primary) in
  let definitions := mutual_fix_defs primary in
  mlet (_, st) := smap (fun st entry =>
    let '(j,(k,d)) := entry in
    let body := tFix definitions j in
    mlet body := annotate (st_globals st) [] body in
    mlet s := sort_of (st_globals st) [] (dtype d) in
    mret (tt, push st k (Env.ConstantDecl {| Env.cst_type := dtype d; Env.cst_body := Some body;
      Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None; Env.cst_height := definition_height st (Some body); Env.cst_abbrev := false  |}))) st (combine (seq 0 (List.length primary)) primary) in
  mlet (_, st) := smap (fun st kd =>
    let '(k,d) := kd in
    mlet body := mlift (close_nested_rec (nested_closure_fuel (List.length auxiliary)) inline
      (pending_nested_helpers (st_globals st) auxiliary) kd) in
    mlet body := annotate (st_globals st) [] body in
    mlet s := sort_of (st_globals st) [] (dtype d) in
    mret (tt, push st k (Env.ConstantDecl {| Env.cst_type := dtype d; Env.cst_body := Some body;
      Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None; Env.cst_height := definition_height st (Some body); Env.cst_abbrev := false  |}))) st auxiliary in
  let st := set_busy st (fold_left (fun b k => KernameSet.remove k b) keys (st_busy st)) in
  mret (set_done st (fold_left (fun b k => KernameSet.add k b) keys (st_done st))).

Section Translation.
Variable syms : symbols.
Variable groups : list (list xind).

Definition mutual_reference st env n us : M (term * istate) :=
 mlet s := mlift (symbol_of syms n) in
 let i := match s with SymI i | SymK i _ => Some i | _ => None end in
 match i with
 | None => step_translate syms st env (XConst n us)
 | Some i => match mutual_group_for groups (xi_name i) with
   | None => step_translate syms st env (XConst n us)
   | Some members =>
     mlet first := mlift (nth_i members 0) in
     mlet j := mlift (match mutual_member_index (xi_name i) members with
        Some j => IOk j | _ => IReject "missing mutual member" end) in
     mlet sorts := mlift (imap (level env) us) in
     if negb (Nat.eqb (List.length sorts) (List.length (symbol_univs s))) then mreject "mutual instance arity mismatch" else
     let mask := sort_mask sorts in
     mlet u := mlift (instance_of sorts) in
     mlet st := ensure st n mask in
     let ind := mkInd (kn (xi_name first) mask) j in
     mret ((match s with SymK _ k => tConstruct ind k u | _ => tInd ind u end),st)
   end
 end.

Definition mutual_ensure st n mask : M istate :=
 mlet s := mlift (symbol_of syms n) in
 let i := match s with SymI i | SymK i _ | SymR i _ => Some i | _ => None end in
 match i with
 | None => step_nested_ensure syms st n mask
 | Some i => match mutual_group_for groups (xi_name i) with
   | None => step_nested_ensure syms st n mask
   | Some members =>
     let key := kn_shared n mask in
     if KernameSet.mem key (st_done st) then mret st else
     mlet first := mlift (nth_i members 0) in
     match s with
     | SymR _ r =>
       if KernameSet.mem key (st_busy st) then
         if KernameMap.mem (kn_rec_shared n mask) (st_globals st) then mret st
         else mreject "cyclic mutual recursor signature" else
       mlet (env,uctx) := mlift (universe_context (xrec_univs r) mask) in
       build_mutual_recursors st env uctx mask (mutual_with_recs first (flat_map xi_recs members)) members
     | _ =>
       let owner := kn_shared (xi_name first) mask in
       if KernameSet.mem owner (st_busy st) then
         if KernameMap.mem owner (st_globals st) then mret st else mreject "cyclic mutual arity" else
       mlet (env,uctx) := mlift (universe_context (xi_univs first) mask) in
       mutual_build_inductive st env uctx mask first members
     end
   end
 end.

Definition mutual_step (c : call) : orec call cret (cret c) :=
 match c as c return orec call cret (cret c) with
 | CEnsure st n mask => mutual_ensure st n mask
 | CTranslate st env (XConst n us) => mutual_reference st env n us
 | c => step_nested syms c
 end.
End Translation.
