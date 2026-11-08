-- Exported with lean4export and Lean 4.34.0.
-- A primitive projection must follow constructor-head eta elaboration.
inductive ProbeF (F : Type → Type) (A : Type) : Type 1 where
  | mk : F A → ProbeF F A

structure EtaProjection
    (H : ((Type → Type) → Type → Type 1) → Prop) : Prop where
  law : H ProbeF
