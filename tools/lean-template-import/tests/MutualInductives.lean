/- Lean 4.34.0. Export with lean4export MutualInductives -- treeLeaf forestEmpty alphaSeed.
   The generated recursors include all mutual motives/minors. -/
universe u
mutual
  inductive MutualTree (A : Type u) : Type u where
    | leaf : A → MutualTree A
    | node : MutualForest A → MutualTree A
  inductive MutualForest (A : Type u) : Type u where
    | nil : MutualForest A
    | cons : MutualTree A → MutualForest A → MutualForest A
end

def treeLeaf : MutualTree Bool := .leaf true
def forestEmpty : MutualForest Bool := .nil

mutual
  inductive MutualAlpha : Type where
    | seed : MutualAlpha
    | fromBeta : MutualBeta → MutualAlpha
  inductive MutualBeta : Type where
    | fromGamma : MutualGamma → MutualBeta
  inductive MutualGamma : Type where
    | fromAlpha : MutualAlpha → MutualGamma
end

def alphaSeed : MutualAlpha := .seed
