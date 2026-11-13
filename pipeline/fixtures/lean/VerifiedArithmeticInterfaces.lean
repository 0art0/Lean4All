import Init

-- Keep the actual natural-number instance applications in the export so the
-- importer also generates their monomorphic interface declarations.
namespace VerifiedArithmetic

def modInterface (a b : Nat) : Nat := a % b
def bitAndInterface (a b : Nat) : Nat := a &&& b
def bitOrInterface (a b : Nat) : Nat := a ||| b
def bitXorInterface (a b : Nat) : Nat := a ^^^ b

end VerifiedArithmetic
