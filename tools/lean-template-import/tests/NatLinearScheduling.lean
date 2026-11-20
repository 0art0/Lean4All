import Init.Data.Nat.Internal.Linear

/- Keep the original core theorem and its full dependency proof closure in this
   scheduling regression. Projecting the result of a course-of-values recursor
   does not make Nat.mul a dictionary getter. -/
open Nat.Internal.Linear
namespace NatLinearScheduling

theorem control (ctx : Context) (e : Expr) (k : Nat) (p : Poly) :
    (Expr.toPoly.go k e p).denote ctx = k * e.denote ctx + p.denote ctx :=
  Expr.denote_toPoly_go ctx e

end NatLinearScheduling
