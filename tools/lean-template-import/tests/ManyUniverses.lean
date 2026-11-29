-- Genuine mutual declarations with thirteen universe parameters.
namespace ManyUniverses
universe u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
mutual
  inductive Left (A0 : Type u0) (A1 : Type u1) (A2 : Type u2) (A3 : Type u3) (A4 : Type u4) (A5 : Type u5) (A6 : Type u6) (A7 : Type u7) (A8 : Type u8) (A9 : Type u9) (A10 : Type u10) (A11 : Type u11) (A12 : Type u12) : Type (max u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) where
    | leaf : A0 → A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → Left A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12
    | next : Right A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 → Left A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12
  inductive Right (A0 : Type u0) (A1 : Type u1) (A2 : Type u2) (A3 : Type u3) (A4 : Type u4) (A5 : Type u5) (A6 : Type u6) (A7 : Type u7) (A8 : Type u8) (A9 : Type u9) (A10 : Type u10) (A11 : Type u11) (A12 : Type u12) : Type (max u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) where
    | next : Left A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 → Right A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12
end
end ManyUniverses
