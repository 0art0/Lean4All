/- Exposed records with incidental literals should reduce their projections
   before native arithmetic probes. Relevant fields remain significant. -/
namespace ProjectionArithmetic

structure Packet (α : Type) where
  data : α
  noise : Nat
  proof : True

theorem hiddenProof : True := True.intro

theorem ignoredNoise (n : Nat) :
    (Packet.mk (α := Nat → Nat) (fun k => k + 1)
      (Nat.pow 2 100000) hiddenProof).data n = n + 1 := by rfl

theorem byteControl : (UInt8.ofNat 255).toNat = 255 := by rfl

theorem payloadControl :
    (Packet.mk (α := Nat) 7 (Nat.pow 2 100000) hiddenProof).data = 7 := by rfl

end ProjectionArithmetic
