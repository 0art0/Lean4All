structure ProjectionCarrier where
  predicate : Prop

theorem localDefinitionProjection (P : Prop)
    (get : ∀ s : ProjectionCarrier, s.predicate) : True → P :=
  let predicate := ∃ _h : True, P
  let carrier : ProjectionCarrier := ⟨predicate⟩
  fun _ => (get carrier).2
