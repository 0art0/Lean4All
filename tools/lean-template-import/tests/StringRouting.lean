import Init
/-! Shared-head conversion must compare String arguments before unfolding
    the recursion over a huge fuel. This also exercises conversion in binders. -/
namespace StringRouting
noncomputable def alias : String := "Lean"
noncomputable def alias2 : String := alias
noncomputable def sharedHead (s : String) : String :=
  Nat.rec s (fun _ result => result) (2 ^ 128)
theorem argument : sharedHead "Lean" = sharedHead alias := rfl
theorem underBinder : (fun (_ : Nat) => sharedHead "Lean") =
    (fun (_ : Nat) => sharedHead alias2) := rfl
noncomputable def ignore (_ : String) : String := "Lean"
theorem declinedArguments : ignore "Lean" = ignore "Leam" := rfl
end StringRouting
