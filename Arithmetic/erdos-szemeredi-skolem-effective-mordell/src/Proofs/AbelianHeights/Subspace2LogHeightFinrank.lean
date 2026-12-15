module
public import Proofs.WittSubspace.Subspace2WittSubspace416

public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

private theorem log_height_finrank_eq_lem_14 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, relativeLogHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem log_height_finrank_eq_lem_26 {K : Type} [Field K] [NumberField K] (a : K) :
    wittSubspaceDef_416 a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have coeff_ne_zero_of_val_lem : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [wittSubspaceDef_416, formHeight, h1, log_height_finrank_eq_lem_14 _ coeff_ne_zero_of_val_lem, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem abelian_heights_eq_lem_248 : LogHeightFinrankStruct26 :=
  ⟨fun _ _ _ a => log_height_finrank_eq_lem_26 a, fun _ _ _ _ x hx => log_height_finrank_eq_lem_14 x hx⟩

end Arithmetic2.Roth.Subspace2
