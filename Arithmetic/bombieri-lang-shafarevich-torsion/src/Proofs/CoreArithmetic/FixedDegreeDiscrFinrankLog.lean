import Proofs.WittSubspace.FixedDegreeWittSubspaceNs8

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open AbcStatement (ht logarithmicRadical)

def DiscrFinrankLogStruct44 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      mvpolyPolyIdealDef_30 B k

def IsCoreArithmeticEqPred1762 : Prop := ∀ r n : ℕ,
  DiscrFinrankLogStruct44 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def IsCoreArithmeticEqPred1194 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → IsCardExistsPred100 → (∀ d, SumStruct66 d (artinGaloisDef_40 d
  3)) →
  MvpolyPolyFinrankStruct4 → AbelianHeightsNs122 → IsCoreArithmeticEqPred1762

theorem core_arithmetic_eq_lem_12354 (h : IsCoreArithmeticEqPred1762) : SharpInequalityFixedDegree := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [mvpolyPolyIdealDef_30, discrFinrankLogDef_4, discr_rat] using this

end Arithmetic2.FixedDegree
