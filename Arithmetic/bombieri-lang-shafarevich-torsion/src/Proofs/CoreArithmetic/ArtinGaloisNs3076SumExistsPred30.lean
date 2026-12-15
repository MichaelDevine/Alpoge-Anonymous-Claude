module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs3076

open Module Polynomial
open scoped NNReal

def IsSumExistsPred30 : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (p : ℕ) (y : F)
  (β : ℕ → ArtinGaloisStruct462) (u : E), 0 < p → CoreArithmeticNs1794 s (v.comap (algebraMap E F)) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap ArtinGaloisStruct462 F (β j) * y ^ j = algebraMap E F u →
  (∀ x : F, ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) →
  (∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
    Finset.univ.sup fun j => v (algebraMap E F (a j))) →
  CoreArithmeticNs1794 s v

def ArtinGaloisNs2834 : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (v : Valuation F ℝ≥0) (g p : ℕ) (T : Fin g → E)
  (i : Fin g) (y : F) (β : ℕ → ArtinGaloisStruct462), MatrixLinearRelationsNs → FiniteDimensional E F →
  IsFrame (v.comap (algebraMap E F)) T → v y ≤ 1 → (∀ j < p, v (algebraMap ArtinGaloisStruct462 F (β j)) ≤ 1) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap ArtinGaloisStruct462 F (β j) * y ^ j = algebraMap E F (T i) →
  (∀ x : F, v x ≤ 1 → ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ) ∧
    ∀ j, v (algebraMap E F (a j)) ≤ 1) →
  IsFrame v (Function.update (algebraMap E F ∘ T) i y)

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs3076
