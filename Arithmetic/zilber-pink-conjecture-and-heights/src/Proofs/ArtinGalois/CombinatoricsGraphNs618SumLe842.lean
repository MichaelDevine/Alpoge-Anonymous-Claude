module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2710
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq476

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem sum_le_lem_842 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.ArtinGaloisStruct66 E s W) {N : ℕ} (hN : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) e) (polyDef_126 E s ((N : ℤ) - t) e) =
        (E.convex_measure_eq_lem_120 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (ArtinGaloisNs1528.sum_eq_lem_1948 E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have core_arithmetic_eq_lem_15176 := ArtinGaloisNs3116.sum_eq_lem_476 E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at core_arithmetic_eq_lem_15176
    rw [← core_arithmetic_eq_lem_15176, ih (by omega)]
    congr 1
    push_cast
    ring

end ArtinGaloisNs1896
end AnalyticZeroFree.Field
