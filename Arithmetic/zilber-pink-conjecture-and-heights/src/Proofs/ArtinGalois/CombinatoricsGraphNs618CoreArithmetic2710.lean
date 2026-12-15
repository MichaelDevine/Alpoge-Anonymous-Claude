module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart66
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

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
namespace ArtinGaloisNs1528
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

def coreArithmeticDef_2710 (E : h.ArtinGaloisNs1830 k) (R : Fin k → ℕ) (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R v)) : ConvexMeasureNs2026.Data2 h.W.M k where
  g := E.g
  det := E.det
  IsMatrixLePred24 := E.IsMatrixLePred24
  z := E.z
  R := R
  int := hR

theorem core_arithmetic_eq_lem_16650 (E : h.ArtinGaloisNs1830 k) (R : Fin k → ℕ) (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R v))
    (h₀ : E.MatrixLinearNs2764 (0, 1)) : (coreArithmeticDef_2710 E R hR).convex_measure_eq_lem_120 (0, 1) = E.convex_measure_eq_lem_120 (0, 1) := by
  have h₀' : (coreArithmeticDef_2710 E R hR).MatrixLinearNs2764 (0, 1) := h₀
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀', ← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀]
  have key := ConvexMeasureNs2026.sum_eq_lem_1406 E.toData2 (coreArithmeticDef_2710 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [coreArithmeticDef_2710]⟩) (fun v => by simp [coreArithmeticDef_2710])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem core_arithmetic_eq_lem_14562 (E : h.ArtinGaloisNs1830 k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (n * s v)) (e : ℕ) :
    (coreArithmeticDef_2710 E (fun v => n * s v) hR).polynomialRingsDef_1168 e = polyDef_126 E s n e := by
  simp only [ConvexMeasureNs2026.Data2.polynomialRingsDef_1168, polyDef_126, artinGaloisDef_416, coreArithmeticDef_2710]
  push_cast
  rfl

theorem sum_eq_lem_1948 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (n * s v)) (j : ℕ) :
    (E.convex_measure_eq_lem_120 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) (j + 1)) (polyDef_126 E s n (j + 1)) := by
  have h₀' : (coreArithmeticDef_2710 E (fun v => n * s v) hR).MatrixLinearNs2764 (0, 1) := h₀
  have key := CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 (coreArithmeticDef_2710 E (fun v => n * s v) hR) h₀' j
  rw [core_arithmetic_eq_lem_16650 E _ hR h₀, core_arithmetic_eq_lem_14562] at key
  have h_eq_hyp_1778 : ((coreArithmeticDef_2710 E (fun v => n * s v) hR).PolynomialRingsNs1248 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, coreArithmeticDef_2710, Finset.mul_sum]
  rw [h_eq_hyp_1778] at key
  exact key

end ArtinGaloisNs1528
end ArtinGaloisNs1896
end AnalyticZeroFree.Field
