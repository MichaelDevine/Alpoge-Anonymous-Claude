module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
import Proofs.ArtinGalois.CombinatoricsGraphNs618SumProd20

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.ArtinGaloisNs2212.ArtinGaloisNs2204
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem sum_le_lem_1250 (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.ArtinGaloisStruct66 E s W) (hk : 1 ≤ k) (n : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 (ArtinGaloisNs1896.polyDef_126 E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
  classical
  have core_arithmetic_exists_lem_630 : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step ((m : ℝ) * s v - i)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (W (m - 2)) := by
    intro v m i hi
    apply ConvexMeasureNs826.core_arithmetic_le_lem_1328
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (core_arithmetic_exists_lem_630 v m i (Finset.mem_range.mp hi)).trans (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (hW.anti (by omega)))
      _ = (s v : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : ConvexMeasureNs826.matrixLinearDef_900 (ArtinGaloisNs1896.polyDef_126 E s (n - 2) 1) ≤ ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : ArtinGaloisNs1896.polyDef_126 E s (n - 2) 1 ≤ ArtinGaloisNs1896.artinGaloisDef_416 E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (ConvexMeasureNs826.core_arithmetic_le_lem_1328 hle).trans ?_
    unfold ArtinGaloisNs1896.artinGaloisDef_416
    rw [ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (ConvexMeasureNs2026.MatrixLinearNs254.matrix_det_ne_zero_lem_46 (ConvexMeasureNs2026.det_ne_zero_of_matrix_lem_50 (E.det v0) 1)), ConvexMeasureNs2026.sum_eq_lem_2432,
      Fin.sum_univ_one]
    apply ConvexMeasureNs826.core_arithmetic_le_lem_1328
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := ArtinGaloisNs1896.ArtinGaloisNs2712.sum_le_lem_118 E s (n - 1) (∑ v, s v + 1)
  have h2 := ArtinGaloisNs1896.ArtinGaloisNs2712.sum_le_lem_118 E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end AnalyticZeroFree.Field.ArtinGaloisNs2212.ArtinGaloisNs2204
