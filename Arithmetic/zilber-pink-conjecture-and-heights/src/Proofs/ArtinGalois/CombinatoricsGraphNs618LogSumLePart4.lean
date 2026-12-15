module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspace960
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart15
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe842
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq1818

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

theorem log_sum_le_lem_14 {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.ConvexMeasureNs104 G →
      h.sumDef_304 G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.sumDef_304 (convexMeasureDef_810 h i G) + h.sumDef_304 (coreArithmeticDef_298 h q G))
    (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.ArtinGaloisStruct66 E s W)
    {N : ℕ} (hN : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (N * s v)) (t : ℕ) :
    h.sumDef_304 (polyDef_126 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.sumDef_304 ((E.convex_measure_eq_lem_120 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.sumDef_304 (polyDef_126 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (sum_eq_lem_1818 E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := artin_galois_eq_lem_1186 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have IsPolyCoeffNatDegLePred6 : h.sumDef_304 (coreArithmeticDef_298 h sg (polyDef_126 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.sumDef_304 (polyDef_126 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, h.sumDef_304 (convexMeasureDef_810 h i (polyDef_126 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.sumDef_304 ((E.convex_measure_eq_lem_120 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := artin_galois_eq_lem_1186 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := sum_le_lem_842 E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [convexMeasureDef_810, hte, matrix_eq_lem_1866, matrix_linear_eq_of_mvpoly_poly_lem_12]
    congr 3
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [IsPolyCoeffNatDegLePred6, Finset.sum_congr rfl hgr] at key
  exact key

end ArtinGaloisNs1896
end AnalyticZeroFree.Field
