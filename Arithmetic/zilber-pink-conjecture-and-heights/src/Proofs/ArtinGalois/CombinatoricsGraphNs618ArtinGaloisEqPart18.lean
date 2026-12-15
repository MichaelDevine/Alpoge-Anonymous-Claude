module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart7
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2212
open ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem artin_galois_eq_of_matrix_det_lem_18 (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    ConvexMeasureNs2026.matrixDef_736 g e * ConvexMeasureNs2026.matrixDef_736 g⁻¹ e = 1 := by
  rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]

theorem matrix_det_ne_zero_lem_68 (E : h.ArtinGaloisNs1830 k) (v : Fin k) : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  exact one_ne_zero

theorem artin_galois_le_lem_582 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (a : ℤ) (e : ℕ) {U : h.W.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : CoreArithmeticNs170.Sub.pow (Fin e) U ≤ artinGaloisDef_416 E v a e := by
  rw [← CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_14 (artin_galois_eq_of_matrix_det_lem_18 (E.g v) (matrix_det_ne_zero_lem_68 E v) e) U]
  refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ?_
  rw [← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576]
  exact ConvexMeasureNs2026.convex_measure_le_lem_480 hU

theorem sum_le_lem_314 (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) :
    CoreArithmeticNs170.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (polyDef_126 E s n (2 * ∑ v, s v + 1)).convex_measure_eq_lem_4092
        (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_128]
  refine CoreArithmeticNs170.Sub.matrix_linear_le_lem_498 (le_iInf fun v => artin_galois_le_lem_582 E v _ _ fun i => ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℝ)) :=
      (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
    exact h1.trans (h2.trans h3)
  · rw [← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576]
    refine ConvexMeasureNs2026.convex_measure_le_lem_480 fun p => ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

end ArtinGaloisNs2212
end AnalyticZeroFree.Field
