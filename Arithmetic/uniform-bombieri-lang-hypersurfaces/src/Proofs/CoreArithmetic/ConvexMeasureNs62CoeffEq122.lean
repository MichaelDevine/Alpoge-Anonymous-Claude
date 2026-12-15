module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1996
import all Proofs.ComplexAnalytic.CorollariesConvexMeasureExists

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ} {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p}
  {m : matrixZmodDef_32 p → Fin r → Fin r → matrixZmodPrimeDef p} {R : matrixZmodDef_32 p → ℍ → ℍ → ℂ}

theorem coeff_eq_lem_122 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0) {ψ ψ' : matrixZmodDef_32 p} (hψ : ψ.det = t)
    (hψ' : ψ'.det = t) (k : ℤ) : c ψ' k 0 = c ψ k 0 := by
  have hu : IsUnit ψ.det := (hψ ▸ ht).isUnit
  have hg : (ψ' * ψ⁻¹).det = 1 := by
    rw [det_mul, hψ', ← hψ, mul_comm, det_nonsing_inv_mul_det _ hu]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 ⟨ψ' * ψ⁻¹, hg⟩ 1 k 0
  simpa [Matrix.mul_assoc, nonsing_inv_mul _ hu] using h

theorem core_arithmetic_prop_lem_1142 (hF : IsMatrixPrimeSumExistsPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (hO : IsAnalyticOrderEqZeroPred) (hS : IsCardEqZeroPred4)
    (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0) (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) :
    IsAnalyticOrderDetMatrixNePred t R := by
  intro ψ ψ' τ₁ τ₂ hψ hψ' hX
  obtain ⟨s, hs, hsum⟩ := matrix_det_sum_mem_lem_6 matrix_eq_zero_lem_168 hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have mvpoly_poly_tot_deg_le_lem_206 := analytic_order_sum_prod_mem_lem_2 (Finset.univ.filter fun ψ : matrixZmodDef_32 p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.complex_analytic_eq_of_det_lem_2 (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq matrix_eq_zero_lem_168 H ht τ₁] at mvpoly_poly_tot_deg_le_lem_206
  rw [analytic_order_sum_prod_mem_lem hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at mvpoly_poly_tot_deg_le_lem_206
  have hle := fun (φ : matrixZmodDef_32 p) (hφ : φ.det = t) =>
    complex_analytic_le_of_sum_lem _ _ (fun ψ => (24 * ∑ X ∈ s, mvpolyPolyMvpolyDef_148 c ψ X).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩)
      (fun ψ' hψ' => h.analytic_order_sum_le_of_matrix_det_lem_4 hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs) mvpoly_poly_tot_deg_le_lem_206.ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle ψ' hψ'), (hle ψ hψ).trans
    (le_trans ?_ (h.analytic_order_sum_le_of_matrix_det_lem_4 hF H hψ' τ₁ τ₂ s hs))⟩
  refine Nat.cast_le.2 (Int.toNat_le_toNat (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X hXs => ?_) (by norm_num)))
  by_cases hM : SchemesCurvesNs516 ψ X
  · unfold mvpolyPolyMvpolyDef_148
    rw [hX X (hs X hXs).1 hM, coeff_eq_lem_122 H ht hψ hψ']
  · rw [(complex_analytic_eq_zero_of_matrix_det_lem H hψ (hs X hXs).1.1).2 hM]
    exact (complex_analytic_eq_zero_of_matrix_det_lem H hψ' (hs X hXs).1.1).1

theorem core_arithmetic_prop_lem_516 (hE : ArtinGaloisHomogenizeNs) (hF : IsMatrixPrimeSumExistsPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (hO : IsAnalyticOrderEqZeroPred)
    (hSt : IsCardEqZeroPred4) (hI : DiffCardAbsStruct) (hL : IsMatrixLogPrimeLePred) (hH : IsLogSumLePred12)
    (hD : IsLogExpSumLePred) (hS : IsNormAbsLePred6) : IsPrimeZmodExistsPred16 := by
  intro p _ t hp ht
  obtain ⟨N₀, m₀, c, F, H⟩ := hE p t hp ht
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.matrix_linear_exists_lem_1446 hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      prop_fld_472 := h.prop_fld_472
      level := h.level
      tensor := h.tensor
      twist := h.twist
      convex_measure_eq_of_cont_lem_46 := h.convex_measure_eq_of_cont_lem_46
      matrix_linear_le_of_mvpoly_poly_lem_2 := h.matrix_linear_le_of_mvpoly_poly_lem_2
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.matrix_linear_ne_zero_lem_18 hF matrix_eq_zero_lem_168 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size matrix_eq_zero_lem_168 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ },
    core_arithmetic_prop_lem_1142 hF matrix_eq_zero_lem_168 hO hSt H ht h⟩

end Corollaries.ConvexMeasureNs62
