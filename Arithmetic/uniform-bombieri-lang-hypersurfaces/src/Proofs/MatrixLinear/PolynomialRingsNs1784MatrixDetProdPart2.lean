module
public import Proofs.CoreArithmetic.PolynomialRingsNs1784CoreArithmeticMem
public import Proofs.CoreArithmetic.PolynomialRingsNs1784SumEq
public import Proofs.MatrixLinear.PolynomialRingsNs1784MatrixDetProd

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
open AbcStatement

private theorem matrix_det_prod_eq_lem_36 (P : Pair) (u : Fin P.n → P.K) :
    P.matrixDetDef_90 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u i)).det := by
  rw [Pair.matrixDetDef_90, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

private theorem matrix_det_prod_eq_lem_70 (P : Pair) (b : Fin (P.M + 1)) (σ₀ : Fin P.n → Fin (P.M + 1))
    (u : Fin P.n → P.K) (hdu : ∀ i j, P.deriv_sum_eq_of_coeff_lem j (u i) = P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)) :
    P.matrixDetDef_90 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)).det := by
  rw [matrix_det_prod_eq_lem_36]
  simp only [hdu]

theorem matrix_linear_ne_zero_of_matrix_det_lem_16 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (σ₀ : Fin P.n → Fin (P.M + 1))
    (h₀ : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.deriv_sum_eq_of_coeff_lem j (u i) = P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)) : P.matrixDetDef_90 u ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  rw [matrix_det_prod_eq_lem_70 P b σ₀ u hdu]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu0 i)) h₀

theorem matrix_linear_prop_of_matrix_det_lem_94 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (σ₀ : Fin P.n → Fin (P.M + 1))
    (h_step_hyp_41162 : ∀ σ : Fin P.n → Fin (P.M + 1),
      O.valuation (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ i) / P.x b)).det ≤
      O.valuation (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)).det)
    (h₀ : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.deriv_sum_eq_of_coeff_lem j (u i) = P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b))
    (w : Fin P.n → P.K) (hw : ∀ i, O.valuation (w i) = 1)
    (hws : ∀ i, ∃ s ∈ P.artin_galois_eq_lem_7100 b, O.valuation s = 1 ∧ s * w i ∈ P.artin_galois_eq_lem_7100 b) :
    P.matrixDetDef_90 w / P.matrixDetDef_90 u ∈ O := by
  have hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range fun l => P.x l / P.x b), a ∈ O :=
    fun a ha => core_arithmetic_mem_lem_1030 P O b hQ hx ha
  have hc : ∀ i, ∃ c : Fin (P.M + 1) → P.K, (∀ l, c l ∈ O) ∧
      ∀ D : Derivation ℚ P.K P.K, D (w i) / w i = ∑ l, c l * D (P.x l / P.x b) := by
    intro i
    obtain ⟨s, hs, hs₁, h_step_hyp_14074⟩ := hws i
    exact sum_eq_of_val_lem O (fun l => P.x l / P.x b) hA hs hs₁ h_step_hyp_14074 (hw i)
  choose C val_fld_5022 hC using hc
  have h_ideal_hyp_148 : P.matrixDetDef_90 w = (Matrix.of fun i j => ∑ l, C i l * P.deriv_sum_eq_of_coeff_lem j (P.x l / P.x b)).det := by
    rw [Pair.matrixDetDef_90]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hC i (P.deriv_sum_eq_of_coeff_lem j)
  have hmem :=
    matrix_det_sum_mem_lem O (fun l j => P.deriv_sum_eq_of_coeff_lem j (P.x l / P.x b)) σ₀ h_step_hyp_41162 h₀ C val_fld_5022
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, u i ∈ O := prod_mem fun i _ => (O.valuation_le_one_iff _).mp (hu i).le
  have key : ∀ X D p : P.K, X / (p⁻¹ * D) = p * (X / D) := fun X D p => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [h_ideal_hyp_148, matrix_det_prod_eq_lem_70 P b σ₀ u hdu, Finset.prod_inv_distrib, key]
  exact mul_mem mvpoly_poly_tot_deg_le_lem_206 hmem

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
