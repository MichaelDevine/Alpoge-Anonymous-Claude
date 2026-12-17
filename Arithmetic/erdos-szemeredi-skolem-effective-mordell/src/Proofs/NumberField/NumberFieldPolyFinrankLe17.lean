import Proofs.NumberField.NumberFieldPlacePolyLe16
import Proofs.NumberField.NumberFieldPolyMatrixEqZero3
import Proofs.Polynomial.PolyMatrixDetLe8
import Proofs.NumberField.NumberFieldPolyLogLe

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem poly_finrank_le_of_number_field_lem_2 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, numberFieldDef_78 (q.coeff i) ≤ h) {y : ℂ}
    (hy : (q.map σ).eval y = 0) :
    ‖y‖ ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
  have hG : (1 : ℝ) ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q.natDegree])
      (one_le_pow₀ (by norm_num))
  by_cases hy1 : ‖y‖ ≤ 1
  · exact hy1.trans hG
  have hy0 : y ≠ 0 := fun h0 => hy1 (by simp [h0])
  letI : Invertible y := invertibleOfNonzero hy0
  have hr : q.reverse ≠ 0 := mt reverse_eq_zero.1 hq
  have h_step_3492 : ∀ i, numberFieldDef_78 (q.reverse.coeff i) ≤ h := fun i => by
    rw [coeff_reverse]
    exact hh _
  have h_step_52497 : (q.reverse.map σ).eval y⁻¹ = 0 := by
    rw [eval_map]
    have h1 := (eval₂_reverse_eq_zero_iff σ y q).2 (by rwa [eval_map] at hy)
    simpa [invOf_eq_inv] using h1
  have hb := aux_lem_11964 K σ q.reverse h hr h_step_3492 y⁻¹ (inv_ne_zero hy0) h_step_52497
  have hpos : 0 < ((q.reverse.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
    positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [norm_inv, one_div, inv_le_inv₀ hpos hy'] at hb
  have aux_sym_8921 : (q.reverse.natDegree : ℝ) + 1 ≤ (q.natDegree : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (reverse_natDegree_le q) 1
  calc ‖y‖ ≤ _ := hb
    _ ≤ _ := by gcongr

theorem complex_eval_ne_zero_of_number_field_lem_2 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, numberFieldDef_78 (q.coeff i) ≤ h) {x : ℝ}
    (hx : ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) < x) :
    q.eval₂ σ (x : ℂ) ≠ 0 := by
  intro h0
  have h1 := poly_finrank_le_of_number_field_lem_2 σ hq hh (y := (x : ℂ)) (by rwa [eval_map])
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self x]

theorem eval_le_of_number_field_poly_lem_2 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D₀ h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (j : K)
    (hc : ∀ i, numberFieldDef_78 ((c i).eval j) ≤ h) :
    numberFieldDef_78 ((polyDef_55 D₀ c e).eval j) ≤
      auxDef_6472 ((2 * auxDef_7611 s D₀) ^ s) (auxDef_13713 s D₀) (auxDef_1522 s m D₀ h) := by
  rw [poly_coeff_lem_16]
  have hH := (aux_lem_29321 K (Fin s → Fin (2 * auxDef_7611 s D₀)) (auxDef_13713 s D₀)
    (auxDef_1522 s m D₀ h) (polyMatrixDef_10 D₀ (fun i => (c i).eval j) e)
    (poly_le_lem_33 D₀ _ e) (coeff_le_of_number_field_lem D₀ h _ e he hc)).1
  have hcard : Fintype.card (Fin s → Fin (2 * auxDef_7611 s D₀)) = (2 * auxDef_7611 s D₀) ^ s := by simp
  rw [hcard] at hH
  exact hH _ _

end aux_sym_5167.AuxNs191.AuxNs80
