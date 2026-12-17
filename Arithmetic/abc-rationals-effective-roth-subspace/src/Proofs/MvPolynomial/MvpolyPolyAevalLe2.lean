import Proofs.MvPolynomial.MvpolyPolyMatrix143

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 MvPolynomial

theorem le_of_poly_aeval_lem_4 {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * AuxNs382 f * (AuxNs382 f + 1) ^ d * |α - x / y|) := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y ≠ 0 :=
      AuxNs6682.ne_zero_of_poly_lem_4 hfd hd hirr x y hy.ne'
  have aux_sym_9303 : 1 ≤ AuxNs382 f := by
    rw [← AuxNs6682.eq_of_poly_lem_282 d f]
    apply AuxNs6682.le_of_mvpoly_lem_173
    intro h
    apply hF0
    rw [h]
    simp [aux_sym_2598]
  have h_step_33407 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_step_8430 : |α| ≤ AuxNs382 f := AuxNs6682.le_of_poly_eval_lem_2 hfd (by omega) aux_sym_706 aux_sym_9303 h_step_33407
  have hrR : |(x : ℝ) / y| ≤ AuxNs382 f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := AuxNs6682.eval_le_of_poly_lem_5 hfd
      (by linarith : (1 : ℝ) ≤ AuxNs382 f + 1) hrR (by linarith : |α| ≤ AuxNs382 f
      + 1)
  rw [h_step_33407, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have aux_sym_6589 := AuxNs6682.eval_eq_of_poly_lem_15 (K := ℝ) hfd.le x y hY.ne'
  rw [aux_sym_6589, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem le_of_poly_aeval_lem_2 {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y ≠ 0 :=
      AuxNs6682.ne_zero_of_poly_lem_4 hfd hd hirr x y hy.ne'
  have aux_sym_9303 : 1 ≤ AuxNs382 f := by
    rw [← AuxNs6682.eq_of_poly_lem_282 d f]
    apply AuxNs6682.le_of_mvpoly_lem_173
    intro h
    apply hF0
    rw [h]
    simp [aux_sym_2598]
  have h_step_21006 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h_step_30515 : 0 < (d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < AuxNs382 f + 1 := by linarith
    have : (0 : ℝ) < AuxNs382 f := by linarith
    positivity
  have aux_sym_3753 : (1 : ℝ) ≤ |((aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ h_step_30515]
  calc (1 : ℝ) ≤ |((aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| := aux_sym_3753
    _ ≤ (y : ℝ) ^ d * (d * AuxNs382 f * (AuxNs382 f + 1) ^ d * |α - x / y|) :=
        le_of_poly_aeval_lem_4 hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d * (y : ℝ) ^ d) := by ring

end aux_sym_4781.AuxNs6450
