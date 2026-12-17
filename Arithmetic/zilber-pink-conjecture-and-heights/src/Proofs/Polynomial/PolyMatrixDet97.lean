import Proofs.IntermediateField.IntermediateFieldFinrankRingHomLe4
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero14
import Proofs.MvPolynomial.MvpolyPolyMatrixLe21
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Filter aux_sym_6671.L aux_sym_6671.H
open Module (finrank)

open Polynomial in
theorem aux_sym_10171 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (red : auxDef_12687) (aux_sym_807 : auxDef_2420) (aux_sym_2767 : auxDef_1901) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_5355 : aux_sym_298.auxDef_229) (cn : aux_sym_10665.auxDef_10560) (lo : Z.auxDef_9967) (aux_sym_6083 : complexNormExpDef_22)
    (aux_sym_8744 : mvpolyComplexNormDef_7) (aux_sym_8719 : auxDef_3471) (S : aux_sym_10109) : auxDef_927 S := fun D => by
  generalize S.C D = M
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have b := (M.base 3 three_pos dvd_rfl).1
  obtain ⟨k, hk⟩ := eventually_filter_le_lem_4 aux_sym_807 aux_sym_2767 aux_sym_5355 cn lo aux_sym_6083 aux_sym_8719 c b
  obtain ⟨c₀, PP, c0, aux_sym_5928⟩ := red D
  obtain ⟨k₁, aux_sym_5336, h1⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset PP).2 fun P _ => hk P c₀ c0)).exists
  obtain ⟨c₁, h2⟩ := mvpoly_complex_eq_zero_lem_3 (D := D) aux_sym_8744 ((aux_sym_9261 D.L ℤ).det.natAbs ^ 2)
  obtain ⟨e, he⟩ := eval_le_of_poly_lem_4 (((C (k : ℝ) + 1) * (C (M.r 3 : ℝ) * (X * X) + X) ^ k₁ + X) ^ c₁)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at he
  refine ⟨e, fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := aux_sym_5928 y hi.1
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 hγ
  obtain ⟨o', ws', md'⟩ := aux_sym_122.aux_sym_79 aux_lem_8125 aux_lem_25332 g o
  have aux_sym_5940 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have aux_sym_5471 : 2 ≤ X₀ := by linarith
  have aux_sym_6612 : 0 ≤ (M.r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : (M.r 3 : ℝ) * (finrank ℚ F * η) ≤ M.r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) aux_sym_5940 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, aux_sym_2778, aux_sym_4826⟩ := h1 P hP _ _ B (M.r 3 * (X₀ * X₀) + X₀) r o' (aux_sym_122.aux_lem_17073 g d) (by linarith) (by linarith) (by
    rw [Z.aux_sym_4567.eq_of_complex_finset_lem b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth aux_sym_1524 hi ho))
  rw [md'] at aux_sym_4826
  have aux_sym_8426 : 2 ≤ (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have aux_sym_3336 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at aux_sym_2778 aux_sym_4826 aux_sym_8426 mono
  have h_step_4370 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) aux_sym_4826
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N aux_sym_5026 n m => ?_⟩
  obtain ⟨x, x1, aux_sym_9368⟩ := ws'.ge ⟨aux_sym_5026.hom.2 _ o'.1, m⟩
  replace aux_sym_9368 : aux_sym_47 γ x = aux_sym_4062 α *ᵥ aux_sym_47 γ y := aux_sym_9368
  have aux_sym_8370 := (aux_sym_9324.aux_sym_5088 (aux_sym_298.aux_sym_9507.aux_lem_7335 (inv_mem hγ))).mul (aux_sym_5026.mul (aux_sym_9324.aux_sym_5088 g))
  rw [one_mul, mul_one] at aux_sym_8370
  have ex : W.aux_sym_816 (aux_sym_5088 γ⁻¹ * (α * aux_sym_5088 γ)) y = x := by
    show aux_sym_4062 (aux_sym_5088 γ⁻¹ * (α * aux_sym_5088 γ)) *ᵥ y = x
    rw [aux_eq_lem_15563, aux_eq_lem_15563, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_122.aux_eq_lem_9447, aux_sym_122.aux_eq_lem_9447, ← aux_sym_9368, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
  have aux_sym_7014 := z _ _ aux_sym_8370.hom aux_sym_8370.aux_sym_9054 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 aux_sym_8370.aux_sym_9054.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, aux_sym_4847⟩ := (b.sep x x1.1 _ (aux_sym_122.aux_sym_7798 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at aux_sym_7014
  rw [← aux_sym_9368, aux_sym_4847]
  exact (aux_eq_lem_10476 hΦ s (M.θ 3 x ∘ I)).trans (by rw [aux_sym_7014, mul_zero])

end aux_sym_6671.aux_sym_2639.aux_sym_4937
