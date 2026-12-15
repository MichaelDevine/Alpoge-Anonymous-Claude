import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

namespace Corollaries.CoreArithmeticNs3564

open Matrix
open scoped MatrixGroups Classical

namespace MatrixLinearNs2258

variable {p : ℕ}

theorem matrix_det_eq_lem_362 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (matrix_eq_zero_lem_168 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [Matrix.trace_fin_two] at matrix_eq_zero_lem_168
  have hd : J 1 1 = -J 0 0 := by linear_combination matrix_eq_zero_lem_168
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

theorem matrix_linear_ne_of_matrix_prime_lem [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (x : ZMod p) : a ᵥ* J ≠ x • a := by
  intro h
  have h2 : a ᵥ* (J * J) = (x ^ 2) • a := by
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
  rw [matrix_det_eq_lem_362 J matrix_eq_zero_lem_168.1, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  have h3 : (x ^ 2 + J.det) • a = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  exact matrix_eq_zero_lem_168.2 x ((smul_eq_zero.mp h3).resolve_right ha)

theorem matrix_linear_eq_zero_of_zmod_lem_18 {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    ext i
    simp
  rw [this, map_zero]

abbrev zmodDef_254 : Fin 2 → ZMod p := ![1, 0]

def matrixDetZmodDef_4 : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem matrix_zmod_eq_lem_58 :
    ((matrixDetZmodDef_4 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ (zmodDef_254 : Fin 2 → ZMod p) = zmodDef_254 := by
  ext i
  fin_cases i <;> simp [matrixDetZmodDef_4, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrix_linear_eq_zero_of_matrix_prime_lem [Fact p.Prime] (hp : 5 ≤ p) (w : Fin 2 → ZMod p) (s : ℤˣ)
    (h : ((matrixDetZmodDef_4 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = (s : ℤ) • w) : w 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [matrixDetZmodDef_4, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h0
  · have two : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    simp at h1
    have : (2 : ZMod p) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two

theorem matrix_linear_lt_of_zmod_lem [NeZero p] (w : Fin 2 → ZMod p) (h : w 1 = 0) : w = (w 0).val • zmodDef_254 := by
  ext i
  fin_cases i <;> simp [h]

end MatrixLinearNs2258

open MatrixLinearNs2258 in
theorem matrix_linear_eq_lem_8316 : Corollaries.CoreArithmeticNs3564.MatrixLinearNs2258 := by
  intro F _ _ W p hp prop_fld_1748 hN hB
  have := Fact.mk hp
  obtain ⟨e, J, ⟨he, h_ideal_eq_hyp_18⟩, matrix_eq_zero_lem_168, hcomm⟩ := hN
  obtain ⟨e', ⟨matrix_linear_eq_zero_lem_1192, h_step_hyp_57358⟩, h_eq_hyp_6070⟩ := hB
  obtain ⟨σ, hσ⟩ := h_eq_hyp_6070 matrixDetZmodDef_4
  obtain ⟨s, hs⟩ := hcomm σ
  obtain ⟨a, ha⟩ := h_ideal_eq_hyp_18 (e' zmodDef_254) (matrix_linear_eq_zero_of_zmod_lem_18 (M := Corollaries.SchemesCurvesStruct92 W) e' _)
  have hfix : Corollaries.schemesCurvesDef_452 W σ (e a) = e a := by
    rw [ha, hσ, matrix_zmod_eq_lem_58]
  obtain ⟨w, hw⟩ := h_step_hyp_57358 (e (a ᵥ* J)) (matrix_linear_eq_zero_of_zmod_lem_18 (M := Corollaries.SchemesCurvesStruct92 W) e _)
  have hQ := hs a a hfix
  rw [← hw, hσ, ← map_zsmul] at hQ
  have hw1 := matrix_linear_eq_zero_of_matrix_prime_lem prop_fld_1748 w s (matrix_linear_eq_zero_lem_1192 hQ)
  rw [matrix_linear_lt_of_zmod_lem w hw1, map_nsmul, ← ha, ← map_nsmul] at hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    have := matrix_linear_eq_zero_lem_1192 (ha.symm.trans (map_zero e').symm)
    simpa using congrFun this 0
  apply matrix_linear_ne_of_matrix_prime_lem matrix_eq_zero_lem_168 ha0 (w 0)
  rw [← he hw, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end Corollaries.CoreArithmeticNs3564
