import Mathlib
import Proofs.AbelianHeights.UAbelianHeights652

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial

noncomputable section

theorem matrix_linear_eq_zero_lem_646 (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ)
    (by simpa [Complex.real_smul] using h)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem matrix_linear_ne_zero_lem_44 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  intro h
  have := matrix_linear_eq_zero_lem_646 L 1 0 (by simp [h])
  exact one_ne_zero this.1

theorem matrix_linear_ne_zero_lem_666 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  intro h
  have := matrix_linear_eq_zero_lem_646 L 0 1 (by simp [h])
  exact one_ne_zero this.2

theorem det_eq_of_matrix_lem_204 (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    ((M.det : ℤ) : ℂ) * L'.ω₁ = (M 1 1 : ℂ) * L.ω₁ - (M 0 1 : ℂ) * L.ω₂ ∧
      ((M.det : ℤ) : ℂ) * L'.ω₂ = -(M 1 0 : ℂ) * L.ω₁ + (M 0 0 : ℂ) * L.ω₂ := by
  rw [Matrix.det_fin_two]
  push_cast
  constructor
  · rw [h0, h1]; ring
  · rw [h0, h1]; ring

theorem lin_indep_det_exists_of_matrix_lem (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) : M.det ≠ 0 := by
  intro hd
  obtain ⟨a1, a2⟩ := det_eq_of_matrix_lem_204 L L' M h0 h1
  rw [hd] at a1 a2
  push_cast at a1 a2
  obtain ⟨h_eq_hyp_3380, h_eq_hyp_6922⟩ := matrix_linear_eq_zero_lem_646 L (M 1 1) (-(M 0 1)) (by push_cast; linear_combination -a1)
  obtain ⟨artin_galois_ne_zero_lem_828, matrix_linear_eq_lem_8896⟩ := matrix_linear_eq_zero_lem_646 L (-(M 1 0)) (M 0 0) (by push_cast; linear_combination -a2)
  have : L.ω₁ = 0 := by
    have ha : M 0 0 = 0 := matrix_linear_eq_lem_8896
    have hb : M 0 1 = 0 := by omega
    rw [h0, ha, hb]; simp
  exact matrix_linear_ne_zero_lem_44 L this

theorem det_mem_of_matrix_lem_22 (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) (k : ℤ) (hk : k ≠ 0)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : ∀ i j, M i j = k * N i j) :
    ∀ w ∈ L'.lattice, ((k * N.det : ℤ) : ℂ) * w ∈ L.lattice := by
  obtain ⟨a1, a2⟩ := det_eq_of_matrix_lem_204 L L' M h0 h1
  have diff_det_eq_of_matrix_lem_6 : M.det = k ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [diff_det_eq_of_matrix_lem_6] at a1 a2
  simp only [hN] at a1 a2
  push_cast at a1 a2
  have mvpoly_poly_eq_lem_1986 : ((k * N.det : ℤ) : ℂ) * L'.ω₁ = (N 1 1 : ℂ) * L.ω₁ - (N 0 1 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a1
  have polynomial_rings_eq_lem_4406 : ((k * N.det : ℤ) : ℂ) * L'.ω₂ = -(N 1 0 : ℂ) * L.ω₁ + (N 0 0 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a2
  generalize ((k * N.det : ℤ) : ℂ) = c at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 ⊢
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  rw [PeriodPair.mem_lattice]
  refine ⟨m * N 1 1 - n * N 1 0, -(m * N 0 1) + n * N 0 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * mvpoly_poly_eq_lem_1986 - (n : ℂ) * polynomial_rings_eq_lem_4406

theorem matrix_linear_dvd_of_matrix_det_lem (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂)
    (hw : ∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) :
    ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1 := by
  intro k hk
  have hd := lin_indep_det_exists_of_matrix_lem L L' M h0 h1
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j, M i j = (k : ℤ) * N i j :=
    ⟨fun i j => (hk i j).choose, fun i j => (hk i j).choose_spec⟩
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    apply hd
    have : M = 0 := by ext i j; simp [hN i j]
    simp [this]
  obtain ⟨w, h_finrank_le_hyp_36, artin_galois_exists_of_submodule_matrix_lem⟩ := hw
  have diff_det_eq_of_matrix_lem_6 : M.det = (k : ℤ) ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have val_fld_4070 : N.det ≠ 0 := by rintro h; rw [h] at diff_det_eq_of_matrix_lem_6; simp at diff_det_eq_of_matrix_lem_6; exact hd diff_det_eq_of_matrix_lem_6
  have hmem := det_mem_of_matrix_lem_22 L L' M h0 h1 k (by exact_mod_cast core_arithmetic_exists_lem_758) N hN w h_finrank_le_hyp_36
  set m : ℕ := ((k : ℤ) * N.det).natAbs with hm
  have hm0 : 0 < m := by
    rw [hm]; exact Int.natAbs_pos.mpr (mul_ne_zero (by exact_mod_cast core_arithmetic_exists_lem_758) val_fld_4070)
  have h_mem_hyp_3488 : (m : ℂ) * w ∈ L.lattice := by
    rcases Int.natAbs_eq ((k : ℤ) * N.det) with h | h
    · have : ((m : ℤ) : ℂ) = (((k : ℤ) * N.det : ℤ) : ℂ) := by rw [hm, ← h]
      rw [← Int.cast_natCast, this]; exact hmem
    · have : ((m : ℤ) : ℂ) = -(((k : ℤ) * N.det : ℤ) : ℂ) := by
        rw [hm]; nth_rewrite 2 [h]; push_cast; ring
      rw [← Int.cast_natCast, this, neg_mul]; exact L.lattice.neg_mem hmem
  have hle := artin_galois_exists_of_submodule_matrix_lem m hm0 h_mem_hyp_3488
  rw [diff_det_eq_of_matrix_lem_6, hm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at hle
  simp only [Int.natAbs_natCast] at hle
  have hN1 : 1 ≤ N.det.natAbs := Int.natAbs_pos.mpr val_fld_4070
  have : k ^ 2 * N.det.natAbs ≤ k * N.det.natAbs := hle
  have schemes_curves_mem_lem_272 : k ≤ 1 := by
    by_contra hc
    push Not at hc
    have : k * N.det.natAbs < k ^ 2 * N.det.natAbs := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      nlinarith
    omega
  omega

theorem matrix_linear_eq_lem_728 (L : PeriodPair) (β : ℂ) (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : IsIntegral ℤ β := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₂_mem_lattice)
  have key : ((β - a) * (β - e) - b * c) * L.ω₁ = 0 := by
    linear_combination (-(β - (e : ℂ))) * hab - (b : ℂ) * hce
  have hq : (β - a) * (β - e) - b * c = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h (matrix_linear_ne_zero_lem_44 L)
  refine ⟨X ^ 2 - C (a + e) * X + C (a * e - b * c), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    push_cast
    linear_combination hq

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem matrix_linear_eq_lem_12292 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsMatrixDetExistsPred14 := by
  intro L L' M h0 h1 hw
  exact AbelianHeightsNs468.matrix_linear_dvd_of_matrix_det_lem L L' M h0 h1 hw

theorem matrix_linear_eq_lem_5072 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsMemPred2 := by
  intro L β h
  exact AbelianHeightsNs468.matrix_linear_eq_lem_728 L β h

end AbelianHeightsNs446.MatrixLinearNs1640

