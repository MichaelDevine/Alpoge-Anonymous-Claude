import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104
import Proofs.AbelianHeights.MatrixLinearNumNsAbelianHeightsEq
import Proofs.ArtinGalois.MatrixLinearNs1640ArtinGaloisLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNumNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A

noncomputable section

theorem matrix_linear_ne_zero_lem_772 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem matrix_linear_ne_zero_lem_764 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section CoreArithmeticNs1034

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

theorem matrix_linear_ne_zero_lem_636 (i : Fin 4) : Λ.abelianHeightsDef_634 i = Λ.L2.ω₁ * Λ.abelianHeightsDef_260 i + Λ.L2.ω₂ * Λ.complexAnalyticDef_38 i := by
  fin_cases i <;> simp [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.abelianHeightsDef_260, AbelianHeightsNs22.complexAnalyticDef_38, AbelianHeightsNs22.CoreArithmeticNs1466, Λ.prop_fld_1538, Λ.hM1] <;> ring

theorem matrix_linear_ne_zero_lem_810 (i : Fin 4) : Λ.abelianHeightsDef_634 i ≠ 0 := by
  fin_cases i <;> simp [AbelianHeightsNs22.abelianHeightsDef_634, matrix_linear_ne_zero_lem_772, matrix_linear_ne_zero_lem_764]

theorem det_ne_zero_lem_148 : Λ.N ≠ 0 := by
  intro hN
  have diff_det_eq_of_matrix_lem_6 : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.prop_fld_1538
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [diff_det_eq_of_matrix_lem_6]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [diff_det_eq_of_matrix_lem_6]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨h_step_hyp_48100, h_step_hyp_49946⟩ := hind _ _ hA
  obtain ⟨h_step_hyp_13094, matrix_linear_le_lem_662⟩ := hind _ _ hB
  have h_step_hyp_40602 : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp h_step_hyp_49946
  have h_step_hyp_50438 : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp matrix_linear_le_lem_662
  apply matrix_linear_ne_zero_lem_772 Λ.L1
  rw [e0, h_step_hyp_40602, h_step_hyp_50438]
  simp

theorem matrix_linear_eq_lem_10292 (ℓ : ℕ) (hη : (IsConvexMeasureLePred Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.abelianHeightsDef_634 i * hasDerivDef_8 Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (IsConvexMeasureLePred Λ ℓ : ℂ)) =
      Λ.abelianHeightsDef_634 i / 2 + w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i := by
  simp only [hasDerivDef_8, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have core_arithmetic_eq_lem_15176 := matrix_linear_ne_zero_lem_810 Λ i
  have h1 := matrix_linear_ne_zero_lem_772 Λ.L2
  have e := matrix_linear_ne_zero_lem_636 Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.abelianHeightsDef_634 i = p := ⟨_, rfl⟩
  rw [hp] at core_arithmetic_eq_lem_15176 e ⊢
  subst e
  field_simp
  ring

theorem matrix_linear_ne_zero_lem_404 {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem matrix_linear_ne_zero_lem_112 (i : Fin 4) : (abelianHeightsDef_232 Λ i).im ≠ 0 := by
  have h1 := Λ.sum_eq_zero_of_det_lem.1
  have h2 := Λ.witt_subspace_eq_zero_of_sum_lem_4.1
  fin_cases i
  · simpa [abelianHeightsDef_232] using h1.ne'
  · have := matrix_linear_ne_zero_lem_404 h1
    rw [inv_div] at this
    simpa [abelianHeightsDef_232] using this
  · simpa [abelianHeightsDef_232] using h2.ne'
  · have := matrix_linear_ne_zero_lem_404 h2
    rw [inv_div] at this
    simpa [abelianHeightsDef_232] using this

theorem matrix_linear_eq_lem_11174 (i : Fin 4) (ζ : ℂ) (h : Λ.abelianHeightsDef_634 i * ζ ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice) :
    ∃ m k : ℤ, ζ = m + k * abelianHeightsDef_232 Λ i := by
  have a1 := matrix_linear_ne_zero_lem_772 Λ.L1
  have a2 := matrix_linear_ne_zero_lem_764 Λ.L1
  have mvpoly_poly_eq_lem_1986 := matrix_linear_ne_zero_lem_772 Λ.L2
  have polynomial_rings_eq_lem_4406 := matrix_linear_ne_zero_lem_764 Λ.L2
  fin_cases i
  · simp only [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [abelianHeightsDef_232]
    field_simp
    linear_combination -hmn
  · simp only [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [abelianHeightsDef_232]
    field_simp
    linear_combination -hmn
  · simp only [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [abelianHeightsDef_232]
    field_simp
    linear_combination -hmn
  · simp only [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [abelianHeightsDef_232]
    field_simp
    linear_combination -hmn

theorem matrix_linear_eq_zero_of_abs_lem (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (h_step_hyp_47216 : |ζ.im| ≤ AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ + 2)
    (h : Λ.abelianHeightsDef_634 i * ζ ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice) : prodDef_48 Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := matrix_linear_eq_lem_11174 Λ i ζ h
  have hτ := matrix_linear_ne_zero_lem_112 Λ i
  have core_arithmetic_eq_of_has_deriv_lem : ((m : ℂ) + (k : ℂ) * abelianHeightsDef_232 Λ i).im = (k : ℝ) * (abelianHeightsDef_232 Λ i).im := by simp
  rw [core_arithmetic_eq_of_has_deriv_lem, abs_mul] at h_step_hyp_47216
  have hk : (k.natAbs : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ + 2) / |(abelianHeightsDef_232 Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using h_step_hyp_47216
  have core_arithmetic_eq_lem_1694 : k.natAbs ≤ AbelianHeightsNs446.MatrixLinearNs1640.A.MatrixLinearNs650 Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * abelianHeightsDef_232 Λ i - (k : ℂ) * abelianHeightsDef_232 Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end CoreArithmeticNs1034

section Num

theorem exp_le_lem_484 {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem exp_le_of_log_prime_lem {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (exp_le_lem_484 hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem matrix_linear_eq_lem_1326 (ℓ : ℕ) : ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [CoreArithmeticNs1994, abelianHeightsDef_396]; push_cast; ring

theorem exp_le_lem_158 (ℓ : ℕ) : ((abelianHeightsDef_396 ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [abelianHeightsDef_396]; push_cast; ring

theorem exp_le_lem_226 {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have h_le_hyp_10858 := exp_le_of_log_prime_lem (x := L) (by linarith) 30
  have val_fld_5668 : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast h_le_hyp_10858
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem exp_le_lem_606 {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (h_le_hyp_5048 : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := exp_le_of_log_prime_lem (x := L) (by linarith) 32
  have val_fld_5668 : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ val_fld_5668 (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ val_fld_5668
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have h_ne_zero_hyp_1368 : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem exp_le_lem_592 (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < CoreArithmeticNs1994 ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ) + 160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ) /
        Real.exp (-(rho ℓ + ℓ)) ^ k ≤ Real.exp (-(rho ℓ * CoreArithmeticNs1994 ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := matrix_linear_eq_lem_1326 ℓ
  have hD := exp_le_lem_158 ℓ
  have h_step_hyp_45116 : ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact exp_le_lem_226 hL
  have h_mem_hyp_2636 : (k : ℝ) ≤ CoreArithmeticNs1994 ℓ := by exact_mod_cast hk.le
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := by positivity
  have h_le_hyp_9768 : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ core_arithmetic_exists_lem_758 (h_mem_hyp_2636.trans h_step_hyp_45116) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(rho ℓ + ℓ)) ^ k = Real.exp (-(k * (rho ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ) + 160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ) + 160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ) *
        Real.exp (k * (rho ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ) + 160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ) *
        Real.exp (k * (rho ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (rho ℓ + 2 * ℓ) - 14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ +
          160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(rho ℓ * CoreArithmeticNs1994 ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ rho ℓ + 2 * ℓ := by unfold rho; positivity
        have h1 : (k : ℝ) * (rho ℓ + 2 * ℓ) ≤ CoreArithmeticNs1994 ℓ * (rho ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right h_mem_hyp_2636 hρ
        simp only [rho, AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have val_fld_5668 : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ val_fld_5668 (by norm_num)
        have h_step_hyp_53966 : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

theorem exp_le_lem_612 {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : MatrixLinearNs104 Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (det_ne_zero_lem_148 Λ)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ affineHeight l1 := AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceNs576.witt_subspace_le_lem_930 l1
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : tensorLiouvilleDef_12 l1 Λ.N = 3 * affineHeight l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have h_log_hyp_218 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have core_arithmetic_eq_lem_23628 : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact h_log_hyp_218
  linarith

end Main

section Proof

theorem norm_le_lem_476 {l : ℂ} (Λ : AbelianHeightsNs22 l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.abelianHeightsDef_634 i‖⁻¹ ≤ E := by
  have r1 := Λ.sum_eq_zero_of_det_lem.2.2
  have r2 := Λ.witt_subspace_eq_zero_of_sum_lem_4.2.2
  have a1 := matrix_linear_ne_zero_lem_772 Λ.L1
  have mvpoly_poly_eq_lem_1986 := matrix_linear_ne_zero_lem_772 Λ.L2
  have witt_subspace_eq_lem_336 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have core_arithmetic_exists_lem_182 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 mvpoly_poly_eq_lem_1986)] at r2; linarith
  fin_cases i
  · simpa [AbelianHeightsNs22.abelianHeightsDef_634] using h1
  · simp only [AbelianHeightsNs22.abelianHeightsDef_634]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) witt_subspace_eq_lem_336).trans h1
  · simpa [AbelianHeightsNs22.abelianHeightsDef_634] using h2
  · simp only [AbelianHeightsNs22.abelianHeightsDef_634]
    simpa using (inv_anti₀ (norm_pos_iff.2 mvpoly_poly_eq_lem_1986) core_arithmetic_exists_lem_182).trans h2

theorem norm_le_of_abs_lem_42 {l : ℂ} (Λ : AbelianHeightsNs22 l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [AbelianHeightsNs22.abelianHeightsDef_260, AbelianHeightsNs22.complexAnalyticDef_38, AbelianHeightsNs22.CoreArithmeticNs1466] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [AbelianHeightsNs22.abelianHeightsDef_260, AbelianHeightsNs22.complexAnalyticDef_38, AbelianHeightsNs22.CoreArithmeticNs1466] using key _ _ (hB 1 0) (hB 1 1)
  · simp [AbelianHeightsNs22.abelianHeightsDef_260, AbelianHeightsNs22.complexAnalyticDef_38, AbelianHeightsNs22.CoreArithmeticNs1466]; nlinarith
  · simp [AbelianHeightsNs22.abelianHeightsDef_260, AbelianHeightsNs22.complexAnalyticDef_38, AbelianHeightsNs22.CoreArithmeticNs1466]; nlinarith

theorem exp_le_lem_654 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have diff_on_diff_exists_lem_8 : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ := by unfold AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem matrix_linear_eq_lem_12182 (h_step_hyp_2120 : IsExpNormLePred4) (h2f : IsNormLePred16) (h2g : IsAbsLePred66) (h_step_hyp_42088 : IsNormLePred32) (h_step_hyp_32546 : IsMvpolyPolyDegLtPred) : IsMvpolyPolyExpLePred4 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F IsPolyCoeffNatDegLePred6 h_step_hyp_47216 a ha k hk
  have prop_fld_20 := H.prop_fld_20
  have h_le_hyp_13276 : 1 ≤ ℓ := le_trans (by norm_num) prop_fld_20
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast prop_fld_20
  have h_step_hyp_7750 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := h_step_hyp_2120 l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have h_abs_le_hyp_192 := exp_le_lem_612 Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (det_ne_zero_lem_148 Λ)
  have h_step_hyp_25766 : (a : ℝ) ≤ CoreArithmeticNs1994 ℓ := by exact_mod_cast ha
  have hT := matrix_linear_eq_lem_1326 ℓ
  have val_fld_2864 : (0 : ℝ) ≤ CoreArithmeticNs1994 ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have val_fld_2436 : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + CoreArithmeticNs1994 ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R : ℝ, R = Real.exp (-(rho ℓ + ℓ)) := ⟨_, rfl⟩
  have h_step_hyp_14068 : 0 < R := by rw [h_eq_hyp_7114]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have h_step_hyp_4904 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 matrix_linear_eq_lem_6442
  obtain ⟨AlgClosureLoc6, h_le_hyp_9416⟩ : ∃ AlgClosureLoc6 : ℝ, AlgClosureLoc6 = 2 * Λ.N * ℓ * (1 + CoreArithmeticNs1994 ℓ + ℓ) * E := ⟨_, rfl⟩
  have h_exp_le_hyp_90 : 4 * ℓ * AlgClosureLoc6 ≤ Real.exp ℓ := by
    rw [h_le_hyp_9416, hT, hE]; exact exp_le_lem_606 hℓ h_abs_le_hyp_192 (by linarith)
  have h_step_hyp_9670 : E ≤ AlgClosureLoc6 := by rw [h_le_hyp_9416]; exact le_mul_of_one_le_left h_step_hyp_4904.le val_fld_2436
  have h_lt_hyp_2170 : 0 < core_arithmetic_le_lem_14 ℓ := Real.exp_pos _
  have hrr1 : core_arithmetic_le_lem_14 ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold rho; nlinarith)
  have h_step_hyp_19882 : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * AlgClosureLoc6 ≤ 1 / (4 * ℓ) * core_arithmetic_le_lem_14 ℓ := by
    have hR' : R = core_arithmetic_le_lem_14 ℓ * Real.exp (-ℓ) := by
      rw [h_eq_hyp_7114, core_arithmetic_le_lem_14, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * AlgClosureLoc6 ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * AlgClosureLoc6 * (4 * ℓ) = (4 * ℓ * AlgClosureLoc6) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ h_exp_le_hyp_90 (Real.exp_pos _).le
    rw [hR']
    calc core_arithmetic_le_lem_14 ℓ * Real.exp (-ℓ) * AlgClosureLoc6 = core_arithmetic_le_lem_14 ℓ * (Real.exp (-ℓ) * AlgClosureLoc6) := by ring
      _ ≤ core_arithmetic_le_lem_14 ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * core_arithmetic_le_lem_14 ℓ := by ring
  have h_le_hyp_14822 : R * AlgClosureLoc6 ≤ core_arithmetic_le_lem_14 ℓ := hRK.trans (mul_le_of_le_one_left h_lt_hyp_2170.le h_step_hyp_19882)
  have h_le_hyp_12474 : R * AlgClosureLoc6 ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨PolynomialRingsPointsNs, h_step_hyp_42160⟩ : ∃ PolynomialRingsPointsNs : ℝ,
      PolynomialRingsPointsNs = Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ) + 160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ) :=
    ⟨_, rfl⟩
  have h_lt_hyp_1032 : 0 < IsConvexMeasureLePred Λ ℓ := by
    unfold IsConvexMeasureLePred
    have := norm_pos_iff.2 (matrix_linear_ne_zero_lem_772 Λ.L2)
    positivity
  have hη : (IsConvexMeasureLePred Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast h_lt_hyp_1032.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ IsAbsEqPred44 Λ (fun i => Λ.abelianHeightsDef_634 i / 2) (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) ∧
      ‖MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i / 2 + w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i)
        (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ PolynomialRingsPointsNs := by
    intro w hw
    have h_exists_hyp_268 := matrix_linear_eq_lem_10292 Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (IsConvexMeasureLePred Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at h_exists_hyp_268
    have hzt : ∀ i, ‖hasDerivDef_8 Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have h_eq_hyp_7176 := matrix_linear_ne_zero_lem_810 Λ i
      have hsub : hasDerivDef_8 Λ ℓ i t s - 1 / 2 = w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i / Λ.abelianHeightsDef_634 i := by
        have := h_exists_hyp_268 i
        rw [eq_div_iff h_eq_hyp_7176]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := norm_le_of_abs_lem_42 Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := norm_le_lem_476 Λ E he1 matrix_linear_eq_lem_6442 i
      calc ‖w‖ * ‖(Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i‖ * ‖Λ.abelianHeightsDef_634 i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) h_step_hyp_14068.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * AlgClosureLoc6 := by
          have h3 : 1 + (a : ℝ) ≤ 1 + CoreArithmeticNs1994 ℓ + ℓ := by linarith
          rw [h_le_hyp_9416]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_step_hyp_4904.le) h_step_hyp_14068.le
        _ ≤ 1 / (4 * ℓ) := h_le_hyp_12474
    have val_prod_le_lem_4 : ‖t‖ ≤ core_arithmetic_le_lem_14 ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw matrix_linear_eq_lem_6442 (by positivity) h_step_hyp_14068.le
        _ ≤ R * AlgClosureLoc6 := by gcongr
        _ ≤ core_arithmetic_le_lem_14 ℓ := h_le_hyp_14822
    have finrank_le_lem_260 : ‖s‖ ≤ core_arithmetic_le_lem_14 ℓ := by
      have h_norm_hyp_88 : ‖(IsConvexMeasureLePred Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_lt_hyp_1032.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ CoreArithmeticNs1994 ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ CoreArithmeticNs1994 ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (matrix_linear_ne_zero_lem_772 Λ.L2)
      have h_eq_hyp_2344 : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, h_norm_hyp_88]; field_simp
        _ ≤ R * (CoreArithmeticNs1994 ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (CoreArithmeticNs1994 ℓ + ℓ) * E) := by ring
        _ ≤ R * AlgClosureLoc6 := by
          have h3 : (CoreArithmeticNs1994 ℓ : ℝ) + ℓ ≤ 1 + CoreArithmeticNs1994 ℓ + ℓ := by linarith
          rw [h_le_hyp_9416]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_step_hyp_4904.le) h_step_hyp_14068.le
        _ ≤ core_arithmetic_le_lem_14 ℓ := h_le_hyp_14822
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ)) ≤
        ‖prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s)‖ :=
      fun i => (exp_le_lem_654 ℓ h_le_hyp_13276).trans (h_step_hyp_42088 l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.abelianHeightsDef_634 i * hasDerivDef_8 Λ ℓ i t s ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ + 2 := by
        have : 0 ≤ AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ := by unfold AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498; positivity
        linarith
      have core_arithmetic_eq_of_has_deriv_lem : |(hasDerivDef_8 Λ ℓ i t s).im| ≤ AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ + 2 := by
        have e1 : (hasDerivDef_8 Λ ℓ i t s - 1 / 2).im = (hasDerivDef_8 Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (hasDerivDef_8 Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := matrix_linear_eq_zero_of_abs_lem Λ ℓ i _ core_arithmetic_eq_of_has_deriv_lem hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [IsAbsEqPred44, Set.mem_ofPred_eq]
      intro i
      rw [← h_exists_hyp_268 i]
      exact hoff i
    · have heq := h_step_hyp_32546 l Λ ℓ F t s IsPolyCoeffNatDegLePred6 hoff
      have hG : MvPolynomial.eval (Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i / 2 + w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i)
            (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i * hasDerivDef_8 Λ ℓ i t s)
            (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.abelianHeightsDef_634 i / 2 + w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i) =
            fun i => Λ.abelianHeightsDef_634 i * hasDerivDef_8 Λ ℓ i t s := funext fun i => (h_exists_hyp_268 i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ)) ≤
          ‖∏ i, prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ (2 * abelianHeightsDef_396 ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ)) ^ (2 * abelianHeightsDef_396 ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s)‖ ^ (2 * abelianHeightsDef_396 ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have h_step_hyp_25648 := h_step_hyp_47216 t s val_prod_le_lem_4 finrank_le_lem_260
      rw [heq, norm_mul] at h_step_hyp_25648
      have h_lt_hyp_200 := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ)) /
              ‖∏ i, prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ (2 * abelianHeightsDef_396 ℓ)‖ := by
            rw [le_div_iff₀ h_lt_hyp_200]; linarith
        _ ≤ Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * AbelianHeightsNs446.MatrixLinearNs1640.A.abelianHeightsDef_498 ℓ * abelianHeightsDef_396 ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = PolynomialRingsPointsNs := by rw [h_step_hyp_42160, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ IsAbsEqPred44 Λ (fun i => Λ.abelianHeightsDef_634 i / 2) (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i / 2 + w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i)
      (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) h_step_hyp_14068.ne']
    exact (mvpoly_poly_diff_on_eq_lem_4 Λ (fun i => Λ.abelianHeightsDef_634 i / 2) (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i / 2 + w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i)
      (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ PolynomialRingsPointsNs :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have h_step_hyp_43414 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k h_step_hyp_14068 hdc hC
  have val_fld_1074 : artinGaloisDef_1432 Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i / 2 + w * (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) i)
      (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [combinatorics_graph_eq_lem_3410 Λ (fun i => Λ.abelianHeightsDef_634 i / 2) (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38) _ k 0
      (hsub (Metric.mem_closedBall_self h_step_hyp_14068.le))]
    simp [artinGaloisDef_1432, AbelianHeightsNs22.tensorLiouvilleDef_20]
  rw [val_fld_1074]
  refine h_step_hyp_43414.trans ?_
  rw [h_step_hyp_42160, h_eq_hyp_7114]
  exact exp_le_lem_592 ℓ k prop_fld_20 hk

end Proof

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNumNs
