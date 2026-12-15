import Proofs.CoreArithmetic.AllDegreesFormCombinatoricsGraphLe
import Proofs.PolynomialRings.AllDegreesFormCardSuppLe

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

private theorem polynomial_rings_le_lem_1032 (a N : ℕ) :
    1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N)) ≤ (a + N + 2) ^ 16 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + N + 2 := ⟨_, rfl⟩
  rw [← hM]
  have h2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hN1 : N + 1 ≤ M := by omega
  have hN2 : N + 2 ≤ M := by omega
  have haM : a ≤ M := by omega
  have haN : a * N + 1 ≤ M * M := by nlinarith
  have hQ : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ M * M * (M * M) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
  have hP : N * (N + 2) ≤ M * M := Nat.mul_le_mul hNM hN2
  have h_le_hyp_410 : a * N ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left hNM 2)
  have h_dvd_hyp_98 : 2 ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left h2 8
  have abelian_heights_eq_lem_2914 : M ^ 3 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  calc 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N))
      ≤ 1 + 2 * (M * M ^ 2) + 2 * (M * M * (M * M * (M * M) ^ 2 + M)) := by
        have h1 := Nat.mul_le_mul hP (Nat.add_le_add hQ hNM)
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 := Nat.mul_le_mul_left 2 h_le_hyp_410
        linarith
    _ = 1 + 4 * M ^ 3 + 2 * M ^ 8 := by ring
    _ ≤ 7 * M ^ 8 := by
        have h1 : 1 ≤ M ^ 8 := Nat.one_le_pow _ _ hM1
        linarith
    _ ≤ M ^ 8 * M ^ 8 := Nat.mul_le_mul_right _ (by linarith)
    _ = M ^ 16 := by ring

private theorem polynomial_rings_le_of_log_lem {a N D Q K Λ h x m e1 e2 E : ℝ} (hΛ : 0 ≤ Λ) (h_le_hyp_6908 : 0 ≤ h + Λ) (hD0 : 0 ≤ D)
    (h_prod_le_hyp_10 : D ≤ a * N ^ 2) (val_fld_4070 : 0 ≤ N) (h_step_hyp_9322 : 1 ≤ Q) (hK : 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ K)
    (hx : x ≤ h + Λ) (hm : m ≤ Λ) (he1 : e1 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * 0)
    (matrix_linear_eq_lem_6442 : e2 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * (h + Λ)) (hE : E ≤ x + m + e1 + e2) :
    E ≤ K * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) := by
  have h_log_abs_le_hyp_14 : Real.log (D + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by linarith)
    linarith
  have h_eq_hyp_6942 : D * (h + Λ) ≤ a * N ^ 2 * (h + Λ) := mul_le_mul_of_nonneg_right h_prod_le_hyp_10 h_le_hyp_6908
  have hNN : 0 ≤ N * (N + 2) := by positivity
  have h_le_hyp_4876 : N * (N + 2) ≤ N * (N + 2) * (Q + N) := le_mul_of_one_le_right hNN (by linarith)
  have haN : 0 ≤ a * N ^ 2 := hD0.trans h_prod_le_hyp_10
  have h_le_hyp_94 : (1 + 2 * (N * (N + 2))) * Λ ≤ K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hBe : N * (N + 2) * (Q + (Λ + N)) = N * (N + 2) * (Q + N) + N * (N + 2) * Λ := by ring
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ a * N ^ 2 * (h + Λ) := mul_nonneg haN h_le_hyp_6908
  rw [hBe] at he1 matrix_linear_eq_lem_6442
  linarith

theorem polynomial_rings_le_lem_1400 : IsMvpolyPolyPrimeExistsPred62 coreArithmeticDef_2440 := by
  intro a N F _ _ G Λ h m₀ z hG hP
  have hΛ : 0 ≤ Λ := hG.nonneg
  have hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hG.size
  set D := N * (a * (N - 1)) with hD
  set R := mvpolyPolyMvpolyDef_360 G (derivative G) with hR
  have hRh : R.IsHomogeneous D := deriv_prop_of_mvpoly_poly_lem_2 hG.form
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ N * (N + 2) * (Q + (Λ + N)) :=
    deriv_log_le_of_mvpoly_poly_lem_4 hΛ hG.form hs
  have h_step_hyp_16332 : tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 G) (derivative (wittMvpolyPolyDef_48 G)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (mvpoly_poly_eq_lem_534 _ _ _ G _ hG.form.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with norm_le_lem_480
  have h_ne_zero_hyp_1056 : r1 ≠ 0 := by
    intro h0
    apply hG.lead
    rw [h_step_hyp_16332]
    have := mvpoly_poly_eq_lem_1744 (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h0, map_zero, map_one] at this
    exact this.symm
  have h_ne_zero_hyp_1512 : r2 ≠ 0 := by
    intro h0
    apply hP.off
    rw [h_step_hyp_16332]
    have := mvpoly_poly_eq_lem_1744 (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← norm_le_lem_480, h0, map_zero] at this
    exact this.symm
  refine ⟨z 0 * m₀ * r1 * r2, mul_ne_zero (mul_ne_zero (mul_ne_zero hP.ne.2 hP.ne.1) h_ne_zero_hyp_1056) h_ne_zero_hyp_1512, ?_, ?_⟩
  ·
    have h_step_hyp_21172 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 0
      rw [show wt a 0 = 1 from rfl, one_mul] at this
      exact this
    have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 2
      rw [show wt a 2 = 1 from rfl, one_mul] at this
      exact this
    have hm : Real.log (max 1 (house ((m₀ : 𝓞 F) : F))) ≤ Λ := hP.witt_subspace_prop_of_exp_tot_deg_lem
    have h_le_hyp_6908 : 0 ≤ h + Λ := (Real.log_nonneg (le_max_left _ _)).trans h_step_hyp_21172
    have matrix_linear_le_lem_662 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 0 := by
      intro i
      fin_cases i
      · show Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0
        rw [polynomial_rings_eq_zero_lem_410, max_eq_left zero_le_one, Real.log_one]
      · show Real.log (max 1 (house ((1 : 𝓞 F) : F))) ≤ 0
        rw [max_eq_left combinatorics_graph_le_lem_1738, Real.log_one]
    have hxz : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ h + Λ := by
      intro i
      fin_cases i
      · exact h_step_hyp_21172
      · exact hz2
    have f1 : Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤ _ := mvpoly_poly_log_le_lem_10 hRh hB ![0, 1] matrix_linear_le_lem_662
    have f2 : Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤ _ :=
      mvpoly_poly_log_le_lem_10 hRh hB ![z 0, z 2] hxz
    have linear_recurrence_eq_lem_486 := log_le_lem_1092 (z 0 * m₀ * r1) r2
    have linear_recurrence_eq_lem_500 := log_le_lem_1092 (z 0 * m₀) r1
    have linear_recurrence_eq_lem_320 := log_le_lem_1092 (z 0) m₀
    have h_prod_le_hyp_10 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hK : (1 : ℝ) + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ (coreArithmeticDef_2440 a N : ℝ) := by
      have := polynomial_rings_le_lem_1032 a N
      rw [hQ, show coreArithmeticDef_2440 a N = (a + N + 2) ^ 16 from rfl]
      exact_mod_cast this
    have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by
      rw [hQ]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    show Real.log (max 1 (house ((z 0 * m₀ * r1 * r2 : 𝓞 F) : F))) ≤ _
    exact polynomial_rings_le_of_log_lem hΛ h_le_hyp_6908 (Nat.cast_nonneg D) h_prod_le_hyp_10 (Nat.cast_nonneg N) h_step_hyp_9322 hK h_step_hyp_21172 hm f1 f2
      (by linarith)
  · intro p _ σ hu
    have : Nontrivial (WittSubspaceNs46 p) := (wittPrimeDef_28 : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p).domain_nontrivial
    rw [map_mul, map_mul, map_mul] at hu
    have u4 := isUnit_of_mul_isUnit_right hu
    have wittMvpolyPolyDef_84 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have core_arithmetic_eq_lem_20322 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have u1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have coeff_ne_zero_of_val_lem : ∀ u : 𝓞 F, IsUnit (σ u) → wittPrimeDef_28 (σ u) ≠ 0 := fun u hu' => (hu'.map wittPrimeDef_28).ne_zero
    have h_step_hyp_26672 : tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ G) (derivative (wittMvpolyDef_10 σ G)) = MvPolynomial.map (wittPrimeDef_28.comp σ) R := by
      have he : wittMvpolyDef_10 σ G = G.map (MvPolynomial.map (wittPrimeDef_28.comp σ)) := by
        rw [wittMvpolyDef_10, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (mvpoly_poly_eq_lem_534 _ _ _ G _ hG.form.monic).symm
    refine ⟨mvpoly_poly_prop_lem_178 hG.form σ, ?_, ?_, coeff_ne_zero_of_val_lem _ u1, coeff_ne_zero_of_val_lem _ core_arithmetic_eq_lem_20322⟩
    · rw [h_step_hyp_26672]
      have := mvpoly_poly_eq_lem_1744 (wittPrimeDef_28.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact coeff_ne_zero_of_val_lem r1 wittMvpolyPolyDef_84
    · rw [h_step_hyp_26672]
      intro h0
      exact coeff_ne_zero_of_val_lem r2 u4 ((mvpoly_poly_eq_lem_1744 (wittPrimeDef_28.comp σ) R (z 0) (z 2)).trans h0)

end Arithmetic2.AllDegreesForm
