import Proofs.WittSubspace.PolynomialRingsNs100CalculusWittSubspace388
import Proofs.CoreArithmetic.DCoreArithmetic2104
import Proofs.MatrixLinear.DRingMatrixLinearEq
import Proofs.PolynomialRings.DBoxPolynomialRingsEq

noncomputable section
namespace Arithmetic2.PolynomialRingsNs100
open NumberField Polynomial D

theorem core_arithmetic_prop_lem_1432 {c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ} (h1 : CombinatoricsGraphShiftNs c1) (h3 : IsMvpolyPolyFinrankNeZeroPred12 matrix_linear_eq_lem_12938)
    (h4 : IsWittSubspaceLePred172 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290) (h5 : IsMvpolyPolyFinrankNeZeroPred8 combinatoricsGraphDef_290) : IsMvpolyPolyFinrankExistsPred34 (D.wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_eq_hyp_6070 hJt
  obtain ⟨core_arithmetic_eq_lem_3242, hX1, hXD, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_step_hyp_33912 : ((D.wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (0 + Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam < AbcStatement.ht t := by
    rw [zero_add]
    exact h_eq_hyp_6070
  have h_le_hyp_2026 : c1 a N d ≤ D.wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (0 + Q + 1) :=
    le_trans (Nat.le_succ _) (core_arithmetic_le_lem_5578 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d 0 Q).2.2.2.1
  have hcR : (c1 a N d : ℝ) * mvpolyPolyDiscrDef G α β lam ≤
      ((D.wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (0 + Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2026) (by linarith)
  rcases polynomial_rings_eq_of_mvpoly_poly_lem_560 with h_step_hyp_47216 | ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, m0, z, h_step_hyp_46990, h_mem_hyp_750, polyCoeffSumDef_2, h_step_hyp_51656, h_step_hyp_44044, polynomial_rings_eq_lem_148, abs_eq_lem_1044, h_step_hyp_45502, hz, hlo, mvpoly_poly_ideal_exists_lem_42, hm0, h_step_hyp_21172,
    matrix_linear_le_lem_662, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * mvpolyPolyDiscrDef G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam := by linarith
  obtain ⟨E₃, val_fld_2138, h_step_hyp_24206, h_step_hyp_33070⟩ := h3 a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 _ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  have h_log_hyp_186 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam := by
    simpa [wt] using hz 0
  have h_log_hyp_204 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_step_hyp_4904, h_step_hyp_13068, h_step_hyp_4140, h_eq_hyp_6414⟩ := h5 a N d F hd ArtinGaloisNs1534 m0 z E₃ _ _ hΛ hL val_fld_2138 h_step_hyp_46990 polyCoeffSumDef_2 abs_eq_lem_1044 h_log_hyp_186 h_log_hyp_204 hm0 h_step_hyp_21172 matrix_linear_le_lem_662 hxz
    (fun q => (h_step_hyp_45502 q).2.2)
  obtain ⟨h_lt_hyp_600, -, h_le_hyp_3318, matrix_linear_eq_lem_12664, h_le_hyp_8702, h_step_hyp_53892, h_log_hyp_144, h_step_hyp_2296, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_20816⟩ :=
    h4 a N d 0 Q hD.a1 hD.N2 core_arithmetic_eq_lem_3242 (mvpolyPolyDiscrDef G α β lam) (AbcStatement.ht t) (artinGaloisDef (Algebra.norm ℤ (z 0))) (artinGaloisDef E) hX1 h_step_hyp_33912 hlo mvpoly_poly_ideal_exists_lem_42
      (by linarith)
  have hm1 : (1 : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    have := hD.a1
    exact_mod_cast (by omega : 1 ≤ 10 * max a d)
  have h_le_hyp_4674 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t :=
    le_trans hJt (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg J₀) hJt) hm1)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam) / J = τ at *
  refine ⟨J, ArtinGaloisNs1534, m0, z, τ, E, h_le_hyp_4674, ?_, h_le_hyp_8702, ?_, ?_, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_4904, h_step_hyp_20816, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) h_le_hyp_3318
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_step_hyp_53892
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(h_step_hyp_45502 i).1, fun m => ?_, (h_step_hyp_45502 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((h_step_hyp_45502 i).2.1 m) (Nat.cast_nonneg Q)) matrix_linear_eq_lem_12664
  · intro p _ σ h_not_hyp_164 hkp
    obtain ⟨h_eq_zero_hyp_70, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩ := h_eq_hyp_6414 p σ h_not_hyp_164
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_not_hyp_164 (dvd_trans h h_step_hyp_13068)
    exact ⟨_, _, _, h_eq_zero_hyp_70, h_step_hyp_33070 p σ hp3 hkp, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩

theorem core_arithmetic_eq_lem_5362 : IsWittSubspaceEqPred366 := fun hs hq =>
  core_arithmetic_prop_lem_1432 (abelian_heights_prop_lem_496 (combinatorics_graph_eq_lem_1150 hs) hq)
    (witt_subspace_prop_lem_282 (matrix_linear_prop_lem_2338 matrix_linear_eq_lem_12250 mvpoly_poly_eq_lem_534 hs)
      (polynomial_rings_prop_lem_1188 matrix_linear_eq_lem_8112 exp_le_lem_616 matrix_linear_eq_lem_12250 prime_eq_lem_190 core_arithmetic_eq_lem_5576))
    (core_arithmetic_eq_lem_13944 _ _ _) (witt_subspace_eq_lem_590 mvpoly_poly_eq_lem_534 hs)

end Arithmetic2.PolynomialRingsNs100
