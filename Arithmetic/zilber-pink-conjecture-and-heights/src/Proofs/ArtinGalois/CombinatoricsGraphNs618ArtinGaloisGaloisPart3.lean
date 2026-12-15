module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart17

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2272

theorem artin_galois_prop_of_galois_log_lem_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)
    (ω : ConvexMeasureNs10) {IsMatrixLinearExistsPred544 m : ℕ} {T η : ℝ} {K MatrixLinearNs2224 h_le_hyp_7594 CoreArithmeticNs1276 W h_step_hyp_61940 : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ MatrixLinearNs2224)
    (hAB : 4 * (MatrixLinearNs2224 + 1) ≤ h_le_hyp_7594) (h_card_le_hyp_46 : MatrixLinearNs2224 ≤ h_step_hyp_61940) (hBg : 1 ≤ CoreArithmeticNs1276) (hm : 1 ≤ m)
    (h_eq_hyp_4898 : ω.ConvexMeasureNs78 IsMatrixLinearExistsPred544 (2 * IsMatrixLinearExistsPred544)) (h_step_hyp_63368 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (IsMatrixLinearExistsPred544 : ℝ)) ≤ T)
    (h_log_hyp_282 : Real.log (2 * (IsMatrixLinearExistsPred544 : ℝ)) ≤ T) (hΛ : T ^ ((CoreArithmeticNs1276 + MatrixLinearNs2224) * 20) ≤ ω.Λ) (h_lt_hyp_1032 : 0 < η)
    (h_le_hyp_1548 : η ≤ 1 / 50) (h_abs_le_hyp_20 : (K : ℝ) ≤ T) (h_exp_hyp_118 : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (IsMatrixLinearExistsPred544 : ℝ))
    (h_le_hyp_6904 : T ^ W ≤ ω.Λ) (h_step_hyp_14172 : w.ArtinGaloisNs718 ω IsMatrixLinearExistsPred544 (T ^ h_step_hyp_61940)⁻¹) (prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ T) :
    ∃ (sc sc₁ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ MatrixLinearNs2224)⁻¹ ∧
      sc.τ = (T ^ h_le_hyp_7594)⁻¹ ∧ sc.G = T ^ CoreArithmeticNs1276 ∧ sc.lo = IsMatrixLinearExistsPred544 ∧ sc.Y = 2 * IsMatrixLinearExistsPred544 ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ MatrixLinearNs2224)⁻¹ ∧ sc₁.τ = (T ^ h_le_hyp_7594)⁻¹ ∧ sc₁.G = T ^ CoreArithmeticNs1276 ∧
      sc₁.lo = IsMatrixLinearExistsPred544 ∧ sc₁.Y = 2 * IsMatrixLinearExistsPred544 ∧ g.β = T ^ h_le_hyp_7594 ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_le_hyp_7594 → (T ^ h_le_hyp_7594 * T₀) ^ j ≤ T ^ W →
        (T ^ h_step_hyp_61940)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.ArtinGaloisNs2642 j sc g T₀) ∧
      ∀ j : ℕ, j ≤ MatrixLinearNs2224 → (T ^ h_le_hyp_7594 * T) ^ j ≤ T ^ W → w.ArtinGaloisNs1530 j sc g := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_6890 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ val_fld_5822 h
  have h_lt_hyp_1728 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos val_fld_2864 n
  have h_le_hyp_7550 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_le_hyp_6890 1 n h; rwa [pow_one] at this
  have h_step_hyp_47444 : T ≤ T ^ CoreArithmeticNs1276 := h_le_hyp_7550 CoreArithmeticNs1276 hBg
  have h_ideal_eq_hyp_18 : (T ^ MatrixLinearNs2224)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ val_fld_2864 (h_le_hyp_7550 MatrixLinearNs2224 hA1)
  have h_le_hyp_3706 : (T ^ h_le_hyp_7594)⁻¹ ≤ ((T ^ MatrixLinearNs2224)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_lt_hyp_1728 _) (h_le_hyp_6890 _ _ (by omega))
  have h_le_hyp_2254 : (T ^ CoreArithmeticNs1276 / (T ^ MatrixLinearNs2224)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, h_step_hyp_59734, h_step_hyp_39998, h_eq_hyp_9500, h_le_hyp_1006, h_step_hyp_35210, h_eq_hyp_3642, h_step_hyp_21584, h_step_hyp_35080⟩ := core_arithmetic_eq_of_log_lem_6 ω h_eq_hyp_4898 (by omega)
    h_step_hyp_63368 (by linarith) h_step_hyp_47444 (inv_pos.2 (h_lt_hyp_1728 MatrixLinearNs2224)) h_ideal_eq_hyp_18 (inv_pos.2 (h_lt_hyp_1728 h_le_hyp_7594)) h_le_hyp_3706 h_le_hyp_2254
  obtain ⟨sc₁, h_ne_zero_hyp_1156, h_mem_hyp_3100, h_ideal_le_hyp_20, h_step_hyp_19634, h_deriv_norm_le_hyp, h_le_hyp_9454, h_step_hyp_28314, h_step_hyp_47854⟩ := core_arithmetic_eq_of_log_lem_6 ω h_eq_hyp_4898 le_rfl
    (by rw [Nat.cast_one, one_mul]; exact h_log_hyp_282) (by linarith) h_step_hyp_47444 (inv_pos.2 (h_lt_hyp_1728 MatrixLinearNs2224)) h_ideal_eq_hyp_18
    (inv_pos.2 (h_lt_hyp_1728 h_le_hyp_7594)) h_le_hyp_3706 h_le_hyp_2254
  obtain ⟨g, h_lt_hyp_672, h_mem_hyp_2110, h_step_hyp_21130⟩ : ∃ g : CoreArithmeticNs2422, g.β = T ^ h_le_hyp_7594 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_le_hyp_7594, η, K, h_lt_hyp_1728 h_le_hyp_7594, h_lt_hyp_1032, h_le_hyp_1548⟩, rfl, rfl, rfl⟩
  have h_mem_hyp_874 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_le_hyp_7594 → (T ^ h_le_hyp_7594 * T₀) ^ j ≤ T ^ W →
      (T ^ h_step_hyp_61940)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.ArtinGaloisNs2642 j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have h_step_hyp_7972 := CombinatoricsGraphNs232.ArtinGaloisNs718.mono w h4 h_step_hyp_14172
    refine ⟨?_, ?_, prop_fld_2202.trans h1⟩
    · unfold ArtinGaloisNs1314
      rw [h_step_hyp_21130, h_mem_hyp_2110, h_lt_hyp_672, h_step_hyp_21584, h_step_hyp_59734, h_step_hyp_35080, Nat.floor_natCast]
      exact ⟨h_abs_le_hyp_20.trans h1, h_exp_hyp_118.trans h1, h2, h3.trans hYW, h3.trans h_le_hyp_6904, rfl, h_step_hyp_7972.1, le_rfl⟩
    · rw [h_step_hyp_59734, h_step_hyp_21584, Nat.floor_natCast]; exact h_step_hyp_7972
  refine ⟨sc, sc₁, g, h_step_hyp_59734, h_step_hyp_39998, h_eq_hyp_9500, h_le_hyp_1006, h_step_hyp_35210, h_eq_hyp_3642, h_step_hyp_21584, h_step_hyp_35080, h_ne_zero_hyp_1156, h_mem_hyp_3100, h_ideal_le_hyp_20, h_step_hyp_19634, h_deriv_norm_le_hyp, h_le_hyp_9454,
    h_step_hyp_28314, h_step_hyp_47854, h_lt_hyp_672, h_mem_hyp_2110, h_step_hyp_21130, h_mem_hyp_874, fun j hj h3 => ?_⟩
  have hwl : w.ArtinGaloisNs2642 j sc g sc.T := by
    rw [h_eq_hyp_9500]
    exact h_mem_hyp_874 j T le_rfl (h_le_hyp_6890 _ _ (by omega)) h3 (inv_anti₀ (h_lt_hyp_1728 j) (h_le_hyp_6890 _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [h_le_hyp_1006, h_eq_hyp_9500]; exact inv_anti₀ (h_lt_hyp_1728 j) (h_le_hyp_6890 _ _ hj)
  · rw [h_lt_hyp_672, h_step_hyp_35210]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2272
