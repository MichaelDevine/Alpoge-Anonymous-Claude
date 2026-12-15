import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

namespace CoreArithmeticNs420

variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n}

theorem core_arithmetic_le_lem_878 (hK : K.CoreArithmeticNs1444) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.coreArithmeticDef_1504 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.coreArithmeticDef_1504 60 / 3 := by
  obtain ⟨h_log_le_hyp_818, -⟩ := hK.nodes
  obtain ⟨h_step_hyp_26342, h_le_hyp_12318, -, h_step_hyp_12360⟩ := hK.card_eq_lem_318
  have hQ := hK.core_arithmetic_le_lem_2252
  have h_eq_hyp_4640 := hK.core_arithmetic_le_lem_4584 60
  have h_le_hyp_9964 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast h_log_le_hyp_818
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ K.k := (hK.convex_measure_le_lem_26 122).trans h_le_hyp_9964
  have he := hK.convex_measure_lt_lem_126 60
  have h_lt_hyp_894 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.coreArithmeticDef_1504 60 ^ 2 := by
    have core_arithmetic_eq_lem_23628 := Real.sq_sqrt h_lt_hyp_894
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.val_fld_6058
  have h_le_hyp_6070 := hK.core_arithmetic_le_lem_1700
  have h_le_hyp_464 : 0 ≤ K.k * K.coreArithmeticDef_1504 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨h_le_hyp_464, ?_⟩, Real.sqrt_le_iff.2 ⟨h_le_hyp_464, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.coreArithmeticDef_1504 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have val_fld_4140 : K.lam = (K.Q : ℝ) ^ 60 * K.coreArithmeticDef_1504 60 := by
      rw [hK.core_arithmetic_eq_lem_15244 (a := 60) (i := 0) (j := 60) rfl, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878]
    have hnk := hK.core_arithmetic_le_lem_758
    rw [val_fld_4140] at hnk
    have h_eq_hyp_5556 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have h_le_hyp_5894 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have val_fld_1674 : 0 ≤ ((K.Q : ℝ) ^ 60 * K.coreArithmeticDef_1504 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.coreArithmeticDef_1504 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.coreArithmeticDef_1504 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.coreArithmeticDef_1504 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.coreArithmeticDef_1504 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.coreArithmeticDef_1504 60 ^ 2 := by rw [h_eq_hyp_5556]
        _ ≤ K.k * K.coreArithmeticDef_1504 60 ^ 2 := by gcongr
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.coreArithmeticDef_1504 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.coreArithmeticDef_1504 60 / 3) ^ 2 := by ring

theorem core_arithmetic_le_lem_5932 (hK : K.CoreArithmeticNs1444) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, h_step_hyp_39216, -, -, -, -, -, h_le_hyp_4602⟩ := hK.nodes
  have h_le_hyp_6802 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast h_step_hyp_39216
  push_cast at h_le_hyp_6802
  have hη := K.S.val_fld_6058
  have h_le_hyp_6070 := hK.core_arithmetic_le_lem_1700
  have hD := hK.core_arithmetic_le_lem_4090
  have h_eq_hyp_2196 := hK.low.2.2.1
  have h_le_hyp_4226 := hK.coreArithmeticDef_1400.2.2
  have h_le_hyp_12794 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 20) (by norm_num)
  have h_lt_hyp_894 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.core_arithmetic_le_lem_5734
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_step_hyp_26342, h_le_hyp_12318, -⟩ := hK.card_eq_lem_318
      exact_mod_cast le_trans h_le_hyp_12318 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) h_step_hyp_26342)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have h_step_hyp_48476 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right h_le_hyp_12794 (mul_nonneg h_lt_hyp_894 hD.le)).trans h_le_hyp_4226
  have h_le_hyp_10724 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ h_le_hyp_6070
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
      nlinarith
    nlinarith
  linarith

end CoreArithmeticNs420

open CoreArithmeticNs420 in
theorem core_arithmetic_eq_lem_2832 : IsCoreArithmeticEqPred2308 := by
  intro convexMeasureDef_102 _ core_arithmetic_exists_lem_1016 fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc coeff_ne_zero_of_val_lem artin_galois_eq_lem_4524 hinj h_abs_le_hyp_192 h_tendsto_hyp_20
    hrep hframe h_cont_hyp_126
  obtain ⟨hfin, val_fld_5684, h_step_hyp_13630⟩ := h_tendsto_hyp_20
  obtain ⟨h_log_le_hyp_818, h_step_hyp_39216, h_le_hyp_5516, h_le_hyp_4142, -, h_step_hyp_4630, h_step_hyp_13996, h_le_hyp_4602⟩ := hK.nodes
  have schemes_curves_mem_lem_272 : 1 ≤ K.k := le_trans (hK.core_arithmetic_le_lem_702 122) h_log_le_hyp_818
  have h_step_hyp_12788 : ∀ v, A.D (g v • y) = A.D y := fun v => A.convex_measure_eq_lem_2552 (g v) hfin
  obtain ⟨C⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.card_exists_fld K.k K.ρ₀ K.k N (fun v => g v • y) hinj h_abs_le_hyp_192 schemes_curves_mem_lem_272
    fun v => ⟨hfin.matrix_linear_eq_lem_120 (g v), CoreArithmeticNs1618.convex_measure_le_lem_210 val_fld_5684 (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [h_step_hyp_12788]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_eventually_lem_60
  have h_eq_hyp_3386 := hK.core_arithmetic_le_lem_4090
  have h_eq_hyp_2196 := hK.low.2.2.1
  have h_le_hyp_10326 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.convex_measure_le_lem_3906
  have h_le_hyp_6802 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast h_step_hyp_39216
  have h_le_hyp_1606 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have h_le_hyp_428 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left h_step_hyp_13630 (Nat.cast_nonneg _)).trans h_le_hyp_5516
  have h_le_hyp_5582 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_step_hyp_26342, h_le_hyp_12318, -⟩ := hK.card_eq_lem_318
      exact_mod_cast le_trans h_le_hyp_12318 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) h_step_hyp_26342)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.height C s hsN
    refine ⟨hf, hl.mono (h_step_hyp_39216.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * logHeightFinrankDef_2 s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ h_le_hyp_1606 h_le_hyp_6802 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * finrankLogDef_16 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have h_le_hyp_5530 : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have h_lt_hyp_1466 : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_5530 h_lt_hyp_1466]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (h_le_hyp_10326.trans h_le_hyp_5530) h_lt_hyp_1466]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have core_arithmetic_eq_lem_7230 : K.S.ConvexMeasureNs2124 ((1 : ℕ) * K.μ) fun P => ConvexMeasureNs2250 P w' ∧ ∀ v, K.S.AbelianHeightsLogDerivNs P Z
        (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.CoreArithmeticNs16)) w') a (g v • y) (K.coreArithmeticDef_1504 60)
          ((99 : ℕ) * K.π) :=
      (convexMeasureDef_102 K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (core_arithmetic_exists_lem_1016 K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (h_cont_hyp_126 v).1 (h_cont_hyp_126 v).2⟩
    have h_inj_hyp_214 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h coeff_ne_zero_of_val_lem
      · exact absurd h.symm coeff_ne_zero_of_val_lem
      · rfl
    have h_sum_hyp_258 : ∑ _β : Unit, (mass_2 n K.S.κ (fun j => a (α, j)) - mass_2 n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (Arithmetic2.E.CoreArithmeticNs216.core_arithmetic_eq_lem_4700.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.prop_fld_2326 artin_galois_eq_lem_4524).2
    have hX : ∑ v, A.D (g v • y) + logDef_84 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : logHeightFinrankDef_2 s + K.k + 1 ≤ 5 * K.J := by linarith
    have h_eq_hyp_5202 := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.coreArithmeticDef_1504 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) h_inj_hyp_214 (fun _ => artin_galois_eq_lem_4524) h_sum_hyp_258 hsN h_le_hyp_4142 hX hT
      core_arithmetic_eq_lem_7230
    obtain ⟨hη₁, hη₂⟩ := core_arithmetic_le_lem_878 hK
    have hm := core_arithmetic_le_lem_5932 hK
    refine (convexMeasureDef_102 K.S).mono h_eq_hyp_5202 ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.coreArithmeticDef_1504 60 := mul_nonneg (Nat.cast_nonneg _) (hK.convex_measure_lt_lem_126 60).le
      linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
