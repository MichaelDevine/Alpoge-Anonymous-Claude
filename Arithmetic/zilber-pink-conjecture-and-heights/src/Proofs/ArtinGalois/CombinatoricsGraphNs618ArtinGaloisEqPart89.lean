module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Matrix176
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart53
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPrimePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1024
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {convexMeasureDef_462 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L}
  {cN : Fin k → ℤ} {D : ConvexMeasureNs2026.Data2 w.W.M k}

theorem artin_galois_eq_lem_674 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {m : ℕ} (D₁ D₂ : ConvexMeasureNs2026.Data2 M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem core_arithmetic_prop_of_prime_zmod_lem (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D)
    (h3 : 3 * τ ≤ h_step_hyp_28944)
    {t : ℝ} (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : t ≤ MatrixLinearNs540) {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : card_abs_prod_le_lem (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_step_hyp_28944 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_hyp_84 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsConvexMeasureEqPred184 (V (some γ)) Z) :
    ∃ y : w.W.M.F, ConvexMeasureNs836 y (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧ dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 ∧
      norm_integral_eq_of_measurable_lem y ^ 2 ≤ coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ h_step_hyp_7600 : ConvexMeasureNs2026.Data2 w.W.M (k + 1), (∀ v : Fin k, h_step_hyp_7600.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_step_hyp_7600.z v.castSucc = D.z v) → (∀ v : Fin k, h_step_hyp_7600.R v.castSucc = D.R v) →
        h_step_hyp_7600.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint L) → h_step_hyp_7600.z (Fin.last k) = y →
        h_step_hyp_7600.R (Fin.last k) = IsLogCardNeZeroPred MatrixLinearNs540 T →
        2 * k * artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t -
            coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          norm_integral_eq_of_measurable_lem (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have core_arithmetic_exists_lem_758 : 0 < k := by have := hI.hk; omega
  have h_le_hyp_14672 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have prop_fld_734 : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have h_le_hyp_7030 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (hI.val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩) prop_fld_734
    obtain ⟨E, hE⟩ := hI.prop_fld_166 P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, h_step_hyp_38010, hny⟩ := artin_galois_le_of_exp_card_lem w hI.hT hI.prop_fld_806 hI.prop_fld_2202 core_arithmetic_eq_lem_1284 ht Z IsConvexMeasureExistsPred82 hΘ
  have h_le_hyp_6338 : 0 ≤ coreArithmeticDef_1238 MatrixLinearNs540 T h_step_hyp_28944 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold coreArithmeticDef_1238 coreArithmeticDef_620; positivity
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by linarith [hI.prop_fld_806]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold coreArithmeticDef_1628
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro h_step_hyp_7600 h_mem_hyp_16 h_step_hyp_12788 h_step_hyp_34740 hgl h_log_height_finrank_le_hyp h_step_hyp_27298
  have prop_fld_186 := hI.prop_fld_186
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (MatrixLinearNs540 * T)]
  have hB0 : 0 ≤ B := (AnalyticZeroFree.Field.Ext.sum_le_lem_770 _ (hI.hfin ⟨0, core_arithmetic_exists_lem_758⟩)).trans (hI.hD ⟨0, core_arithmetic_exists_lem_758⟩)
  have h_step_hyp_41072 : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) ≤ R := by
    unfold IsLogCardNeZeroPred
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ MatrixLinearNs540 ^ 2 * T ^ 2 by positivity)
    linarith
  have h_le_hyp_5490 : w.height_2 y ≤ R := by linarith
  obtain ⟨E₁, h_step_hyp_51328, h_step_hyp_53112, h_step_hyp_61536, h_step_hyp_34922, h_step_hyp_54682, h_step_hyp_49112, h_step_hyp_41356⟩ :=
    artin_galois_prop_of_log_card_lem_24 w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.diff_on_diff_exists_lem_8 hI.prop_fld_2202 h_step_hyp_41072 hI.hΛ y hyf hyI hR₁ h_le_hyp_5490
  obtain ⟨-, matrix_linear_mem_lem_1702⟩ := prime_inj_ne_zero_lem w ω hI.hω E₁
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω Finset.univ (fun _ => ε) _ fun v _ => hI.val_fld_5684 v
  have hc := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hI.prop_fld_2334 core_arithmetic_eq_lem_7230) matrix_linear_mem_lem_1702
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, h_step_hyp_36616, ⟨h_step_hyp_31258, h_step_hyp_37070⟩, h_step_hyp_4520⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.prop_fld_2334
      unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have h_mem_hyp_646 : P ∈ w.IsMultiplicativeSpectrumPoint := hI.hω h_step_hyp_36616
  obtain ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78⟩ := hI.prop_fld_166 P h_step_hyp_36616
  have key := artin_galois_prop_of_prime_inj_lem_4 hI h3 h_step_hyp_36616 h_mvpoly_poly_hyp_118 h_ideal_hyp_78 h_step_hyp_31258 (fun v => h_step_hyp_37070 v (Finset.mem_univ v) h_mvpoly_poly_hyp_118 h_ideal_hyp_78) core_arithmetic_eq_lem_1284 ht Z
    IsConvexMeasureExistsPred82 hΘ κ hκ A₀ h_inj_hyp_84 hA E₁ h_step_hyp_51328 h_step_hyp_53112 h_step_hyp_61536 (by rw [h_step_hyp_54682]; exact h_step_hyp_38010 P h_mem_hyp_646)
    (fun hP nd hnd artin_galois_le_lem_3434 z hz s p hp => h_step_hyp_4520 hP nd hnd artin_galois_le_lem_3434 z hz s p hp)
  have h_zmod_eq_hyp_14 : E₁.toData2 = h_step_hyp_7600 := by
    apply artin_galois_eq_lem_674
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, h_step_hyp_53112, hgl, matrix_exists_lem_100]
      | cast v => rw [E₁.cast, h_step_hyp_51328, h_mem_hyp_16, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [h_step_hyp_54682, h_log_height_finrank_le_hyp]
      | cast v => rw [h_step_hyp_61536, h_step_hyp_12788]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [h_step_hyp_49112, h_step_hyp_27298]
      | cast v => rw [h_step_hyp_34922, h_step_hyp_34740]
  have hh : E₁.h w.W.mass = h_step_hyp_7600.matrixLinearDef_38 := by rw [← h_zmod_eq_hyp_14]
  rw [hh] at key
  exact key

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1024
