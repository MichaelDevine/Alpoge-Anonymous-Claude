module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618InjLeCard
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart21
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExp
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ExpLeLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLeZmod
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart48
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_780 (hH : IsExpGaloisExistsPred L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (N : ℕ) [NeZero N] (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (ArtinGaloisStruct100 MatrixLinearNs2022 F) := by
  classical
  obtain ⟨c', h_step_hyp_16896, hL⟩ := artin_galois_le_of_galois_lem_6 hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g h_card_lt_hyp σ₀ σ₁ _ _ _ _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ N _ AlgebraicNumbers _ MatrixLinearNs2022 F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.ArtinGaloisNs846 sc.ω := h_card_lt_hyp.2.2.1.artin_galois_le_lem_506
  have prop_fld_2202 : w.artinGaloisDef_1328 ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans h_card_lt_hyp.2.2.2
  obtain ⟨k, h_step_hyp_5224⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_1204 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos val_fld_2864 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ val_fld_5822
    rw [h_step_hyp_5224]; linarith only [h1, h2, h3]
  obtain ⟨cN, h_inj_hyp_346, hcb⟩ := inj_le_of_card_lem k F hF
  have h_eq_hyp_5988 : w.ArtinGaloisNs1530 c' sc g := CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (by omega) h_card_lt_hyp
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_card_lt_hyp.1.2.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_mem_hyp_2608 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := ConvexMeasureNs10.prime_sum_le_lem_28 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.computable_exists_lem_38 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  let h_step_hyp_62706 : ArtinGaloisNs2146 w sc g c' σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers :=
    { MatrixLinearNs2022 with
      prop_fld_1736 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
          (by positivity)) (MatrixLinearNs2022.prop_fld_1736 γ).1, (MatrixLinearNs2022.prop_fld_1736 γ).2⟩
      val_fld_5894 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (Nat.cast_nonneg _))
          MatrixLinearNs2022.val_fld_5894.1, MatrixLinearNs2022.val_fld_5894.2⟩ }
  have val_fld_5684 := fun v : Fin k => hL w sc g h_eq_hyp_5988 hω prop_fld_2202 σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers h_step_hyp_62706 k h_le_hyp_1204 (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z h_step_hyp_51068 hzint h_step_hyp_12788 h_step_hyp_59780 using val_fld_5684
  let D : ConvexMeasureNs2026.Data2 w.W.M k :=
    { g := fun v => toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [coreArithmeticDef_198, Matrix.det_fin_two]
      IsMatrixLePred24 := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply h_inj_hyp_346
        simp [coreArithmeticDef_198] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => MatrixLinearNs2022.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = MatrixLinearNs2022.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := ArtinGaloisNs1452.artin_galois_prop_of_inj_lem_36 h_step_hyp_16896 le_rfl h_card_lt_hyp MatrixLinearNs2022 h_step_hyp_5224 cN h_inj_hyp_346
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR h_step_hyp_51068 h_step_hyp_12788 h_step_hyp_59780
  obtain ⟨hnz, submodule_le_lem_172, matrix_linear_eq_lem_5466, hfl, hsq, h_sum_hyp_8⟩ := ArtinGaloisNs1452.card_le_of_zmod_lem_12 h_step_hyp_16896 le_rfl h_card_lt_hyp MatrixLinearNs2022 h_step_hyp_5224 hI
  have hneg := ArtinGaloisNs1452.artin_galois_le_lem_1048 h_step_hyp_16896 le_rfl h_card_lt_hyp MatrixLinearNs2022 h_step_hyp_5224 hI
  have h_eq_hyp_8354 := ArtinGaloisNs1452.abs_ne_zero_lem_30 h_step_hyp_16896 le_rfl h_card_lt_hyp MatrixLinearNs2022 h_step_hyp_5224 hI
  have hfp := ArtinGaloisNs1452.log_ne_lem_2 h_step_hyp_16896 le_rfl h_card_lt_hyp MatrixLinearNs2022 h_step_hyp_5224 hI
  have hfi := ArtinGaloisNs1452.artin_galois_prop_lem_560 h_step_hyp_16896 le_rfl h_card_lt_hyp MatrixLinearNs2022 h_step_hyp_5224 hI
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_8648 : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ val_fld_5822
  have h_le_hyp_12524 : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    h_card_lt_hyp.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have he1 : sc.e ≤ 1 := h_le_hyp_12524.trans (inv_le_one_of_one_le₀ h_le_hyp_8648)
  have h_step_hyp_1286 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le val_fld_5822
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.prop_fld_2020.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.core_arithmetic_lt_lem_244]
  have h_le_hyp_1364 : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := h_step_hyp_5224
    cN := cN
    h_inj_hyp_130 := h_inj_hyp_346
    prop_fld_1922 := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    prop_fld_2258 := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    convex_measure_le_lem_1566 := by positivity
    core_arithmetic_le_lem_4212 := le_rfl
    h_step_hyp_16448 := hnz
    norm_eq_lem_460 := submodule_le_lem_172
    matrix_linear_le_lem_882 := matrix_linear_eq_lem_5466
    card_abs_le_of_inj_lem := hfl
    h_sqrt_le_hyp_50 := hsq
    neg := hneg
    prop_fld_1622 := by
      intro u hu h_step_hyp_4510 t core_arithmetic_eq_lem_1284 ht Θ _ _ hΘ Z IsConvexMeasureExistsPred82 κ hκ A₀ h_inj_hyp_84 hA
      obtain ⟨y, hy1, hy2, h_eq_hyp_7082⟩ := artin_galois_prop_of_log_exp_lem hI h3 u hu h_step_hyp_4510 core_arithmetic_eq_lem_1284 ht Z IsConvexMeasureExistsPred82 hΘ κ (hκ.trans h_le_hyp_1364) A₀ h_inj_hyp_84
        (fun γ hγ o o' h => congrArg (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1)) (hA γ hγ o o' h))
      have hG : MatrixLinearNs2022.polynomialRingsDef_1168 t A₀ = artinGaloisDef_1034 sc.n MatrixLinearNs2022.b MatrixLinearNs2022.j MatrixLinearNs2022.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show IsArtinGaloisEqPred842 sc g = IsLogCardNeZeroPred (g.β * sc.T ^ 2) sc.T from rfl]; linarith [h_sum_hyp_8]⟩
    prop_fld_2176 := by
      intro t core_arithmetic_eq_lem_1284 ht Θ _ _ hΘ Z IsConvexMeasureExistsPred82 κ hκ A₀ h_inj_hyp_84 hA
      obtain ⟨y, hy1, hy2, h_eq_hyp_7082⟩ := artin_galois_prop_of_exp_card_lem_2 hI h3 core_arithmetic_eq_lem_1284 ht Z IsConvexMeasureExistsPred82 hΘ κ (hκ.trans h_le_hyp_1364) A₀ h_inj_hyp_84
        (fun γ hγ o o' h => congrArg (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1)) (hA γ hγ o o' h))
      have hG : MatrixLinearNs2022.polynomialRingsDef_1168 t A₀ = artinGaloisDef_1034 sc.n MatrixLinearNs2022.b MatrixLinearNs2022.j MatrixLinearNs2022.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show IsArtinGaloisEqPred842 sc g = IsLogCardNeZeroPred (g.β * sc.T ^ 2) sc.T from rfl]; linarith [h_sum_hyp_8]⟩
    prop_fld_1014 := hfp
    prop_fld_2254 := hfi
    mean := h_eq_hyp_8354 }⟩

end AnalyticZeroFree.Field.Quantitative
