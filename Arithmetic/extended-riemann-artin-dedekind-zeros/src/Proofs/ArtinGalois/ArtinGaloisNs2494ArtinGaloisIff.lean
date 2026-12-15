module

public import Proofs.ArtinGalois.ArtinGaloisNs2494CoreArithmetic1846
public import Proofs.ArtinGalois.ArtinGaloisNs2494CardSumEq
public import Proofs.ArtinGalois.ArtinGaloisNs2494LogCardSum
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_iff_lem_788 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.CoreArithmeticNs2718) :
    E.IsLogExpLePred8 (τ, j) = (τ, j) ↔ E.CoreArithmeticNs2718 - E.m₁ ≤ j := by
  have hm := E.prop_fld_324
  have h_nat_deg_hyp_70 := E.prop_fld_2270
  constructor
  · intro h
    have h2 : j + (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ * E.m₁ = j := congrArg Prod.snd h
    by_contra hc
    push_neg at hc
    have hpos : 0 < (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ := Nat.div_pos (by omega) (by omega)
    have h3 : 0 < (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ * E.m₁ := Nat.mul_pos hpos (by omega)
    omega
  · intro h
    have hk : (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by omega)
    show (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - j) / E.m₁) * τ, j + (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
    rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem card_eq_lem_468 (E : SchemesCurvesNs564 L) : (E.IsSumProdNeZeroPred.card : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) * E.m₁ := by
  classical
  have hm := E.prop_fld_324
  have h_nat_deg_hyp_70 := E.prop_fld_2270
  have ht : E.IsSumProdNeZeroPred = Finset.univ ×ˢ Finset.Ico (E.CoreArithmeticNs2718 - E.m₁) E.CoreArithmeticNs2718 := by
    ext ⟨τ, j⟩
    simp only [SchemesCurvesNs564.IsSumProdNeZeroPred, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨τ', j'⟩, hj', he⟩
      have h2 : j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁ = j := congrArg Prod.snd he
      have h1 := Nat.mod_add_div (E.CoreArithmeticNs2718 - 1 - j') E.m₁
      have h3 := Nat.mod_lt (E.CoreArithmeticNs2718 - 1 - j') (by omega : 0 < E.m₁)
      rw [mul_comm] at h1
      simp only at hj'
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(τ, j), by simpa using h2, (artin_galois_iff_lem_788 E τ h2).2 h1⟩
  rw [ht, Finset.card_product, Finset.card_univ, Nat.card_Ico, Nat.cast_mul,
    show E.CoreArithmeticNs2718 - (E.CoreArithmeticNs2718 - E.m₁) = E.m₁ by omega]

theorem card_eq_lem_422 (E : SchemesCurvesNs564 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
  have h := IsGalois.card_aut_eq_finrank ℚ L
  rw [← Module.finrank_eq_card_basis E.w.b, ← h]
  try simp [Nat.card_eq_fintype_card]

theorem log_card_eq_lem_22 (E : SchemesCurvesNs564 L) :
    (E.N₁ : ℝ) * (E.artinGaloisDef_610 * (E.IsSumProdNeZeroPred.card : ℝ)) =
      ((E.N₁ : ℝ) - 1) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  have hD : (Fintype.card E.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (card_eq_lem_422 E).symm
  have h_log_eq_hyp_4 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.IsConvexMeasureLePred64
  rw [card_eq_lem_468, hD, ← h_log_eq_hyp_4, SchemesCurvesNs564.artinGaloisDef_610]
  ring

theorem artin_galois_le_lem_916 (E : SchemesCurvesNs564 L) (k : ℕ) :
    4 * (E.Z ^ (2 * k + 2))⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have h_lt_hyp_530 : 0 < E.Z := by linarith
  rw [inv_pow, ← pow_mul, pow_add, mul_inv, mul_comm k 2]
  have h1 : 0 ≤ (E.Z ^ (2 * k))⁻¹ := by positivity
  have h2 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  nlinarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_nonempty_lem (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁)) →
      ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      dist (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X)) (E.S.nu_2 (E.prodDef_2 σ r X)) ≤
        (Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2494.sum_le_lem_4 hH (2 * k + 2)
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs2494.card_sum_eq_zero_lem_6 (L := L) (2 * k + 2)
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs2494.log_card_sum_eq_zero_lem (L := L) (2 * k + 2)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE m r q _ σ X hm hrm h_mem_hyp_2948 hmn hσ h_step_hyp_31414 hr core_arithmetic_exists_lem_630 polynomial_rings_le_of_mvpoly_poly_lem_152 hq hs h_step_hyp_14030 hX
  have h_step_hyp_23638 := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_eq_hyp_5152 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo := h₁ E h_step_hyp_23638 m r q σ X hm hrm h_mem_hyp_2948 hmn hσ h_step_hyp_31414 hr core_arithmetic_exists_lem_630 polynomial_rings_le_of_mvpoly_poly_lem_152 hq hs h_step_hyp_14030 hX
  have hrd := h₂ E h_step_hyp_29610 m r q σ X hm hrm h_mem_hyp_2948 hmn hσ h_step_hyp_31414 hr hq hX
  have hpi := h₃ E h_eq_hyp_5152 m r q σ X hσ h_step_hyp_31414 hr hq hs hX
  have h_ne_zero_hyp_118 := ArtinGaloisNs2494.log_card_eq_lem_22 E
  have h_eq_hyp_7932 := ArtinGaloisNs2494.artin_galois_le_lem_916 E k
  set CoreArithmeticNs1934 := E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X with h_step_hyp_32580
  set CoreArithmeticNs3006 := E.prodDef_2 σ r X with hPc
  set e := E.g.β ^ 2 * (E.Z ^ (2 * k + 2))⁻¹ with he
  set S := ∑ j ∈ Finset.range r, σ j ^ 2 with hS
  set absDef_460 := (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) with hDL
  set Q := E.artinGaloisDef_610 * (E.IsSumProdNeZeroPred.card : ℝ) with hQ
  have hvol : E.S.convex_measure_eq_lem_7024 (E.S.nu_2 CoreArithmeticNs3006) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 CoreArithmeticNs3006 CoreArithmeticNs3006).2.1
  have h_le_hyp_3500 : dist (E.S.nu_2 CoreArithmeticNs3006) Chain2.o = norm_integral_eq_of_measurable_lem CoreArithmeticNs3006.matrix_linear_eq_lem_3254 := E.S.norm_iff_lem.abs_eq_zero_lem_38 CoreArithmeticNs3006
  have h_eq_hyp_3518 : dist (E.S.nu_2 CoreArithmeticNs3006) (E.S.nu_2 CoreArithmeticNs1934) ^ 2 ≤ norm_integral_eq_of_measurable_lem CoreArithmeticNs3006.matrix_linear_eq_lem_3254 ^ 2 + norm_integral_eq_of_measurable_lem CoreArithmeticNs1934.matrix_linear_eq_lem_3254 ^ 2 - 2 * E.S.b CoreArithmeticNs1934 (E.S.nu_2 CoreArithmeticNs3006) := by
    have h := (E.S.norm_iff_lem.convex_measure_eq_zero_lem_526 CoreArithmeticNs1934 CoreArithmeticNs3006).2 (E.S.norm_iff_lem.nu_2 CoreArithmeticNs3006) hvol
    first
      | (rw [E.S.norm_iff_lem.abs_eq_zero_lem_38 CoreArithmeticNs3006] at h; exact h)
      | (erw [E.S.place.abs_eq_zero_lem_38 CoreArithmeticNs3006] at h; exact h)
      | (erw [h_le_hyp_3500] at h; exact h)
  have h_le_hyp_13650 : norm_integral_eq_of_measurable_lem CoreArithmeticNs3006.matrix_linear_eq_lem_3254 ^ 2 ≤ norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 :=
    pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (FilteredRingGrading.matrix_linear_le_lem_668 E.S.norm_iff_lem.convex_measure_eq_lem_1214 CoreArithmeticNs3006) 2
  have h_le_hyp_10354 : norm_integral_eq_of_measurable_lem CoreArithmeticNs1934.matrix_linear_eq_lem_3254 ^ 2 ≤ norm_integral_eq_of_measurable_lem CoreArithmeticNs1934 ^ 2 :=
    pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (FilteredRingGrading.matrix_linear_le_lem_668 E.S.norm_iff_lem.convex_measure_eq_lem_1214 CoreArithmeticNs1934) 2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have h_le_hyp_1950 : (0 : ℝ) < E.N₁ := by linarith
  have h_lt_hyp_530 : 0 < E.Z := by linarith [E.prop_fld_1142]
  have he0 : 0 ≤ e := by
    rw [he]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg h_lt_hyp_530.le _))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  have has_deriv_eq_lem_62 : dist (E.S.nu_2 CoreArithmeticNs3006) (E.S.nu_2 CoreArithmeticNs1934) ^ 2 ≤ norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 - Q * S + 3 * e := by linarith
  have h1 : ((E.N₁ : ℝ) - 1) * (norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 - e) ≤ ((E.N₁ : ℝ) - 1) * (absDef_460 * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_tot_deg_le_hyp_6 := mul_le_mul_of_nonneg_left has_deriv_eq_lem_62 h_le_hyp_1950.le
  have h_eq_hyp_5852 : (E.N₁ : ℝ) * (Q * S) = ((E.N₁ : ℝ) - 1) * (absDef_460 * S) := by
    rw [← mul_assoc, h_ne_zero_hyp_118]; ring
  have key : (E.N₁ : ℝ) * dist (E.S.nu_2 CoreArithmeticNs3006) (E.S.nu_2 CoreArithmeticNs1934) ^ 2 ≤ norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 + 4 * E.N₁ * e := by
    linarith
  have core_arithmetic_eq_of_matrix_lem_356 : dist (E.S.nu_2 CoreArithmeticNs3006) (E.S.nu_2 CoreArithmeticNs1934) ^ 2 ≤ norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 / E.N₁ + 4 * e := by
    rw [← sub_nonneg]
    have hx : norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 / E.N₁ + 4 * e - dist (E.S.nu_2 CoreArithmeticNs3006) (E.S.nu_2 CoreArithmeticNs1934) ^ 2 =
        (norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 + 4 * E.N₁ * e - E.N₁ * dist (E.S.nu_2 CoreArithmeticNs3006) (E.S.nu_2 CoreArithmeticNs1934) ^ 2) / E.N₁ := by
      field_simp
    rw [hx]
    exact div_nonneg (by linarith) h_le_hyp_1950.le
  rw [dist_comm]
  have polynomial_rings_eq_lem_496 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_nonneg E.g.val_fld_5168.le (inv_nonneg.2 (pow_nonneg h_lt_hyp_530.le _))
  have ha0 : 0 ≤ (Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (convex_measure_eq_zero_lem_728 _)
  refine (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg ha0 polynomial_rings_eq_lem_496) two_ne_zero).1 ?_
  have matrix_linear_eq_lem_2406 : ((Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem CoreArithmeticNs3006) ^ 2 = norm_integral_eq_of_measurable_lem CoreArithmeticNs3006 ^ 2 / E.N₁ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt h_le_hyp_1950.le]
    ring
  have hb2 : 4 * e ≤ (E.g.β * (E.Z ^ k)⁻¹) ^ 2 := by
    rw [he, mul_pow]
    linarith [mul_le_mul_of_nonneg_left h_eq_hyp_7932 (sq_nonneg E.g.β)]
  have hab := mul_nonneg ha0 polynomial_rings_eq_lem_496
  rw [add_sq]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
