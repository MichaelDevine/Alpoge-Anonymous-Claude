module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

public section

namespace Corollaries

open Real WeierstrassCurve

private lemma abs_lt_lem_442 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_contra h
  rw [not_lt] at h
  have h4 : W.c₄ = 0 := by
    have h3 : |W.c₄| ^ 3 ≤ 0 := (le_max_left _ _).trans h
    have : |W.c₄| ≤ 0 := by
      by_contra h'
      rw [not_le] at h'
      linarith [pow_pos h' 3]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have core_arithmetic_eq_lem_23628 : W.c₆ = 0 := by
    have : W.c₆ ^ 2 ≤ 0 := (le_max_right _ _).trans h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  apply hΔ
  have := W.c_relation
  rw [h4, core_arithmetic_eq_lem_23628] at this
  linarith

private lemma abelian_heights_lt_lem_86 (W : WeierstrassCurve ℤ) : 0 < (abelianHeightsDef_422 W : ℝ) := by
  unfold abelianHeightsDef_422 prodDef_90
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma abs_eq_lem_944 (W : WeierstrassCurve ℤ) :
    normDef (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [normDef, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma abs_eq_lem_1238 (W : WeierstrassCurve ℤ) :
    max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [map_c₄, map_c₆, eq_intCast]
  push_cast
  rfl

private lemma abs_ne_zero_lem_198 (hG : IsAbsExistsPred280) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ≤ C * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ) ∧
      (|W.Δ| : ℝ) ≤ C * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ) := by
  obtain ⟨C, hC⟩ := hG δ hδ
  refine ⟨max C 1, by positivity, fun W hΔ hW => ?_⟩
  have h := hC W hΔ hW
  have hN := (Real.rpow_pos_of_pos (abelian_heights_lt_lem_86 W) (6 + δ)).le
  have hle : C * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ) ≤ max C 1 * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  push_cast at h ⊢
  exact ⟨(le_max_left _ _).trans (h.trans hle),
    ((le_max_right _ _).trans h).trans hle⟩

private lemma abelian_heights_le_lem_792 {S C N δ : ℝ} (hS : 0 < S) (hC : 0 < C) (hN : 0 < N)
    (h : S ≤ C * N ^ (6 + 12 * δ)) :
    C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) ≤ S ^ (-(1 / 12 : ℝ)) := by
  have e : C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) =
      (C * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    congr 2
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hS h (by norm_num)

private lemma abelian_heights_eq_lem_2420 (hA : IsAbelianHeightsNeZeroPred2) (hG : IsAbsExistsPred280) : IsAbelianHeightsExistsPred222 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := abs_ne_zero_lem_198 hG (by positivity : 0 < 12 * δ)
  refine ⟨log C / 12, fun W hΔ hW => ?_⟩
  have h_lt_hyp_2038 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (abs_lt_lem_442 W hΔ)
  have h_step_hyp_33052 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have h_step_hyp_2292 := hA _ h_step_hyp_33052
  rw [abs_eq_lem_944] at h_step_hyp_2292
  have hN := abelian_heights_lt_lem_86 W
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_pos_of_pos h_lt_hyp_2038 _
  have diff_on_diff_exists_lem_8 : log (((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      log (curveArea (W.map (Int.castRingHom ℂ))) := Real.log_le_log polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_2292
  rw [Real.log_rpow h_lt_hyp_2038] at diff_on_diff_exists_lem_8
  have h_log_hyp_372 := Real.log_le_log h_lt_hyp_2038 (hS W hΔ hW).1
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN] at h_log_hyp_372
  unfold faltingsHeightInt
  nlinarith

private lemma abelian_heights_prop_lem_112 (hR : IsAbsNeZeroPred42) (hP : IsNormNeZeroPred2) (hG : IsAbsExistsPred280) :
    IsNormExistsPred98 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := abs_ne_zero_lem_198 hG (by positivity : 0 < 12 * δ)
  refine ⟨(1 / 3) * C ^ (-(1 / 12 : ℝ)), by positivity, fun W hΔ hW => ?_⟩
  have h_lt_hyp_2038 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (abs_lt_lem_442 W hΔ)
  have key := abelian_heights_le_lem_792 h_lt_hyp_2038 hC (abelian_heights_lt_lem_86 W) (hS W hΔ hW).1
  have hpos : 0 ≤ C ^ (-(1 / 12 : ℝ)) * (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ)) := by positivity
  constructor
  · have h_ne_zero_hyp_1774 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
      rw [map_Δ, eq_intCast]
      exact_mod_cast hΔ
    have h := hR _ h_ne_zero_hyp_1774
    rw [abs_eq_lem_1238] at h
    nlinarith
  · intro L hL ω hω h_step_hyp_2520
    have h := hP _ L hL ω hω h_step_hyp_2520
    rw [abs_eq_lem_944] at h
    nlinarith

private lemma abelian_heights_eq_lem_2954 (hD : CombinatoricsGraphNs954) (hG : IsAbsExistsPred280) : IsProdExistsPred16 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := abs_ne_zero_lem_198 hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D, hD'⟩ := hD (δ / 7) (by positivity)
  refine ⟨max D 0 * C ^ (δ / 7), fun W hΔ hW => ?_⟩
  have hn : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [← Nat.card_divisors hn]
  have hN := abelian_heights_lt_lem_86 W
  have h1 := hD' W.Δ.natAbs
  have hcast : ((W.Δ.natAbs : ℕ) : ℝ) = |(W.Δ : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h7 : |(W.Δ : ℝ)| ≤ C * (abelianHeightsDef_422 W : ℝ) ^ (7 : ℕ) := by
    have := (hS W hΔ hW).2
    norm_num at this
    exact this
  have deriv_coeff_nat_deg_le_lem_6 : ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) ≤ C ^ (δ / 7) * (abelianHeightsDef_422 W : ℝ) ^ δ := by
    rw [hcast]
    calc |(W.Δ : ℝ)| ^ (δ / 7) ≤ (C * (abelianHeightsDef_422 W : ℝ) ^ (7 : ℕ)) ^ (δ / 7) :=
          Real.rpow_le_rpow (abs_nonneg _) h7 (by positivity)
      _ = C ^ (δ / 7) * (abelianHeightsDef_422 W : ℝ) ^ δ := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          congr 2
          push_cast
          ring
  have hnn : 0 ≤ ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := by positivity
  calc ((W.Δ.natAbs.divisors.card : ℕ) : ℝ) ≤ D * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := h1
    _ ≤ max D 0 * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max D 0 * (C ^ (δ / 7) * (abelianHeightsDef_422 W : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (le_max_right _ _)
    _ = max D 0 * C ^ (δ / 7) * (abelianHeightsDef_422 W : ℝ) ^ δ := by ring

theorem abelian_heights_eq_lem_276 : IsAbelianHeightsEqPred676 := fun hA hR hP hD hG =>
  ⟨abelian_heights_eq_lem_2420 hA hG, abelian_heights_prop_lem_112 hR hP hG, abelian_heights_eq_lem_2954 hD hG⟩

end Corollaries
