module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve

private theorem abelian_heights_eq_lem_2240 {F K : Type} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) : jInv (W.baseChange K) = algebraMap F K (jInv W) := by
  simp [jInv, baseChange, map_c₄, map_Δ]

private theorem abelian_heights_prop_lem_394 {K : Type} [Field K] [DecidablePred fun x : K => x = 0] (x : K) :
    AbsoluteValue.trivial (S := ℝ) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]

private theorem core_arithmetic_prop_lem_618 {K : Type} [Field K] [DecidablePred fun x : K => x = 0] :
    IsNonarchimedean (AbsoluteValue.trivial (R := K) (S := ℝ)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · exact (abelian_heights_prop_lem_394 _).trans
      ((AbsoluteValue.trivial_apply (S := ℝ) hx).symm.le.trans (le_max_left _ _))

private theorem val_iff_lem_328 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    valPrimeSpectrumDef_6 w (0 : F) = 0 := by
  simp [valPrimeSpectrumDef_6]

theorem abelian_heights_ne_zero_lem_284 : IsAbelianHeightsEqPred718 := by
  classical
  intro schemes_curves_eq_lem_3492 hint hclosed F _ _ W p T ρ hΔ hp hp3 hT hρ
  have h_ne_zero_hyp_1428 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_lt_hyp_894 : ρ ≠ 0 := by
    rintro rfl
    have h := hint _ AbsoluteValue.trivial _ core_arithmetic_prop_lem_618 h_ne_zero_hyp_1428 (abelian_heights_prop_lem_394 _)
      (abelian_heights_prop_lem_394 _) (abelian_heights_prop_lem_394 _) (abelian_heights_prop_lem_394 _) p T hp hp3 hT
    rw [← hρ, map_zero, map_zero, AbsoluteValue.trivial_apply h_ne_zero_hyp_1428, one_pow] at h
    norm_num at h
  refine ⟨h_lt_hyp_894, fun w => ?_⟩
  obtain ⟨v, q, core_arithmetic_eq_lem_15176, hq, hvx⟩ := schemes_curves_eq_lem_3492 F w
  have deriv_coeff_nat_deg_le_lem_6 (x : F) (n : ℕ) (hx : x ≠ 0) :
      v (algebraMap F _ x) ^ n = q ^ (-(n * valPrimeSpectrumDef_6 w x)) := by
    rw [hvx x hx, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hle (m n : ℤ) : q ^ m ≤ q ^ n ↔ m ≤ n := zpow_le_zpow_iff_right₀ hq
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := hp.one_le; omega
  obtain ⟨h_step_hyp_47216, h_eq_hyp_6426⟩ := hclosed _ v _ core_arithmetic_eq_lem_15176 h_ne_zero_hyp_1428 p T hp hp3 hT
  rw [abelian_heights_eq_lem_2240, ← hρ] at h_step_hyp_47216 h_eq_hyp_6426
  constructor
  · intro hj
    have hj1 : v (algebraMap F _ (jInv W)) ≤ 1 := by
      by_cases hj0 : jInv W = 0
      · simp [hj0]
      · rw [hvx _ hj0]
        exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have h := h_step_hyp_47216 hj1
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 6, deriv_coeff_nat_deg_le_lem_6 _ _ (by norm_num), hvx _ h_lt_hyp_894,
      hle] at h
    push_cast [hp1] at h
    linarith
  · intro hj
    have hj0 : jInv W ≠ 0 := fun h => by simp [h, val_iff_lem_328] at hj
    rcases h_eq_hyp_6426 (by rw [hvx _ hj0]; exact one_lt_zpow₀ hq (by omega)) with h | h
    · left
      rw [deriv_coeff_nat_deg_le_lem_6 _ _ hj0, hvx _ h_lt_hyp_894, hle, hp1] at h
      linarith
    · right
      rw [deriv_coeff_nat_deg_le_lem_6 _ _ h_lt_hyp_894, deriv_coeff_nat_deg_le_lem_6 _ _ hj0, ← zpow_add₀ (one_pos.trans hq).ne', ← zpow_zero q] at h
      have := zpow_right_injective₀ (one_pos.trans hq) hq.ne' h
      rw [hp1] at this
      linarith

end Corollaries
