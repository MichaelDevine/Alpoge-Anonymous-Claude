module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

open PeriodPair

private theorem abelian_heights_eq_zero_lem_236 (L : PeriodPair) {e : ℂ}
    (h₁ : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0) (h₂ : 6 * e ^ 2 - L.g₂ / 2 = 0) :
    abelianHeightsDef_48 L = 0 := by
  have hg₂ : L.g₂ = 12 * e ^ 2 := by linear_combination -2 * h₂
  have hg₃ : L.g₃ = -8 * e ^ 3 := by linear_combination -h₁ - e * hg₂
  rw [abelianHeightsDef_48, hg₂, hg₃]
  ring

theorem abelian_heights_eq_lem_3070 : IsAbelianHeightsEqPred314 := by
  intro h_step_hyp_11352 h_step_hyp_4118 L z
  refine ⟨fun hz => ?_, fun hz h_eq_hyp_3140 => ?_, fun h_eq_hyp_3140 => ?_⟩
  · have hP : meromorphicOrderAt L.weierstrassP z = ((-2 : ℤ) : WithTop ℤ) := by
      rw [L.order_weierstrassP z hz]
      rfl
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hP
  · have han := L.analyticOnNhd_derivWeierstrassP z hz
    have h0 : L.derivWeierstrassP z = 0 := ((h_step_hyp_11352 L).2 z hz).2 h_eq_hyp_3140
    have coeff_ne_zero_of_val_lem : 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 ≠ 0 := fun h =>
      (h_step_hyp_11352 L).1 <| abelian_heights_eq_zero_lem_236 L
        (by rw [← L.derivWeierstrassP_sq z hz, h0, zero_pow two_ne_zero]) h
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
      ((h_step_hyp_4118 L z hz).2.deriv ▸ coeff_ne_zero_of_val_lem)]
    rfl
  · have hz : z ∉ L.lattice := fun hz => h_eq_hyp_3140 (by rw [two_mul]; exact add_mem hz hz)
    have han := L.analyticOnNhd_derivWeierstrassP z hz
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (mt ((h_step_hyp_11352 L).2 z hz).1 h_eq_hyp_3140)]
    rfl

end Corollaries
