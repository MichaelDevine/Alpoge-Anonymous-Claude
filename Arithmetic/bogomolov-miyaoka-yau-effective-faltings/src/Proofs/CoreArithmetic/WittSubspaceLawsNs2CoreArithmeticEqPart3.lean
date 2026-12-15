import Proofs.CoreArithmetic.WittSubspaceLawsNs2CoreArithmeticNe
import Proofs.CoreArithmetic.WittSubspaceLawsNs2ExpNormLe
import Proofs.CombinatoricsGraph.WittSubspaceLawsNs2NormEventually16
import Proofs.CoreArithmetic.WittSubspaceLawsNs2TendstoSumNe

open Set Filter Bornology

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open LinearRecurrenceNs130

theorem core_arithmetic_eq_lem_18390 : IsLinearRecurrenceEqPred108 := by
  intro _ e h_sum_hyp_218 hgr A γ k φ f a D ω hA hk hφ hf hn hr
  obtain ⟨b, hb⟩ := (e.val_fld_3280 A γ k φ f hA hk hφ hf).1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := ncard_eventually_lem e.val_fld_3280 hA hk hφ hf
  obtain ⟨hd, hd'⟩ := h_sum_hyp_218 A γ k φ f ω hA hk hφ hf
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := hr.polynomial_rings_eq_zero_lem_8 hk hφ
    simp [derivIntegralDef, forms]
  obtain ⟨n, ho⟩ : ∃ n : ℕ, a.1.order = -n := ⟨(-a.1.order).toNat, by have := hA.1 a a.2; omega⟩
  obtain ⟨c, hc, R, hR⟩ := hgr A γ k n φ a hA hk hφ ha ho
  have h_eq_hyp_6070 : ∀ᶠ T : ℂ in cobounded ℂ, R < ‖T‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  refine ⟨fun h => ⟨(hr.polynomial_rings_iff_lem_222 hk hφ ha ho).2 (lt_of_not_ge fun hle => h.ne ?_),
    hd' a D hr (sum_eventually_of_ncard_lem hb hk matrix_linear_eq_of_mvpoly_poly_lem_12 hr.1 h)⟩, fun h => core_arithmetic_lt_of_norm_lem_2 hb
      (norm_eventually_of_ncard_sum_lem hb hk matrix_linear_eq_of_mvpoly_poly_lem_12 hn hr.1 fun y => ((hd h.2).2 a D y hr).imp fun _ hQ => hQ.2) ?_⟩
  · obtain ⟨c', hc', hl⟩ := norm_le_of_nat_deg_lem_4 hc hr.1 hk hle
    refine core_arithmetic_eq_of_norm_lem_14 hc' ?_
    filter_upwards [hl, h_eq_hyp_6070, matrix_linear_eq_of_mvpoly_poly_lem_12.filter_mono (le_cofinite ℂ)] with T hl hT hcard
    obtain ⟨x, rfl⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hk.ne')
    exact ⟨x, rfl, hl _ (hR x hT).1⟩
  · obtain ⟨C, hu⟩ := norm_le_of_nat_deg_lem_2 hc ((hr.polynomial_rings_iff_lem_222 hk hφ ha ho).1 h.1)
    refine ⟨k, C, hk, ?_⟩
    filter_upwards [hu, h_eq_hyp_6070] with T hu hT
    rintro x rfl
    exact hu _ (hR x hT).2

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
