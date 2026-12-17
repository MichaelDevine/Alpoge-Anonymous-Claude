import Proofs.Polynomial.PolyLaurentSubalgebraNeZero
import Proofs.Polynomial.PolyComplexEventuallyLe
import Proofs.Polynomial.PolyLaurentTraceLe
import Proofs.Polynomial.PolyLaurentIdealNe

open Set Filter Bornology

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs5282

theorem aux_lem_23883 : auxDef_6831 := by
  intro _ e h_step_35907 hgr A γ k φ f a D ω hA hk hφ hf hn hr
  obtain ⟨b, hb⟩ := (e.fld_1465 A γ k φ f hA hk hφ hf).1
  have aux_sym_398 := eventually_eq_lem_7 e.fld_1465 hA hk hφ hf
  obtain ⟨hd, hd'⟩ := h_step_35907 A γ k φ f ω hA hk hφ hf
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := hr.aux_eq_zero_lem_13 hk hφ
    simp [aux_sym_1195, aux_sym_4531]
  obtain ⟨n, ho⟩ : ∃ n : ℕ, a.1.order = -n := ⟨(-a.1.order).toNat, by have := hA.1 a a.2; omega⟩
  obtain ⟨c, hc, R, hR⟩ := hgr A γ k n φ a hA hk hφ ha ho
  have h_step_34892 : ∀ᶠ T : ℂ in cobounded ℂ, R < ‖T‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  refine ⟨fun h => ⟨(hr.aux_iff_lem_851 hk hφ ha ho).2 (lt_of_not_ge fun hle => h.ne ?_),
    hd' a D hr (poly_complex_eq_lem_10 hb hk aux_sym_398 hr.1 h)⟩, fun h => lt_of_complex_eventually_lem_2 hb
      (eventually_nhds_le_of_poly_lem_2 hb hk aux_sym_398 hn hr.1 fun y => ((hd h.2).2 a D y hr).imp fun _ hQ => hQ.2) ?_⟩
  · obtain ⟨c', hc', hl⟩ := complex_eventually_le_of_poly_lem_3 hc hr.1 hk hle
    refine eq_of_complex_eventually_lem_4 hc' ?_
    filter_upwards [hl, h_step_34892, aux_sym_398.filter_mono (le_cofinite ℂ)] with T hl hT hcard
    obtain ⟨x, rfl⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hk.ne')
    exact ⟨x, rfl, hl _ (hR x hT).1⟩
  · obtain ⟨C, hu⟩ := complex_eventually_le_of_poly_lem_2 hc ((hr.aux_iff_lem_851 hk hφ ha ho).1 h.1)
    refine ⟨k, C, hk, ?_⟩
    filter_upwards [hu, h_step_34892] with T hu hT
    rintro x rfl
    exact hu _ (hR x hT).2

end aux_sym_5167.aux_sym_7962.aux_sym_3661
