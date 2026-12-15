module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

private lemma matrix_linear_mem_lem_218 {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) :
    2 * x ∈ L.lattice := by
  simpa [two_mul] using add_mem hx hx

private lemma matrix_linear_mem_of_card_lem_6 (h_card_hyp_106 : IsCardMemPred) {L L' : PeriodPair} {s : Finset ℂ}
    (h_step_hyp_20072 : IsAbelianHeightsExistsPred136 L L' s) (heven : Even s.card) {x : ℂ} (hx : x ∈ L'.lattice)
    (h_step_hyp_60530 : 2 * x ∈ L.lattice) : x ∈ L.lattice := by
  obtain ⟨k, hk⟩ := heven
  have hmul := h_card_hyp_106 L L' s h_step_hyp_20072 x hx
  have hsub := sub_mem hmul (Submodule.smul_mem L.lattice (k : ℤ) h_step_hyp_60530)
  convert hsub using 1
  rw [hk, zsmul_eq_mul]
  push_cast
  ring

private lemma matrix_linear_prop_lem_1854 (L : PeriodPair) :
    L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rwa [show ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 2 + L.ω₂ / 2 by
    push_cast; ring] at h

theorem matrix_linear_eq_lem_4938 : IsAbelianHeightsEqPred254 := by
  intro h_card_hyp_106 h_step_hyp_34768 h_step_hyp_11352 L L' s hle heven hs hinj hcov
  have h_step_hyp_20072 : IsAbelianHeightsExistsPred136 L L' s := ⟨hle, hs, hinj, hcov⟩
  set a := L.ω₁ / 2
  set b := L.ω₂ / 2
  have h_step_hyp_34306 : 2 * a ∈ L.lattice := by simpa [a, mul_div_cancel₀] using L.ω₁_mem_lattice
  have h2b : 2 * b ∈ L.lattice := by simpa [b, mul_div_cancel₀] using L.ω₂_mem_lattice
  have ha : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : b ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hab : a + b ∉ L.lattice := matrix_linear_prop_lem_1854 L
  have h_step_hyp_31340 : 2 * (a + b) ∈ L.lattice := by rw [mul_add]; exact add_mem h_step_hyp_34306 h2b
  have hnot : ∀ c, 2 * c ∈ L.lattice → c ∉ L.lattice → c ∉ L'.lattice := fun c h_step_hyp_60864 hc hc' ↦
    hc (matrix_linear_mem_of_card_lem_6 h_card_hyp_106 h_step_hyp_20072 heven hc' h_step_hyp_60864)
  set z := L'.ω₁ / 4
  have hz : 2 * z ∉ L'.lattice := by
    rw [show 2 * z = L'.ω₁ / 2 by ring]
    exact L'.ω₁_div_two_notMem_lattice
  have deriv_card_coeff_prop_lem : ∀ c, 2 * c ∈ L'.lattice → z + c ∉ L'.lattice := fun c hc h ↦ hz (by
    convert sub_mem (matrix_linear_mem_lem_218 h) hc using 1
    ring)
  have hzt : ∀ t ∈ s, 2 * (z + t) ∉ L.lattice := fun t ht h ↦ hz (by
    convert sub_mem (hle h) (matrix_linear_mem_lem_218 (hs t ht).1) using 1
    ring)
  have hT := fun c hc ↦ h_step_hyp_34768 L L' s h_step_hyp_20072 heven (z + c) (deriv_card_coeff_prop_lem c hc)
  have h0 := h_step_hyp_34768 L L' s h_step_hyp_20072 heven z (by simpa using deriv_card_coeff_prop_lem 0 (by simp))
  have mvpoly_poly_tot_deg_le_lem_206 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 (hT a (hle h_step_hyp_34306)))
    (hT b (hle h2b))) (hT (a + b) (hle h_step_hyp_31340))
  have h_abs_hyp_36 : ∀ t ∈ s, L.derivWeierstrassP (z + t) * L.derivWeierstrassP (z + a + t) *
      L.derivWeierstrassP (z + b + t) * L.derivWeierstrassP (z + (a + b) + t) =
        abelianHeightsDef_48 L := fun t ht ↦ by
    rw [add_right_comm z a, add_right_comm z b, add_right_comm z (a + b)]
    exact h_step_hyp_11352 L a b h_step_hyp_34306 h2b ha hb hab (z + t) (hzt t ht)
  have hL := h_step_hyp_11352 L a b h_step_hyp_34306 h2b ha hb hab z (fun h ↦ hz (hle h))
  have hL' := h_step_hyp_11352 L' a b (hle h_step_hyp_34306) (hle h2b) (hnot a h_step_hyp_34306 ha) (hnot b h2b hb)
    (hnot (a + b) h_step_hyp_31340 hab) z hz
  change abelianHeightsDef_48 L' * _ = abelianHeightsDef_48 L ^ _
  rw [← hL', pow_succ (abelianHeightsDef_48 L) s.card,
    ← Finset.prod_const (b := abelianHeightsDef_48 L), ← Finset.prod_congr rfl h_abs_hyp_36, ← hL]
  simp only [Finset.prod_mul_distrib]
  linear_combination -mvpoly_poly_tot_deg_le_lem_206

end Corollaries
