module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

private lemma mem_of_complex_lem_14 {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) :
    2 * x ∈ L.lattice := by
  simpa [two_mul] using add_mem hx hx

private lemma mem_of_complex_finset_lem_7 (h_step_32847 : complexFinsetCardDef) {L L' : PeriodPair} {s : Finset ℂ}
    (h_step_17762 : complexFinsetDef_9 L L' s) (heven : Even s.card) {x : ℂ} (hx : x ∈ L'.lattice)
    (h_step_53569 : 2 * x ∈ L.lattice) : x ∈ L.lattice := by
  obtain ⟨k, hk⟩ := heven
  have hmul := h_step_32847 L L' s h_step_17762 x hx
  have hsub := sub_mem hmul (Submodule.smul_mem L.lattice (k : ℤ) h_step_53569)
  convert hsub using 1
  rw [hk, zsmul_eq_mul]
  push_cast
  ring

private lemma aux_lem_24530 (L : PeriodPair) :
    L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rwa [show ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 2 + L.ω₂ / 2 by
    push_cast; ring] at h

theorem aux_lem_11837 : auxDef_3288 := by
  intro h_step_32847 h_step_30636 h_step_9969 L L' s hle heven hs hinj hcov
  have h_step_17762 : complexFinsetDef_9 L L' s := ⟨hle, hs, hinj, hcov⟩
  set a := L.ω₁ / 2
  set b := L.ω₂ / 2
  have h_step_30231 : 2 * a ∈ L.lattice := by simpa [a, mul_div_cancel₀] using L.ω₁_mem_lattice
  have h2b : 2 * b ∈ L.lattice := by simpa [b, mul_div_cancel₀] using L.ω₂_mem_lattice
  have ha : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : b ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hab : a + b ∉ L.lattice := aux_lem_24530 L
  have h_step_27648 : 2 * (a + b) ∈ L.lattice := by rw [mul_add]; exact add_mem h_step_30231 h2b
  have hnot : ∀ c, 2 * c ∈ L.lattice → c ∉ L.lattice → c ∉ L'.lattice := fun c h_step_53852 hc hc' ↦
    hc (mem_of_complex_finset_lem_7 h_step_32847 h_step_17762 heven hc' h_step_53852)
  set z := L'.ω₁ / 4
  have hz : 2 * z ∉ L'.lattice := by
    rw [show 2 * z = L'.ω₁ / 2 by ring]
    exact L'.ω₁_div_two_notMem_lattice
  have aux_sym_1439 : ∀ c, 2 * c ∈ L'.lattice → z + c ∉ L'.lattice := fun c hc h ↦ hz (by
    convert sub_mem (mem_of_complex_lem_14 h) hc using 1
    ring)
  have hzt : ∀ t ∈ s, 2 * (z + t) ∉ L.lattice := fun t ht h ↦ hz (by
    convert sub_mem (hle h) (mem_of_complex_lem_14 (hs t ht).1) using 1
    ring)
  have hT := fun c hc ↦ h_step_30636 L L' s h_step_17762 heven (z + c) (aux_sym_1439 c hc)
  have h0 := h_step_30636 L L' s h_step_17762 heven z (by simpa using aux_sym_1439 0 (by simp))
  have aux_sym_8200 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 (hT a (hle h_step_30231)))
    (hT b (hle h2b))) (hT (a + b) (hle h_step_27648))
  have h_step_12338 : ∀ t ∈ s, L.derivWeierstrassP (z + t) * L.derivWeierstrassP (z + a + t) *
      L.derivWeierstrassP (z + b + t) * L.derivWeierstrassP (z + (a + b) + t) =
        complexDef_31 L := fun t ht ↦ by
    rw [add_right_comm z a, add_right_comm z b, add_right_comm z (a + b)]
    exact h_step_9969 L a b h_step_30231 h2b ha hb hab (z + t) (hzt t ht)
  have hL := h_step_9969 L a b h_step_30231 h2b ha hb hab z (fun h ↦ hz (hle h))
  have hL' := h_step_9969 L' a b (hle h_step_30231) (hle h2b) (hnot a h_step_30231 ha) (hnot b h2b hb)
    (hnot (a + b) h_step_27648 hab) z hz
  change complexDef_31 L' * _ = complexDef_31 L ^ _
  rw [← hL', pow_succ (complexDef_31 L) s.card,
    ← Finset.prod_const (b := complexDef_31 L), ← Finset.prod_congr rfl h_step_12338, ← hL]
  simp only [Finset.prod_mul_distrib]
  linear_combination -aux_sym_8200

end AuxNs3019
