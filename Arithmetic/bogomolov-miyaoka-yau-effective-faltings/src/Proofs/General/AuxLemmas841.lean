import Proofs.Valuation.ValuationFinrankSubmodule4

namespace aux_sym_5167.AuxNs6291.Height

theorem AuxNs1409.lead {a c : ℝ} {n₀ : ℤ} (h : ∀ n ≥ n₀, n * a ≤ c) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨m, hm⟩ := exists_int_gt (c / a)
  have h1 := h (max m n₀) (le_max_right _ _)
  have h2 : (m : ℝ) ≤ (max m n₀ : ℤ) := by exact_mod_cast le_max_left _ _
  rw [div_lt_iff₀ ha] at hm
  nlinarith

theorem AuxNs1968 : auxDef_10773 := by
  intro mu fl aux_sym_2417 L Ω F _ _ _ _ _ _ t ht hg C η hη c hc s hs h0
  obtain ⟨E, hE, hd, hm⟩ := aux_sym_2417 L Ω F t ht hg C c hc s hs h0
  obtain ⟨c', n₀, hf⟩ := fl L Ω F t ht hg C η hη E hE
  have hu := (mu L Ω F t ht hg C).2.2
  rw [← sub_nonpos]
  refine AuxNs1409.lead (n₀ := max n₀ 2) (c := c' + c * (c - 1) / 2 * C.aux_sym_5702 + (aux_sym_2928 Ω F - 1) * aux_sym_6081 (C.ν c) s -
    c * (c * (2 * aux_sym_2928 Ω F - 2)) * η) fun n hn => ?_
  have h1 := (hm n (by omega)).1
  have h2 := (hf (c + n) (by omega)).1
  simp only [aux_sym_92, neg_zero, hu n (by omega), hu (c + n) (by omega), hd] at h1 h2
  push_cast at h1 h2
  linarith

end aux_sym_5167.AuxNs6291.Height
