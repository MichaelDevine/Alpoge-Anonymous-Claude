module
public import Proofs.Weierstrass.WeierstrassDetPrime

@[expose] public section

namespace AuxNs3019

private lemma aux_le_lem_6404 {h : ℝ} {k M : ℕ} (hk : k ≤ M) (hM : 0 < M)
    (hh : h < 1 / ((M : ℝ) ^ 2)) : (k : ℝ) ^ 2 * h ≤ 1 := by
  have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  rcases le_or_gt 0 h with h0 | h0
  · have h_step_24474 : (k : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
    calc (k : ℝ) ^ 2 * h ≤ (M : ℝ) ^ 2 * h := mul_le_mul_of_nonneg_right h_step_24474 h0
      _ ≤ (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 2) := by     gcongr
      _ = 1 := by field_simp
  · have : (k : ℝ) ^ 2 * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
    linarith

theorem aux_lem_14617 : auxDef_5970 := by
  intro h_step_18966 h_step_30468 h_step_40890 A B hD H hH P hP
  set M : ℕ := auxDef_1353 (1 + auxDef_349 * H) + 1 with h_step_20107
  have hden : ((auxDef_5439 H : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
    simp [auxDef_5439, h_step_20107]
  rw [hden]
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have h_step_52482 : 0 < M := Nat.succ_pos _
  let f : ℕ → auxDef_2138 A B := fun k ↦ (k + 1) • P
  have hinj : Function.Injective f := by
    intro a b hab
    have := (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP) hab
    omega
  let s : Finset (auxDef_2138 A B) := (Finset.range M).image f
  have hcard : s.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hbound : ∀ Q ∈ s, Q.naiveHeight ≤ ((1 + auxDef_349 * H : ℕ) : ℝ) := by
    intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
    have h_step_24474 : k + 1 ≤ M := Finset.mem_range.mp hk
    have hq := h_step_30468 A B hD P ((k + 1 : ℕ) : ℤ)
    rw [natCast_zsmul] at hq
    have hcan : filterDef_7 (f k) ≤ 1 := by
      change filterDef_7 ((k + 1) • P) ≤ 1
      rw [hq]
      push_cast
      exact_mod_cast aux_le_lem_6404 (h := filterDef_7 P) h_step_24474 h_step_52482 hlt
    have hc := h_step_18966 A B hD (f k)
    have hab := (abs_le.mp hc).1
    have h_step_5067 : logDef_64 A B ≤ (H : ℝ) := hH
    have h_step_21241 : (auxDef_349 : ℝ) = 8 := by norm_num [auxDef_349]
    rw [h_step_21241] at hab
    push_cast
    rw [h_step_21241]
    linarith
  have := h_step_40890 A B hD (1 + auxDef_349 * H) s hbound
  omega

end AuxNs3019
