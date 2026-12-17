module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial

namespace MvpolyAlgHomNs3

theorem aux_eq_lem_8990 (x : ℝ) (n : ℕ) : x ^ (((n : ℚ)) : ℝ) = x ^ n := by
  rw [Rat.cast_natCast, Real.rpow_natCast]

variable {σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199} {n : ℕ} {a s : ℚ}

theorem aux_iff_lem_1422 (hσ : ∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (κ c : ℝ) (w : ℚ × ℚ) :
    aux_sym_3472 σ w ∈ auxDef_6577 n a κ c ↔ |(s : ℝ)| * |(w.1 : ℝ)| ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [auxDef_6577, Set.mem_ofPred_eq, hσ, aux_eq_lem_8990]
  push_cast
  rw [add_sub_cancel_right, abs_mul]

theorem aux_iff_lem_947 (κ c : ℝ) (w : ℚ × ℚ) :
    w ∈ AuxNs6656 n κ c ↔ 0 < w.1 ∧ (w.1 : ℝ) ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [AuxNs6656, Set.mem_ofPred_eq, aux_eq_lem_8990]

theorem aux_lem_33534 (hσ : ∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) :
    aux_sym_3472 σ 0 = 0 := by
  rw [hσ]
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 hn)]

theorem aux_eq_lem_13670 (hσ : ∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) (z : ℚ × ℚ) :
    aux_sym_3472 σ ((z.1 - a * z.2 ^ n) / s, z.2) = z := by
  rw [hσ]
  ext
  · simp only
    field_simp
    ring
  · rfl

theorem aux_sym_3562 (hσ : ∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (e : ℤ)
    (hs : s * (e * a.den) = 1) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, aux_sym_3472 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(e * (a.den * z.1 - a.num * z.2 ^ n), z.2), ?_⟩
  rw [hσ]
  ext
  · simp only
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination ((z.1 : ℚ) - a * (z.2 : ℚ) ^ n) * hs
  · rfl

theorem aux_sym_6858 (hσ : ∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) {r κ c : ℝ} (hr : 0 < r)
    (hs : |(s : ℝ)| = r) {S : Set (ℚ × ℚ)} (hS : auxDef_6577 n a κ c ⊆ S) :
    AuxNs6656 n (κ / r) c ⊆ aux_sym_3472 σ ⁻¹' S := by
  intro w hw
  rw [aux_iff_lem_947] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  refine hS ((aux_iff_lem_1422 hσ κ c w).2 ⟨?_, h2⟩)
  have h_step_51736 : (0 : ℝ) < w.1 := by exact_mod_cast h0
  rw [hs, abs_of_pos h_step_51736]
  calc r * (w.1 : ℝ) ≤ r * (κ / r * (w.2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = κ * (w.2 : ℝ) ^ n := by field_simp

theorem aux_decl_291 (hσ : ∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 2 ≤ n) {κ c : ℝ}
    (hκ : 0 < κ)
    {S : Set (ℚ × ℚ)} (hS : auxDef_6577 n a κ c ⊆ S) : aux_sym_4585 (aux_sym_3472 σ ⁻¹' S) := by
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max c 1) (|(s : ℝ)| * |(A : ℝ)| / κ))
  refine ⟨N, fun z hz hcz => hS ((aux_iff_lem_1422 hσ κ c z).2 ⟨?_, ?_⟩)⟩
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    have h1 : 1 < (z.2 : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (hN.trans h2)
    have hA : |(z.1 : ℝ)| ≤ |(A : ℝ)| * z.2 := by
      have : |z.1| ≤ A * z.2 := hz
      have : |(z.1 : ℝ)| ≤ A * z.2 := by exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hB : |(s : ℝ)| * |(A : ℝ)| < κ * z.2 := by
      rw [mul_comm κ, ← div_lt_iff₀ hκ]
      exact (le_max_right _ _).trans_lt (hN.trans h2)
    calc |(s : ℝ)| * |(z.1 : ℝ)| ≤ |(s : ℝ)| * (|(A : ℝ)| * z.2) :=
          mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = (|(s : ℝ)| * |(A : ℝ)|) * z.2 := by ring
      _ ≤ (κ * z.2) * z.2 := mul_le_mul_of_nonneg_right hB.le (by linarith)
      _ = κ * (z.2 : ℝ) ^ 2 := by ring
      _ ≤ κ * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hn) hκ.le
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hN.trans h2)

theorem aux_lem_18127 {σ₁ σ₂ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199} (h_step_13932 : ∀ z, aux_sym_3472 σ₁ z = (s * z.1 + a * z.2 ^ n, z.2))
    (h_step_49230 : ∀ z, aux_sym_3472 σ₂ z = (-s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) {κ₁ κ₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    auxDef_6577 n a (min κ₁ κ₂ * |(s : ℝ)|) (max c₁ c₂) ⊆
      aux_sym_3472 σ₁ '' AuxNs6656 n κ₁ c₁ ∪ aux_sym_3472 σ₂ '' AuxNs6656 n κ₂ c₂ ∪ aux_sym_3472 σ₁ '' {z | |z.1| ≤ 0} := by
  intro z hz
  have hs' : (0 : ℝ) < |(s : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  have key : ∀ (τ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (t : ℚ) (κ' c' : ℝ), |(t : ℝ)| = |(s : ℝ)| → min κ₁ κ₂ ≤ κ' →
      c' ≤ max c₁ c₂ →
      (∀ w, aux_sym_3472 τ w = (t * w.1 + a * w.2 ^ n, w.2)) → 0 < (z.1 - a * z.2 ^ n) / t →
      ((z.1 - a * z.2 ^ n) / t, z.2) ∈ AuxNs6656 n κ' c' := by
    intro τ t κ' c' ht hκ' hc' hτ hpos
    have htne : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz' := hz
    rw [← aux_eq_lem_13670 hτ htne z, aux_iff_lem_1422 hτ, ht] at hz'
    obtain ⟨hb, hz2⟩ := hz'
    have h_step_21560 : (0 : ℝ) < z.2 := lt_of_le_of_lt (le_max_of_le_left hc₁) hz2
    rw [aux_iff_lem_947]
    refine ⟨hpos, ?_, lt_of_le_of_lt hc' hz2⟩
    have hb' : |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := by
      simp only at hb
      have h3 : |(s : ℝ)| * |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤
          |(s : ℝ)| * (min κ₁ κ₂ * (z.2 : ℝ) ^ n) := by linarith
      exact le_of_mul_le_mul_left h3 hs'
    calc (((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)
          ≤ |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| := le_abs_self _
      _ ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := hb'
      _ ≤ κ' * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hκ' (by positivity)
  rcases lt_trichotomy ((z.1 - a * z.2 ^ n) / s) 0 with h | h | h
  · refine Or.inl (Or.inr ⟨_, key σ₂ (-s) κ₂ c₂ (by push_cast; exact abs_neg _) (min_le_right _ _)
      (le_max_right _ _) h_step_49230 ?_, aux_eq_lem_13670 h_step_49230 (neg_ne_zero.2 hs) z⟩)
    rw [div_neg]
    exact neg_pos.2 h
  · refine Or.inr ⟨_, ?_, aux_eq_lem_13670 h_step_13932 hs z⟩
    simp only [Set.mem_ofPred_eq, h, abs_zero, le_refl]
  · exact Or.inl (Or.inl ⟨_, key σ₁ s κ₁ c₁ rfl (min_le_left _ _) (le_max_left _ _) h_step_13932 h,
      aux_eq_lem_13670 h_step_13932 hs z⟩)

theorem aux_sym_389 (hL : auxDef_6153) (hT : auxDef_181) {f : aux_sym_3199} {S : Set (ℚ × ℚ)} {κ c r : ℝ}
    (hσ : ∀ z, aux_sym_3472 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) (hr : 0 < r)
    (hsr : |(s : ℝ)| = r) (hκ : 0 < κ) (hc : 0 < c) (hS : auxDef_6577 n a κ c ⊆ S)
    (h_step_1037 : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, aux_sym_3472 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (aux_sym_8921 : 3 ≤ f.totalDegree) (h_step_49023 : n = 1 ∨ 2 ≤ f.degreeOf 0)
    (h_step_3290 : (σ f).degreeOf 0 = f.degreeOf 0) (h_step_25190 : n = 1 → (σ f).totalDegree = f.totalDegree)
    (hst : mvpolyDef_256 (σ f) n) :
    AuxNs5216 f S ∨ ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ auxDef_10555 f (aux_sym_3472 σ '' AuxNs6656 n κ' c') ∧
      auxDef_10555 f (aux_sym_3472 σ '' {z | |z.1| ≤ 0}) := by
  have h0 := aux_lem_33534 hσ hn
  have hpre : (3 ≤ (σ f).totalDegree ∧ ((n : ℚ)) ≤ 1) ∨ aux_sym_4585 (aux_sym_3472 σ ⁻¹' S) := by
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨(h_step_25190 rfl).symm ▸ aux_sym_8921, by norm_num⟩
    · exact Or.inr (aux_decl_291 hσ (by omega) hκ hS)
  rcases hst (aux_sym_3472 σ ⁻¹' S) ⟨κ / r, c, div_pos hκ hr, hc, aux_sym_6858 hσ hr hsr hS⟩ hpre with
    ⟨κ', c', hκ', hc', aux_sym_2720⟩ | h | ⟨h1, h2⟩
  · exact Or.inr ⟨κ', c', hκ', hc', (hT σ f _ h0).2.2.2.2.2.2 h_step_1037 aux_sym_2720,
      (hT σ f _ h0).2.2.2.2.2.2 h_step_1037 ((hL (σ f)).2.2 0).1⟩
  · exact Or.inl ((hT σ f S h0).2.2.2.2.2.1 h)
  · exfalso
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 ⟨(h_step_25190 rfl).symm ▸ aux_sym_8921, by norm_num⟩
    · have := h_step_49023.resolve_left hn1
      omega

end MvpolyAlgHomNs3

open MvpolyAlgHomNs3 in
theorem aux_sym_563 : auxDef_4438 := by
  intro hL hT hC f n μ a S hf hn h_step_18288 aux_sym_8921 h_step_49023 h_step_22743
  obtain ⟨κ, c, hκ, hc, hS⟩ := h_step_18288
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.pos
  have hs : (1 / (a.den : ℚ)) ≠ 0 := by positivity
  obtain ⟨σ₁, h_step_13932, h_step_41114, h_step_49698, h_step_24199, h_step_53512⟩ := hC f n μ a (1 / a.den) hf hn hs
  obtain ⟨σ₂, h_step_49230, h_step_22663, h_step_27278, h_step_28006, h_step_53531⟩ := hC f n μ a (-(1 / a.den)) hf hn (neg_ne_zero.2 hs)
  have hr : (0 : ℝ) < |((1 / (a.den : ℚ) : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  rcases aux_sym_389 hL hT h_step_13932 hn hr rfl hκ hc hS (aux_sym_3562 h_step_13932 1 (by push_cast; field_simp))
      aux_sym_8921 h_step_49023 h_step_24199 h_step_53512 (h_step_22743 _ h_step_41114 h_step_49698) with h | ⟨κ₁, c₁, hκ₁, hc₁, h₁, hl⟩
  · exact Or.inr h
  rcases aux_sym_389 hL hT h_step_49230 hn hr (by rw [Rat.cast_neg, abs_neg]) hκ hc hS
      (aux_sym_3562 h_step_49230 (-1) (by push_cast; field_simp)) aux_sym_8921 h_step_49023 h_step_28006 h_step_53531
      (h_step_22743 _ h_step_22663 h_step_27278) with h | ⟨κ₂, c₂, hκ₂, -, h₂, -⟩
  · exact Or.inr h
  refine Or.inl
    ⟨min κ₁ κ₂ * |((1 / (a.den : ℚ) : ℚ) : ℝ)|, max c₁ c₂, ?_, lt_max_of_lt_left hc₁, ?_⟩
  · exact mul_pos (lt_min hκ₁ hκ₂) hr
  · exact (hL f).1 _ _ (aux_lem_18127 h_step_13932 h_step_49230 hs hc₁.le)
      ((hL f).2.1 _ _ ((hL f).2.1 _ _ h₁ h₂) hl)
end aux_sym_5167.AuxNs288.AuxNs4518
