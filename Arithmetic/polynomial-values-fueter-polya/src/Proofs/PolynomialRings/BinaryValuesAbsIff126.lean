module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial

namespace PolynomialRingsNs342

theorem abs_iff_lem_126 (x : ℝ) (n : ℕ) : x ^ (((n : ℚ)) : ℝ) = x ^ n := by
  rw [Rat.cast_natCast, Real.rpow_natCast]

variable {σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial} {n : ℕ} {a s : ℚ}

theorem abs_iff_lem_150 (hσ : ∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (κ c : ℝ) (w : ℚ × ℚ) :
    CombinatoricsGraphNs350 σ w ∈ IsMatrixLinearExistsPred266 n a κ c ↔ |(s : ℝ)| * |(w.1 : ℝ)| ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq, hσ, abs_iff_lem_126]
  push_cast
  rw [add_sub_cancel_right, abs_mul]

theorem polynomial_rings_iff_lem_242 (κ c : ℝ) (w : ℚ × ℚ) :
    w ∈ MatrixLinearNs2836 n κ c ↔ 0 < w.1 ∧ (w.1 : ℝ) ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [MatrixLinearNs2836, Set.mem_ofPred_eq, abs_iff_lem_126]

theorem witt_subspace_eq_lem_3582 (hσ : ∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) :
    CombinatoricsGraphNs350 σ 0 = 0 := by
  rw [hσ]
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 hn)]

theorem polynomial_rings_eq_lem_6146 (hσ : ∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) (z : ℚ × ℚ) :
    CombinatoricsGraphNs350 σ ((z.1 - a * z.2 ^ n) / s, z.2) = z := by
  rw [hσ]
  ext
  · simp only
    field_simp
    ring
  · rfl

theorem polynomial_rings_eq_lem_2248 (hσ : ∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (e : ℤ)
    (hs : s * (e * a.den) = 1) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, CombinatoricsGraphNs350 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(e * (a.den * z.1 - a.num * z.2 ^ n), z.2), ?_⟩
  rw [hσ]
  ext
  · simp only
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination ((z.1 : ℚ) - a * (z.2 : ℚ) ^ n) * hs
  · rfl

theorem polynomial_rings_subset_of_abs_lem (hσ : ∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) {r κ c : ℝ} (hr : 0 < r)
    (hs : |(s : ℝ)| = r) {S : Set (ℚ × ℚ)} (hS : IsMatrixLinearExistsPred266 n a κ c ⊆ S) :
    MatrixLinearNs2836 n (κ / r) c ⊆ CombinatoricsGraphNs350 σ ⁻¹' S := by
  intro w hw
  rw [polynomial_rings_iff_lem_242] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  refine hS ((abs_iff_lem_150 hσ κ c w).2 ⟨?_, h2⟩)
  have h_deriv_hyp_28 : (0 : ℝ) < w.1 := by exact_mod_cast h0
  rw [hs, abs_of_pos h_deriv_hyp_28]
  calc r * (w.1 : ℝ) ≤ r * (κ / r * (w.2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = κ * (w.2 : ℝ) ^ n := by field_simp

theorem artinGaloisDef_42 (hσ : ∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 2 ≤ n) {κ c : ℝ}
    (hκ : 0 < κ)
    {S : Set (ℚ × ℚ)} (hS : IsMatrixLinearExistsPred266 n a κ c ⊆ S) : ArtinGaloisNs1314 (CombinatoricsGraphNs350 σ ⁻¹' S) := by
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max c 1) (|(s : ℝ)| * |(A : ℝ)| / κ))
  refine ⟨N, fun z hz hcz => hS ((abs_iff_lem_150 hσ κ c z).2 ⟨?_, ?_⟩)⟩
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

theorem abs_le_lem_1312 {σ₁ σ₂ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial} (h_step_hyp_15786 : ∀ z, CombinatoricsGraphNs350 σ₁ z = (s * z.1 + a * z.2 ^ n, z.2))
    (h_lt_hyp_2044 : ∀ z, CombinatoricsGraphNs350 σ₂ z = (-s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) {κ₁ κ₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    IsMatrixLinearExistsPred266 n a (min κ₁ κ₂ * |(s : ℝ)|) (max c₁ c₂) ⊆
      CombinatoricsGraphNs350 σ₁ '' MatrixLinearNs2836 n κ₁ c₁ ∪ CombinatoricsGraphNs350 σ₂ '' MatrixLinearNs2836 n κ₂ c₂ ∪ CombinatoricsGraphNs350 σ₁ '' {z | |z.1| ≤ 0} := by
  intro z hz
  have hs' : (0 : ℝ) < |(s : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  have key : ∀ (τ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (t : ℚ) (κ' c' : ℝ), |(t : ℝ)| = |(s : ℝ)| → min κ₁ κ₂ ≤ κ' →
      c' ≤ max c₁ c₂ →
      (∀ w, CombinatoricsGraphNs350 τ w = (t * w.1 + a * w.2 ^ n, w.2)) → 0 < (z.1 - a * z.2 ^ n) / t →
      ((z.1 - a * z.2 ^ n) / t, z.2) ∈ MatrixLinearNs2836 n κ' c' := by
    intro τ t κ' c' ht hκ' hc' hτ hpos
    have htne : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz' := hz
    rw [← polynomial_rings_eq_lem_6146 hτ htne z, abs_iff_lem_150 hτ, ht] at hz'
    obtain ⟨hb, hz2⟩ := hz'
    have h_log_hyp_204 : (0 : ℝ) < z.2 := lt_of_le_of_lt (le_max_of_le_left hc₁) hz2
    rw [polynomial_rings_iff_lem_242]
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
      (le_max_right _ _) h_lt_hyp_2044 ?_, polynomial_rings_eq_lem_6146 h_lt_hyp_2044 (neg_ne_zero.2 hs) z⟩)
    rw [div_neg]
    exact neg_pos.2 h
  · refine Or.inr ⟨_, ?_, polynomial_rings_eq_lem_6146 h_step_hyp_15786 hs z⟩
    simp only [Set.mem_ofPred_eq, h, abs_zero, le_refl]
  · exact Or.inl (Or.inl ⟨_, key σ₁ s κ₁ c₁ rfl (min_le_left _ _) (le_max_left _ _) h_step_hyp_15786 h,
      polynomial_rings_eq_lem_6146 h_step_hyp_15786 hs z⟩)

theorem fourCycleEndpoints (hL : IsAbsLePred84) (hT : IsMatrixLinearExistsPred6) {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} {κ c r : ℝ}
    (hσ : ∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) (hr : 0 < r)
    (hsr : |(s : ℝ)| = r) (hκ : 0 < κ) (hc : 0 < c) (hS : IsMatrixLinearExistsPred266 n a κ c ⊆ S)
    (h_eq_hyp_158 : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, CombinatoricsGraphNs350 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (IsPolyCoeffNatDegLePred6 : 3 ≤ f.totalDegree) (h_mem_hyp_3830 : n = 1 ∨ 2 ≤ f.degreeOf 0)
    (h_le_hyp_922 : (σ f).degreeOf 0 = f.degreeOf 0) (h_le_hyp_7034 : n = 1 → (σ f).totalDegree = f.totalDegree)
    (hst : IsDegTotDegLePred2 (σ f) n) :
    WittSubspaceNs904 f S ∨ ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ IsAbsEqZeroPred28 f (CombinatoricsGraphNs350 σ '' MatrixLinearNs2836 n κ' c') ∧
      IsAbsEqZeroPred28 f (CombinatoricsGraphNs350 σ '' {z | |z.1| ≤ 0}) := by
  have h0 := witt_subspace_eq_lem_3582 hσ hn
  have hpre : (3 ≤ (σ f).totalDegree ∧ ((n : ℚ)) ≤ 1) ∨ ArtinGaloisNs1314 (CombinatoricsGraphNs350 σ ⁻¹' S) := by
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨(h_le_hyp_7034 rfl).symm ▸ IsPolyCoeffNatDegLePred6, by norm_num⟩
    · exact Or.inr (artinGaloisDef_42 hσ (by omega) hκ hS)
  rcases hst (CombinatoricsGraphNs350 σ ⁻¹' S) ⟨κ / r, c, div_pos hκ hr, hc, polynomial_rings_subset_of_abs_lem hσ hr hsr hS⟩ hpre with
    ⟨κ', c', hκ', hc', mvpoly_poly_submodule_exists_lem_6⟩ | h | ⟨h1, h2⟩
  · exact Or.inr ⟨κ', c', hκ', hc', (hT σ f _ h0).2.2.2.2.2.2 h_eq_hyp_158 mvpoly_poly_submodule_exists_lem_6,
      (hT σ f _ h0).2.2.2.2.2.2 h_eq_hyp_158 ((hL (σ f)).2.2 0).1⟩
  · exact Or.inl ((hT σ f S h0).2.2.2.2.2.1 h)
  · exfalso
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 ⟨(h_le_hyp_7034 rfl).symm ▸ IsPolyCoeffNatDegLePred6, by norm_num⟩
    · have := h_mem_hyp_3830.resolve_left hn1
      omega

end PolynomialRingsNs342

open PolynomialRingsNs342 in
theorem polynomial_rings_eq_lem_214 : IsPolynomialRingsEqPred478 := by
  intro hL hT hC f n μ a S hf hn h_eq_hyp_3214 IsPolyCoeffNatDegLePred6 h_mem_hyp_3830 h_step_hyp_25732
  obtain ⟨κ, c, hκ, hc, hS⟩ := h_eq_hyp_3214
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.pos
  have hs : (1 / (a.den : ℚ)) ≠ 0 := by positivity
  obtain ⟨σ₁, h_step_hyp_15786, h_step_hyp_46542, h_step_hyp_56138, h_nat_deg_hyp_24, h_step_hyp_60466⟩ := hC f n μ a (1 / a.den) hf hn hs
  obtain ⟨σ₂, h_lt_hyp_2044, h_step_hyp_25642, h_step_hyp_30914, h_step_hyp_31756, h_step_hyp_60488⟩ := hC f n μ a (-(1 / a.den)) hf hn (neg_ne_zero.2 hs)
  have hr : (0 : ℝ) < |((1 / (a.den : ℚ) : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  rcases fourCycleEndpoints hL hT h_step_hyp_15786 hn hr rfl hκ hc hS (polynomial_rings_eq_lem_2248 h_step_hyp_15786 1 (by push_cast; field_simp))
      IsPolyCoeffNatDegLePred6 h_mem_hyp_3830 h_nat_deg_hyp_24 h_step_hyp_60466 (h_step_hyp_25732 _ h_step_hyp_46542 h_step_hyp_56138) with h | ⟨κ₁, c₁, hκ₁, hc₁, h₁, hl⟩
  · exact Or.inr h
  rcases fourCycleEndpoints hL hT h_lt_hyp_2044 hn hr (by rw [Rat.cast_neg, abs_neg]) hκ hc hS
      (polynomial_rings_eq_lem_2248 h_lt_hyp_2044 (-1) (by push_cast; field_simp)) IsPolyCoeffNatDegLePred6 h_mem_hyp_3830 h_step_hyp_31756 h_step_hyp_60488
      (h_step_hyp_25732 _ h_step_hyp_25642 h_step_hyp_30914) with h | ⟨κ₂, c₂, hκ₂, -, h₂, -⟩
  · exact Or.inr h
  refine Or.inl
    ⟨min κ₁ κ₂ * |((1 / (a.den : ℚ) : ℚ) : ℝ)|, max c₁ c₂, ?_, lt_max_of_lt_left hc₁, ?_⟩
  · exact mul_pos (lt_min hκ₁ hκ₂) hr
  · exact (hL f).1 _ _ (abs_le_lem_1312 h_step_hyp_15786 h_lt_hyp_2044 hs hc₁.le)
      ((hL f).2.1 _ _ ((hL f).2.1 _ _ h₁ h₂) hl)
end Arithmetic2.Deduction.BinaryValues
