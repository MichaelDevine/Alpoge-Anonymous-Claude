module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial
public import Proofs.PolynomialRings.BinaryValuesPolynomialRingsEqPart5

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial

namespace PolynomialRingsNs2166

theorem polynomial_rings_prop_lem_662 {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hS' : IsIdealLinIndepPrimeExistsPred f S') :
    IsIdealLinIndepPrimeExistsPred f S := by
  obtain ⟨c, hc, hc'⟩ := hS'
  exact ⟨c, hc, fun z hz => hc' z (h hz)⟩

theorem polynomial_rings_prop_lem_910 {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (hS : IsIdealLinIndepPrimeExistsPred f S) (hS' : IsIdealLinIndepPrimeExistsPred f S') :
    IsIdealLinIndepPrimeExistsPred f (S ∪ S') := by
  obtain ⟨c, hc, h⟩ := hS
  obtain ⟨c', hc', h'⟩ := hS'
  refine ⟨min c c', lt_min hc hc', fun z hz m hm => ?_⟩
  have hmono : 0 ≤ |z.1| ^ m 0 * |z.2| ^ m 1 := by positivity
  rcases hz with hz | hz
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmono).trans (h z hz m hm)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmono).trans (h' z hz m hm)

end PolynomialRingsNs2166

open PolynomialRingsNs2166 in
theorem polynomial_rings_eq_lem_3826 : IsPolynomialRingsEqPred1494 := by
  intro h_step_hyp_58044 f lam μ htop val_fld_4140
  obtain ⟨m₀, hm₀, hw₀, ht₀, artin_galois_exists_of_submodule_matrix_lem⟩ := supp_exists_lem_12 htop
  have h_mem_hyp_2526 : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀ := by
    intro m hm
    rw [hw₀]
    exact htop.1 m hm
  by_cases h_mem_hyp_3830 : ∃ m ∈ f.support, m 0 < m₀ 0 ∧ m₀ 1 < m 1
  · right
    obtain ⟨m₁, h_step_hyp_45962, hmax⟩ := Finset.exists_max_image
      (f.support.filter fun m => m 0 < m₀ 0 ∧ m₀ 1 < m 1)
      (fun m => ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0))
      (by
        obtain ⟨m, hm, h⟩ := h_mem_hyp_3830
        exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    obtain ⟨hm₁, h_le_hyp_8158, h_eq_hyp_858⟩ := Finset.mem_filter.1 h_step_hyp_45962
    set h_step_hyp_60558 : ℚ := ((m₁ 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m₁ 0) with h_step_hyp_35036
    have hd : (0 : ℚ) < (m₀ 0 : ℚ) - m₁ 0 := sub_pos.2 (by exact_mod_cast h_le_hyp_8158)
    have hn : (0 : ℚ) < (m₁ 1 : ℚ) - m₀ 1 := sub_pos.2 (by exact_mod_cast h_eq_hyp_858)
    have hpos : 0 < h_step_hyp_60558 := div_pos hn hd
    have h_step_hyp_38006 : h_step_hyp_60558 * ((m₀ 0 : ℚ) - m₁ 0) = (m₁ 1 : ℚ) - m₀ 1 := div_mul_cancel₀ _ hd.ne'
    have hlt : h_step_hyp_60558 < lam := by
      have hw1 : wt lam m₁ < wt lam m₀ := by
        refine lt_of_le_of_ne (h_mem_hyp_2526 m₁ hm₁) fun h => ?_
        have := artin_galois_exists_of_submodule_matrix_lem m₁ hm₁ (h.trans hw₀)
        omega
      simp only [wt] at hw1
      rw [h_step_hyp_35036, div_lt_iff₀ hd]
      linarith
    have hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_step_hyp_60558 * (m₀ 0 - m 0) := by
      intro m hm h0
      have hd' : (0 : ℚ) < (m₀ 0 : ℚ) - m 0 := sub_pos.2 (by exact_mod_cast h0)
      by_cases h1 : m₀ 1 < m 1
      · have hle : ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0) ≤ h_step_hyp_60558 :=
          hmax m (Finset.mem_filter.2 ⟨hm, h0, h1⟩)
        rw [div_le_iff₀ hd'] at hle
        linarith
      · push Not at h1
        have h_eq_hyp_8490 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h1
        linarith [mul_pos hpos hd']
    have hright : ∀ m ∈ f.support, m₀ 0 < m 0 → wt h_step_hyp_60558 m < wt h_step_hyp_60558 m₀ := by
      intro m hm h0
      have hw := h_mem_hyp_2526 m hm
      simp only [wt] at hw ⊢
      have hd' : (0 : ℚ) < (m 0 : ℚ) - m₀ 0 := sub_pos.2 (by exact_mod_cast h0)
      linarith [mul_pos (sub_pos.2 hlt) hd']
    have h_step_hyp_33382 : CoreArithmeticNs54 f h_step_hyp_60558 (wt h_step_hyp_60558 m₀) := by
      refine ⟨fun m hm => ?_, m₀, hm₀, rfl⟩
      rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
      · have := hleft m hm h
        simp only [wt]
        linarith
      · have hw := h_mem_hyp_2526 m hm
        simp only [wt] at hw ⊢
        rw [h] at hw ⊢
        linarith
      · exact (hright m hm h).le
    have hw₁ : wt h_step_hyp_60558 m₁ = wt h_step_hyp_60558 m₀ := by
      simp only [wt]
      linarith
    refine ⟨h_step_hyp_60558, wt h_step_hyp_60558 m₀, hpos, hlt, h_step_hyp_33382, ?_, ?_, ?_⟩
    · rw [← ht₀]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_contra coeff_ne_zero_of_val_lem
        obtain ⟨m, hm, hw, h0⟩ := supp_exists_of_coeff_lem_2 coeff_ne_zero_of_val_lem
        have := hright m hm (by omega)
        linarith
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_eq_of_supp_lem_2 hm₀ rfl]
        exact mem_support_iff.1 hm₀
    · rw [← ht₀]
      calc _ ≤ m₁ 0 := by
            apply Polynomial.natTrailingDegree_le_of_ne_zero
            rw [coeff_eq_of_supp_lem_2 hm₁ hw₁]
            exact mem_support_iff.1 hm₁
        _ < m₀ 0 := h_le_hyp_8158
    · obtain ⟨κ, C, hκ, hC, hdom⟩ := polynomial_rings_le_of_supp_lem_4 hm₀ h_mem_hyp_2526 hleft
      refine ⟨κ, hκ, fun κ' hκ' => ?_⟩
      obtain ⟨c₀, hc₀, hD⟩ := h_step_hyp_58044 f h_step_hyp_60558 (wt h_step_hyp_60558 m₀) κ' C h_step_hyp_33382 hpos hκ'
      refine ⟨max C c₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      refine polynomial_rings_prop_lem_662 ?_ (polynomial_rings_prop_lem_910 (hdom C (max C c₀) le_rfl (le_max_left _ _)) hD)
      intro z hz
      simp only [MatrixLinearNs2836, IsMatrixLinearExistsPred354, IsMatrixLinearExistsPred266, zmod_eq_of_measurable_lem_2, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨matrix_linear_eq_lem_13028, h_step_hyp_61178, deriv_card_coeff_prop_lem⟩, hnot⟩ := hz
      have h_lt_hyp_1448 : c₀ < (z.2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) deriv_card_coeff_prop_lem
      by_cases hA : C * (z.2 : ℝ) ^ (h_step_hyp_60558 : ℝ) ≤ z.1
      · exact Or.inl ⟨matrix_linear_eq_lem_13028, h_step_hyp_61178, deriv_card_coeff_prop_lem, hA⟩
      · refine Or.inr ⟨⟨matrix_linear_eq_lem_13028, (not_le.1 hA).le, h_lt_hyp_1448⟩, ?_⟩
        rintro (⟨-, h2, -⟩ | ⟨a, ha, hm, h1, -⟩)
        · exact hnot (Or.inl ⟨matrix_linear_eq_lem_13028, h2, deriv_card_coeff_prop_lem⟩)
        · exact hnot (Or.inr ⟨a, ha, hm, h1, deriv_card_coeff_prop_lem⟩)
  · left
    push Not at h_mem_hyp_3830
    obtain ⟨κ, C, hκ, hC, hdom⟩ := polynomial_rings_le_of_supp_lem_4 (h_step_hyp_60558 := 0) hm₀ h_mem_hyp_2526 fun m hm h0 => by
      have h1 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h_mem_hyp_3830 m hm h0
      linarith
    refine ⟨(⌈C⌉₊ : ℚ), κ, C, hκ, by linarith, ?_⟩
    change IsIdealLinIndepPrimeExistsPred f (MatrixLinearNs2836 lam κ C ∩ {z | ((⌈C⌉₊ : ℕ) : ℚ) < z.1})
    refine polynomial_rings_prop_lem_662 ?_ (hdom ((⌈C⌉₊ : ℕ) : ℚ) C ?_ le_rfl)
    · intro z hz
      simp only [MatrixLinearNs2836, zmod_eq_of_measurable_lem_2, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨matrix_linear_eq_lem_13028, h_step_hyp_61178, deriv_card_coeff_prop_lem⟩, h_mem_hyp_1534⟩ := hz
      refine ⟨matrix_linear_eq_lem_13028, h_step_hyp_61178, deriv_card_coeff_prop_lem, ?_⟩
      have h_eq_hyp_7254 : (((⌈C⌉₊ : ℕ) : ℚ) : ℝ) < (z.1 : ℝ) := by exact_mod_cast h_mem_hyp_1534
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      exact h_eq_hyp_7254.le
    · simp only [Rat.cast_natCast]
      exact Nat.le_ceil C

end Arithmetic2.Deduction.BinaryValues
