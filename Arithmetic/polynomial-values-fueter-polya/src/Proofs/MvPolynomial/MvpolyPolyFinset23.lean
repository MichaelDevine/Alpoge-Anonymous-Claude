module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51
public import Proofs.MvPolynomial.MvpolyPolyFinsetEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial

namespace AuxNs6442

theorem aux_lem_10855 {f : aux_sym_3199} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hS' : auxDef_248 f S') :
    auxDef_248 f S := by
  obtain ⟨c, hc, hc'⟩ := hS'
  exact ⟨c, hc, fun z hz => hc' z (h hz)⟩

theorem aux_lem_14358 {f : aux_sym_3199} {S S' : Set (ℚ × ℚ)} (hS : auxDef_248 f S) (hS' : auxDef_248 f S') :
    auxDef_248 f (S ∪ S') := by
  obtain ⟨c, hc, h⟩ := hS
  obtain ⟨c', hc', h'⟩ := hS'
  refine ⟨min c c', lt_min hc hc', fun z hz m hm => ?_⟩
  have hmono : 0 ≤ |z.1| ^ m 0 * |z.2| ^ m 1 := by positivity
  rcases hz with hz | hz
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmono).trans (h z hz m hm)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmono).trans (h' z hz m hm)

end AuxNs6442

open AuxNs6442 in
theorem aux_sym_5856 : auxDef_12581 := by
  intro h_step_51352 f lam μ htop aux_sym_6910
  obtain ⟨m₀, hm₀, hw₀, ht₀, aux_sym_2099⟩ := aux_le_lem_2586 htop
  have h_step_32622 : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀ := by
    intro m hm
    rw [hw₀]
    exact htop.1 m hm
  by_cases h_step_49023 : ∃ m ∈ f.support, m 0 < m₀ 0 ∧ m₀ 1 < m 1
  · right
    obtain ⟨m₁, h_step_40573, hmax⟩ := Finset.exists_max_image
      (f.support.filter fun m => m 0 < m₀ 0 ∧ m₀ 1 < m 1)
      (fun m => ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0))
      (by
        obtain ⟨m, hm, h⟩ := h_step_49023
        exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    obtain ⟨hm₁, h_step_29281, h_step_5111⟩ := Finset.mem_filter.1 h_step_40573
    set h_step_53604 : ℚ := ((m₁ 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m₁ 0) with h_step_30889
    have hd : (0 : ℚ) < (m₀ 0 : ℚ) - m₁ 0 := sub_pos.2 (by exact_mod_cast h_step_29281)
    have hn : (0 : ℚ) < (m₁ 1 : ℚ) - m₀ 1 := sub_pos.2 (by exact_mod_cast h_step_5111)
    have hpos : 0 < h_step_53604 := div_pos hn hd
    have h_step_33557 : h_step_53604 * ((m₀ 0 : ℚ) - m₁ 0) = (m₁ 1 : ℚ) - m₀ 1 := div_mul_cancel₀ _ hd.ne'
    have hlt : h_step_53604 < lam := by
      have hw1 : wt lam m₁ < wt lam m₀ := by
        refine lt_of_le_of_ne (h_step_32622 m₁ hm₁) fun h => ?_
        have := aux_sym_2099 m₁ hm₁ (h.trans hw₀)
        omega
      simp only [wt] at hw1
      rw [h_step_30889, div_lt_iff₀ hd]
      linarith
    have hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_step_53604 * (m₀ 0 - m 0) := by
      intro m hm h0
      have hd' : (0 : ℚ) < (m₀ 0 : ℚ) - m 0 := sub_pos.2 (by exact_mod_cast h0)
      by_cases h1 : m₀ 1 < m 1
      · have hle : ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0) ≤ h_step_53604 :=
          hmax m (Finset.mem_filter.2 ⟨hm, h0, h1⟩)
        rw [div_le_iff₀ hd'] at hle
        linarith
      · push Not at h1
        have h_step_48525 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h1
        linarith [mul_pos hpos hd']
    have hright : ∀ m ∈ f.support, m₀ 0 < m 0 → wt h_step_53604 m < wt h_step_53604 m₀ := by
      intro m hm h0
      have hw := h_step_32622 m hm
      simp only [wt] at hw ⊢
      have hd' : (0 : ℚ) < (m 0 : ℚ) - m₀ 0 := sub_pos.2 (by exact_mod_cast h0)
      linarith [mul_pos (sub_pos.2 hlt) hd']
    have h_step_29396 : AuxNs103 f h_step_53604 (wt h_step_53604 m₀) := by
      refine ⟨fun m hm => ?_, m₀, hm₀, rfl⟩
      rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
      · have := hleft m hm h
        simp only [wt]
        linarith
      · have hw := h_step_32622 m hm
        simp only [wt] at hw ⊢
        rw [h] at hw ⊢
        linarith
      · exact (hright m hm h).le
    have hw₁ : wt h_step_53604 m₁ = wt h_step_53604 m₀ := by
      simp only [wt]
      linarith
    refine ⟨h_step_53604, wt h_step_53604 m₀, hpos, hlt, h_step_29396, ?_, ?_, ?_⟩
    · rw [← ht₀]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_contra aux_sym_8036
        obtain ⟨m, hm, hw, h0⟩ := eq_of_coeff_lem_4 aux_sym_8036
        have := hright m hm (by omega)
        linarith
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_eq_lem_152 hm₀ rfl]
        exact mem_support_iff.1 hm₀
    · rw [← ht₀]
      calc _ ≤ m₁ 0 := by
            apply Polynomial.natTrailingDegree_le_of_ne_zero
            rw [coeff_eq_lem_152 hm₁ hw₁]
            exact mem_support_iff.1 hm₁
        _ < m₀ 0 := h_step_29281
    · obtain ⟨κ, C, hκ, hC, hdom⟩ := aux_le_lem_5510 hm₀ h_step_32622 hleft
      refine ⟨κ, hκ, fun κ' hκ' => ?_⟩
      obtain ⟨c₀, hc₀, hD⟩ := h_step_51352 f h_step_53604 (wt h_step_53604 m₀) κ' C h_step_29396 hpos hκ'
      refine ⟨max C c₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      refine aux_lem_10855 ?_ (aux_lem_14358 (hdom C (max C c₀) le_rfl (le_max_left _ _)) hD)
      intro z hz
      simp only [AuxNs6656, auxDef_8276, auxDef_6577, aux_sym_2265, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨aux_sym_10234, h_step_54131, aux_sym_1439⟩, hnot⟩ := hz
      have h_step_35228 : c₀ < (z.2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) aux_sym_1439
      by_cases hA : C * (z.2 : ℝ) ^ (h_step_53604 : ℝ) ≤ z.1
      · exact Or.inl ⟨aux_sym_10234, h_step_54131, aux_sym_1439, hA⟩
      · refine Or.inr ⟨⟨aux_sym_10234, (not_le.1 hA).le, h_step_35228⟩, ?_⟩
        rintro (⟨-, h2, -⟩ | ⟨a, ha, hm, h1, -⟩)
        · exact hnot (Or.inl ⟨aux_sym_10234, h2, aux_sym_1439⟩)
        · exact hnot (Or.inr ⟨a, ha, hm, h1, aux_sym_1439⟩)
  · left
    push Not at h_step_49023
    obtain ⟨κ, C, hκ, hC, hdom⟩ := aux_le_lem_5510 (h_step_53604 := 0) hm₀ h_step_32622 fun m hm h0 => by
      have h1 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h_step_49023 m hm h0
      linarith
    refine ⟨(⌈C⌉₊ : ℚ), κ, C, hκ, by linarith, ?_⟩
    change auxDef_248 f (AuxNs6656 lam κ C ∩ {z | ((⌈C⌉₊ : ℕ) : ℚ) < z.1})
    refine aux_lem_10855 ?_ (hdom ((⌈C⌉₊ : ℕ) : ℚ) C ?_ le_rfl)
    · intro z hz
      simp only [AuxNs6656, aux_sym_2265, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨aux_sym_10234, h_step_54131, aux_sym_1439⟩, h_step_19002⟩ := hz
      refine ⟨aux_sym_10234, h_step_54131, aux_sym_1439, ?_⟩
      have h_step_41588 : (((⌈C⌉₊ : ℕ) : ℚ) : ℝ) < (z.1 : ℝ) := by exact_mod_cast h_step_19002
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      exact h_step_41588.le
    · simp only [Rat.cast_natCast]
      exact Nat.le_ceil C

end aux_sym_5167.AuxNs288.AuxNs4518
