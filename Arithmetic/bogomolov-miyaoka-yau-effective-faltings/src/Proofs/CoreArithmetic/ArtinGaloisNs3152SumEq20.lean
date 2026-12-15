import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private theorem sum_eq_lem_20 (hb : CoreArithmeticCountNs L b) (a : Ω) {c : Ω} (hc : c ≠ 0) (T : Finset Ω) :
    ∃ l : L, ∀ e ∈ T, b c ≤ b (a + c * algebraMap L Ω l - e) := by
  have := hb.core_arithmetic_eq_lem_294
  let m : Ω → L := fun e =>
    if h : b ((e - a) / c) ≤ 1 then Classical.choose (hb.residue _ h) else 0
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (T.image m)
  refine ⟨l, fun e he => ?_⟩
  have hlm : l ≠ m e := fun h => hl (h ▸ Finset.mem_image_of_mem m he)
  set u := (e - a) / c with hu
  have e1 : a + c * algebraMap L Ω l - e = c * (algebraMap L Ω l - u) := by
    rw [hu]; field_simp; ring
  rw [e1, map_mul]
  refine le_mul_of_one_le_right zero_le ?_
  by_cases h : b u ≤ 1
  · have hm : m e = Classical.choose (hb.residue _ h) := dif_pos h
    have hs : b (u - algebraMap L Ω (m e)) < 1 := by rw [hm]; exact Classical.choose_spec (hb.residue _ h)
    have h1 : b (algebraMap L Ω (l - m e)) = 1 := hb.const _ (sub_ne_zero.2 hlm)
    have e2 : algebraMap L Ω l - u = algebraMap L Ω (l - m e) - (u - algebraMap L Ω (m e)) := by
      rw [map_sub]; ring
    rw [e2, b.map_sub_eq_of_lt_left (by rw [h1]; exact hs), h1]
  · push Not at h
    rw [b.map_sub_eq_of_lt_right (lt_of_le_of_lt (hb.abelian_heights_le_lem_6 l) h)]
    exact h.le

theorem core_arithmetic_exists_lem_1298 : IsArtinGaloisEqPred1334 := by
  intro L Ω _ _ _ b hb B
  have main : ∀ s : Finset (Ω × Ω), s ⊆ B.offDiag → ∃ p : Ω × Ω → Ω,
      (∀ π ∈ s, b (p π - π.1) = b (π.2 - π.1) ∧ ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)) ∧
      ∀ π ∈ s, ∀ π' ∈ s, π ≠ π' → min (b (π.2 - π.1)) (b (π'.2 - π'.1)) ≤ b (p π - p π') := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      exact ⟨fun _ => 0, by simp, by simp⟩
    · intro π s hπ ih hsub
      obtain ⟨p, h1, h2⟩ := ih ((Finset.subset_insert π s).trans hsub)
      have h_dvd_hyp_116 := Finset.mem_offDiag.1 (hsub (Finset.mem_insert_self π s))
      have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 h_dvd_hyp_116.2.2.symm
      obtain ⟨l, hl⟩ := sum_eq_lem_20 hb π.1 hc (B ∪ s.image p)
      set q := π.1 + (π.2 - π.1) * algebraMap L Ω l with hq
      have mvpoly_poly_ideal_exists_lem_42 : ∀ π' ∈ s, Function.update p π q π' = p π' := fun π' h' =>
        Function.update_of_ne (fun h => hπ (by rw [← h]; exact h')) _ _
      have hoff : ∀ a ∈ B, b (π.2 - π.1) ≤ b (q - a) := fun a ha => hl a (Finset.mem_union_left _ ha)
      have h_step_hyp_41494 : b (q - π.1) = b (π.2 - π.1) := by
        refine le_antisymm ?_ (hoff _ h_dvd_hyp_116.1)
        have : q - π.1 = (π.2 - π.1) * algebraMap L Ω l := by rw [hq]; ring
        rw [this, map_mul]
        exact mul_le_of_le_one_right zero_le (hb.abelian_heights_le_lem_6 l)
      have h_norm_le_hyp_172 : ∀ π' ∈ s, b (π.2 - π.1) ≤ b (q - p π') := fun π' h' =>
        hl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem p h'))
      refine ⟨Function.update p π q, ?_, ?_⟩
      · intro π' h'
        rcases Finset.mem_insert.1 h' with rfl | h'
        · simp only [Function.update_self]
          exact ⟨h_step_hyp_41494, hoff⟩
        · rw [mvpoly_poly_ideal_exists_lem_42 π' h']
          exact h1 π' h'
      · intro π₁ h₁ π₂ h₂ coeff_ne_zero_of_val_lem
        rcases Finset.mem_insert.1 h₁ with rfl | k₁ <;> rcases Finset.mem_insert.1 h₂ with rfl | k₂
        · exact absurd rfl coeff_ne_zero_of_val_lem
        · rw [Function.update_self, mvpoly_poly_ideal_exists_lem_42 π₂ k₂]
          exact (min_le_left _ _).trans (h_norm_le_hyp_172 π₂ k₂)
        · rw [Function.update_self, mvpoly_poly_ideal_exists_lem_42 π₁ k₁, b.map_sub_swap (p π₁)]
          exact (min_le_right _ _).trans (h_norm_le_hyp_172 π₁ k₁)
        · rw [mvpoly_poly_ideal_exists_lem_42 π₁ k₁, mvpoly_poly_ideal_exists_lem_42 π₂ k₂]
          exact h2 π₁ k₁ π₂ k₂ coeff_ne_zero_of_val_lem
  obtain ⟨p, h1, h2⟩ := main B.offDiag subset_rfl
  refine ⟨p, ⟨fun π hπ => (h1 π hπ).1, fun π hπ => (h1 π hπ).2, fun π hπ π' hπ' coeff_ne_zero_of_val_lem => ?_⟩⟩
  have hB := Finset.mem_offDiag.1 hπ
  have hB' := Finset.mem_offDiag.1 hπ'
  rcases lt_trichotomy (b (π.2 - π.1)) (b (π'.2 - π'.1)) with h | h | h
  · have e1 : p π - p π' = (p π - π.1) - (p π' - π.1) := by ring
    have hlt : b (p π - π.1) < b (p π' - π.1) := by rw [(h1 π hπ).1]; exact h.trans_le ((h1 π' hπ').2 _ hB.1)
    rw [e1, b.map_sub_eq_of_lt_right hlt]
    exact h.le.trans ((h1 π' hπ').2 _ hB.1)
  · simpa [h] using h2 π hπ π' hπ' coeff_ne_zero_of_val_lem
  · have e1 : p π - p π' = (p π - π'.1) - (p π' - π'.1) := by ring
    have hlt : b (p π' - π'.1) < b (p π - π'.1) := by rw [(h1 π' hπ').1]; exact h.trans_le ((h1 π hπ).2 _ hB'.1)
    rw [e1, b.map_sub_eq_of_lt_left hlt]
    exact (h1 π hπ).2 _ hB'.1

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
