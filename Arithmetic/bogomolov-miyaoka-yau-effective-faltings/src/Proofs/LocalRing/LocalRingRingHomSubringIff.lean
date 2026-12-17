import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5855

theorem aux_iff_lem_1960 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff (x⁻¹), map_inv₀]
  constructor
  · intro h
    refine ⟨?_, h.le, by rw [h, inv_one]⟩
    rintro rfl
    simp at h
  · rintro ⟨h0, h1, h2⟩
    have hpos : 0 < A.valuation x := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero]
      exact h0
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem aux_eq_lem_156 {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (g h : V) (hgh : g.1 * h.1 = 1) : ρ g * ρ h = 1 := by
  rw [← map_mul]
  have : g * h = 1 := Subtype.ext hgh
  rw [this, map_one]

theorem eq_of_ring_hom_lem_236 {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (aux_sym_5181 : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1) (g : V) (hg : ρ g ≠ 0) :
    ∃ h : g.1⁻¹ ∈ V, ρ ⟨g.1⁻¹, h⟩ = (ρ g)⁻¹ := by
  have h1 : V.valuation g.1 = 1 :=
    le_antisymm (V.valuation_le_one g) (not_lt.1 fun h => hg ((aux_sym_5181 g).2 h))
  obtain ⟨h0, -, hinv⟩ := (aux_iff_lem_1960 V g.1).1 h1
  refine ⟨hinv, ?_⟩
  exact eq_inv_of_mul_eq_one_right (aux_eq_lem_156 ρ g ⟨g.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0))

end AuxNs5855

theorem AuxNs5855 : ringHomDef_60 := by
  intro K L _ _ V ρ Q hρ
  have hm : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have aux_sym_5181 : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := by
    intro f
    rw [← V.valuation_lt_one_iff, ← hm, RingHom.mem_ker]
  refine ⟨aux_sym_5181, ?_⟩
  let S : Subring K := (Q.toSubring.comap ρ).map V.toSubring.subtype
  have h_step_5151 : ∀ x : K, x ∈ S ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨h, hq⟩
      exact ⟨⟨x, h⟩, hq, rfl⟩
  have key : ∀ g : V, g.1 ∈ S ∨ g.1⁻¹ ∈ S := by
    intro g
    by_cases hg : ρ g = 0
    · left
      exact (h_step_5151 g.1).2 ⟨g.2, by rw [hg]; exact Q.zero_mem⟩
    · obtain ⟨hinv, h_step_5657⟩ := AuxNs5855.eq_of_ring_hom_lem_236 ρ aux_sym_5181 g hg
      rcases Q.mem_or_inv_mem (ρ g) with hq | hq
      · left
        exact (h_step_5151 g.1).2 ⟨g.2, hq⟩
      · right
        exact (h_step_5151 _).2 ⟨hinv, by rw [h_step_5657]; exact hq⟩
  let W : ValuationSubring K := ValuationSubring.ofSubring S fun x => by
    rcases V.mem_or_inv_mem x with hx | hx
    · exact key ⟨x, hx⟩
    · rcases key ⟨x⁻¹, hx⟩ with h | h
      · exact Or.inr h
      · left
        simpa using h
  have h_step_29719 : ∀ x : K, x ∈ W ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := h_step_5151
  refine ⟨W, fun x hx => ((h_step_29719 x).1 hx).1, fun f => ⟨?_, ?_⟩⟩
  · rw [h_step_29719]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨f.2, h⟩⟩
  · rw [AuxNs5855.aux_iff_lem_1960, AuxNs5855.aux_iff_lem_1960, h_step_29719, h_step_29719]
    constructor
    · rintro ⟨h0, ⟨_, hq⟩, ⟨hinv, hq'⟩⟩
      have aux_sym_8200 := AuxNs5855.aux_eq_lem_156 ρ f ⟨f.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0)
      have aux_sym_8036 : ρ f ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_8200
      refine ⟨aux_sym_8036, hq, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right aux_sym_8200]
      exact hq'
    · rintro ⟨aux_sym_8036, hq, hq'⟩
      have h0 : f.1 ≠ 0 := by
        intro h
        apply aux_sym_8036
        have : f = 0 := Subtype.ext h
        rw [this, map_zero]
      obtain ⟨hinv, h_step_5657⟩ := AuxNs5855.eq_of_ring_hom_lem_236 ρ aux_sym_5181 f aux_sym_8036
      exact ⟨h0, ⟨f.2, hq⟩, ⟨hinv, by rw [h_step_5657]; exact hq'⟩⟩

end aux_sym_5167.AuxNs2369
