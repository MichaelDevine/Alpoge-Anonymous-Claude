module
public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

namespace AuxNs3019.AuxNs4487

open Module

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}

private theorem lin_indep_lem_60 {θ : K} (hθ : θ ≠ 0) (h_step_13126 : σ θ = -θ) :
    LinearIndependent ℚ ![1, θ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h₁ : (s : K) + t * θ = 0 := by simpa [Rat.smul_def] using h
  have h₂ : (s : K) + t * σ θ = 0 := by simpa using congrArg σ h₁
  rw [h_step_13126] at h₂
  have hs : (s : K) = 0 := by linear_combination (h₁ + h₂) / 2
  have ht : (t : K) * θ = 0 := by linear_combination (h₁ - h₂) / 2
  exact ⟨by exact_mod_cast hs, by exact_mod_cast (mul_eq_zero.1 ht).resolve_right hθ⟩

private theorem aux_eq_lem_3310 (h_step_26281 : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x → ∃ q : ℚ, x = q) {θ : K} (hθ : θ ≠ 0) (h_step_13126 : σ θ = -θ) (y : K) :
    ∃ a b : ℚ, (a : K) + b * θ = y := by
  obtain ⟨a, ha⟩ := hfix ((y + σ y) / 2) (by
    rw [map_div₀, map_add, h_step_26281, map_ofNat, add_comm])
  obtain ⟨b, hb⟩ := hfix ((y - σ y) / (2 * θ)) (by
    rw [map_div₀, map_sub, map_mul, h_step_26281, h_step_13126, map_ofNat, mul_neg, div_neg, ← neg_div, neg_sub])
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  field_simp
  ring

theorem aux_lem_2218 : numberFieldFinrankAlgHomDef_15 := by
  intro K _ _ σ h_step_26281 hfix ⟨x, hx⟩
  have hθ : x - σ x ≠ 0 := sub_ne_zero.2 hx.symm
  have h_step_13126 : σ (x - σ x) = -(x - σ x) := by rw [map_sub, h_step_26281, neg_sub]
  have aux_sym_2720 : ⊤ ≤ Submodule.span ℚ (Set.range ![1, x - σ x]) := by
    rintro y -
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    obtain ⟨a, b, h⟩ := aux_eq_lem_3310 h_step_26281 hfix hθ h_step_13126 y
    exact ⟨a, b, by simpa [Rat.smul_def] using h⟩
  simpa using finrank_eq_card_basis (Basis.mk (lin_indep_lem_60 hθ h_step_13126) aux_sym_2720)

end AuxNs3019.AuxNs4487
