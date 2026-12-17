module
public import Proofs.Weierstrass.WeierstrassPrime4

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma aux_iff_lem_1482 {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

private lemma aux_eq_lem_7887 {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

private lemma aux_lem_18464 {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

private lemma of_weierstrass_lem_4 (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    IsModelOfInternal (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

theorem aux_lem_4670 : auxDef_10352 := by
  intro h_step_13847 aux_sym_9179 hAdd W p _ hΔ aux_sym_2099 f hf
  obtain ⟨C, κ, hu, hκ⟩ := aux_sym_9179 W p hΔ aux_sym_2099
  have h_step_49070 : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have h_step_3357 : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_step_39729 := h_step_13847 p _ hE _ κ (of_weierstrass_lem_4 W C) hκ
  rw [← hf] at h_step_39729
  have h_step_49276 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [h_step_49070, aux_iff_lem_1482]
  have h_step_30201 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [h_step_3357, aux_iff_lem_1482]
  by_cases hI : ∃ n, κ = .ctor_4 n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have aux_sym_6589 := aux_eq_lem_7887 h₁ h₂
    simp only [KodairaSymbolInternal.auxDef_7558] at h_step_39729
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h_step_3224 : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using h_step_49276.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h h_step_3224, fun h ↦ absurd h h_step_3224⟩
    · have h_step_3224 : (p : ℤ) ∣ W.Δ := h_step_49276.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (h_step_30201.2 h)
      exact ⟨fun h ↦ absurd h_step_3224 h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have h_step_22612 : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [h_step_49070]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ h_step_22612 hκ hI
    have h_step_3224 : (p : ℤ) ∣ W.Δ := h_step_49276.1 (aux_lem_18464 h_step_22612 (by omega))
    exact ⟨fun h ↦ absurd h_step_3224 h, fun _ h ↦ absurd (h_step_30201.1 hc) h, fun _ _ ↦ by omega⟩

end AuxNs3019
