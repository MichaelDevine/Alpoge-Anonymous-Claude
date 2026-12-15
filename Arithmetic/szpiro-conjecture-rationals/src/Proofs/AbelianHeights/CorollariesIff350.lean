module
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma val_iff_lem_350 {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

private lemma val_eq_lem_234 {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

private lemma abelian_heights_dvd_of_val_lem {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

private lemma abelian_heights_prop_lem_60 (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    IsModelOf (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

theorem abelian_heights_eq_lem_430 : IsWittSubspaceEqPred1182 := by
  intro h_step_hyp_15684 formHeight hAdd W p _ hΔ artin_galois_exists_of_submodule_matrix_lem f hf
  obtain ⟨C, κ, hu, hκ⟩ := formHeight W p hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_55418 : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have h_ne_zero_hyp_108 : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_eq_hyp_6926 := h_step_hyp_15684 p _ hE _ κ (abelian_heights_prop_lem_60 W C) hκ
  rw [← hf] at h_eq_hyp_6926
  have h_mvpoly_poly_hyp_142 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [h_step_hyp_55418, val_iff_lem_350]
  have h_iff_hyp_52 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [h_ne_zero_hyp_108, val_iff_lem_350]
  by_cases hI : ∃ n, κ = .val_fld_2236 n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have core_arithmetic_eq_lem_15176 := val_eq_lem_234 h₁ h₂
    simp only [AbelianHeightsNs354.IsPrimeAbsPropPred4] at h_eq_hyp_6926
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h_not_hyp_16 : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using h_mvpoly_poly_hyp_142.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h h_not_hyp_16, fun h ↦ absurd h h_not_hyp_16⟩
    · have h_not_hyp_16 : (p : ℤ) ∣ W.Δ := h_mvpoly_poly_hyp_142.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (h_iff_hyp_52.2 h)
      exact ⟨fun h ↦ absurd h_not_hyp_16 h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have h_step_hyp_25576 : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [h_step_hyp_55418]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ h_step_hyp_25576 hκ hI
    have h_not_hyp_16 : (p : ℤ) ∣ W.Δ := h_mvpoly_poly_hyp_142.1 (abelian_heights_dvd_of_val_lem h_step_hyp_25576 (by omega))
    exact ⟨fun h ↦ absurd h_not_hyp_16 h, fun _ h ↦ absurd (h_iff_hyp_52.1 hc) h, fun _ _ ↦ by omega⟩

end Corollaries
