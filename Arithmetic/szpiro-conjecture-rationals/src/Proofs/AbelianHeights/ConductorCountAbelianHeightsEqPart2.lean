module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma abelian_heights_eq_lem_378 (A B : ℤ) : (abelianHeightsDef_798 A B).c₄ = -48 * A := by
  simp [abelianHeightsDef_798, c₄, b₂, b₄]
  ring

private lemma abelian_heights_eq_lem_2772 (A B : ℤ) : (abelianHeightsDef_798 A B).c₆ = -864 * B := by
  simp [abelianHeightsDef_798, c₆, b₂, b₄, b₆]
  ring

private lemma abelian_heights_eq_lem_3078 (A B : ℤ) : (abelianHeightsDef_798 A B).Δ = -16 * wittSubspaceDef_222 A B := by
  simp [abelianHeightsDef_798, wittSubspaceDef_222, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma norm_eq_lem_306 (hp : 5 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact .mul_right (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)))
    (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_three).2 (by omega)))

private lemma norm_le_lem_402 {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)

private lemma abelian_heights_dvd_of_norm_lem_2 {x : ℤ_[p]} {n : ℕ} (hx : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg,
    zpow_natCast, ← inv_pow]

private lemma abelian_heights_dvd_of_norm_lem {k : ℤ} {n : ℕ} (hk : ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ k := by
  rwa [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow]

private lemma abelian_heights_ne_zero_lem_10 {A B : ℤ} {W : WeierstrassCurve ℤ_[p]}
    (hW : IsModelOf W ((abelianHeightsDef_798 A B).baseChange ℚ_[p])) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (W.c₄ : ℚ_[p]) = u ^ 4 * (-48 * A) ∧
      (W.c₆ : ℚ_[p]) = u ^ 6 * (-864 * B) ∧ (W.Δ : ℚ_[p]) = u ^ 12 * (-16 * wittSubspaceDef_222 A B) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨_, (C.u⁻¹).ne_zero, ?_, ?_, ?_⟩
  · have h := congrArg c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, abelian_heights_eq_lem_378] at h
    simpa using h.symm
  · have h := congrArg c₆ hC
    rw [variableChange_c₆, baseChange, baseChange, map_c₆, map_c₆, abelian_heights_eq_lem_2772] at h
    simpa using h.symm
  · have h := congrArg Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, abelian_heights_eq_lem_3078] at h
    simpa using h.symm

private lemma val_eq_lem_362 (h_step_hyp_58250 : IsPrimeValNeZeroPred4) (hp : 5 ≤ p) {A B : ℤ}
    (h_step_hyp_26672 : IsWittSubspaceDvdPred2 p A B) (hD : wittSubspaceDef_222 A B ≠ 0) {W : WeierstrassCurve ℤ_[p]}
    {κ : AbelianHeightsNs354} (hW : IsModelOf W ((abelianHeightsDef_798 A B).baseChange ℚ_[p]))
    (hκ : IsAbsEqZeroPred26 W κ) : IsWittSubspaceLtPred6 p A B + κ.IsPrimeAbsPropPred4 = W.Δ.valuation + 1 := by
  obtain ⟨u, hu, hc₄, h_ne_zero_hyp_1800, hΔ⟩ := abelian_heights_ne_zero_lem_10 hW
  have h_step_hyp_52592 : W.Δ ≠ 0 := fun h ↦ by simp [h, hu, hD] at hΔ
  have h_norm_hyp_120 : ‖(48 : ℚ_[p])‖ = 1 := by simpa using norm_eq_lem_306 hp 4 1
  have h_norm_hyp_66 : ‖(864 : ℚ_[p])‖ = 1 := by simpa using norm_eq_lem_306 hp 5 3
  have h_norm_hyp_60 : ‖(16 : ℚ_[p])‖ = 1 := by simpa using norm_eq_lem_306 hp 4 0
  have h_norm_hyp_48 : ‖(W.c₄ : ℚ_[p])‖ = ‖u‖ ^ 4 * ‖(A : ℚ_[p])‖ := by simp [hc₄, h_norm_hyp_120]
  have h_norm_hyp_52 : ‖(W.c₆ : ℚ_[p])‖ = ‖u‖ ^ 6 * ‖(B : ℚ_[p])‖ := by simp [h_ne_zero_hyp_1800, h_norm_hyp_66]
  have h_le_hyp_13626 : ‖(W.Δ : ℚ_[p])‖ = ‖u‖ ^ 12 * ‖(wittSubspaceDef_222 A B : ℚ_[p])‖ := by simp [hΔ, h_norm_hyp_60]
  obtain ⟨-, h₀, h₁, h₂⟩ := h_step_hyp_58250 p hp W κ h_step_hyp_52592 hκ
  rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
  · have hu' := norm_le_lem_402 hlt
    refine absurd ⟨abelian_heights_dvd_of_norm_lem_2 ?_, abelian_heights_dvd_of_norm_lem_2 ?_⟩ (h_step_hyp_58250 p hp W κ h_step_hyp_52592 hκ).1
    · rw [h_norm_hyp_48]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one A)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 4)
    · rw [h_le_hyp_13626]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 12)
  · have h_mvpoly_poly_hyp_142 : (p : ℤ_[p]) ∣ W.Δ ↔ (p : ℤ) ∣ wittSubspaceDef_222 A B := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, h_le_hyp_13626, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h_iff_hyp_52 : (p : ℤ_[p]) ∣ W.c₄ ↔ (p : ℤ) ∣ A := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, h_norm_hyp_48, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h₅ : ¬ p < 5 := by omega
    simp only [IsWittSubspaceLtPred6, h₅, ↓reduceIte]
    split_ifs with h_step_hyp_15138 h_eq_hyp_6110
    · exact h₂ (h_mvpoly_poly_hyp_142.2 h_step_hyp_15138) (h_iff_hyp_52.2 h_eq_hyp_6110)
    · exact h₁ (h_mvpoly_poly_hyp_142.2 h_step_hyp_15138) (mt h_iff_hyp_52.1 h_eq_hyp_6110)
    · exact (zero_add _).trans (h₀ (mt h_mvpoly_poly_hyp_142.1 h_step_hyp_15138))
  · have hu' : ‖u⁻¹‖ ≤ (p : ℝ)⁻¹ :=
      norm_le_lem_402 (by simpa using inv_lt_one_of_one_lt₀ hgt)
    have hbound {x : ℚ_[p]} {y : ℤ} {n : ℕ} (hx : ‖x‖ ≤ 1) (h : ‖x‖ = ‖u‖ ^ n * ‖(y : ℚ_[p])‖) :
        ‖(y : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
      have : ‖(y : ℚ_[p])‖ = ‖u⁻¹‖ ^ n * ‖x‖ := by
        rw [h, norm_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
      rw [this]
      exact (mul_le_of_le_one_right (by positivity) hx).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' n)
    exact (h_step_hyp_26672 ⟨abelian_heights_dvd_of_norm_lem (hbound (PadicInt.norm_le_one W.c₄) h_norm_hyp_48),
      abelian_heights_dvd_of_norm_lem (hbound (PadicInt.norm_le_one W.c₆) h_norm_hyp_52)⟩).elim

theorem prime_eq_lem_222 : IsWittSubspaceEqPred566 := by
  intro h_step_hyp_40656 h_step_hyp_58250 p hp prop_fld_1748 A B h_step_hyp_26672 hD
  have : Fact p.Prime := ⟨hp⟩
  have key {W : WeierstrassCurve ℤ_[p]} {κ : AbelianHeightsNs354} :=
    val_eq_lem_362 (W := W) (κ := κ) h_step_hyp_58250 prop_fld_1748 h_step_hyp_26672 hD
  have hE : ((abelianHeightsDef_798 A B).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, abelian_heights_eq_lem_3078]
    simpa using hD
  obtain ⟨W, κ, hW, hκ⟩ := h_step_hyp_40656 p _ hE
  have hmem : IsWittSubspaceLtPred6 p A B ∈ oggValues ((abelianHeightsDef_798 A B).baseChange ℚ_[p]) :=
    ⟨W, κ, hW, hκ, key hW hκ⟩
  obtain ⟨W', κ', hW', hκ', hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  simp only [primeDef_272, hp, ↓reduceDIte]
  exact Nat.add_right_cancel (hf.trans (key hW' hκ').symm)

end Corollaries.ConductorCount
