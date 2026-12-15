module

public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private def primeDef_56 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private lemma abelian_heights_eq_of_prime_lem_50 : primeDef_56.Δ = -161051 := by
  simp [primeDef_56, Δ, b₂, b₄, b₆, b₈]

private lemma abelian_heights_eq_of_prime_lem_6 : primeDef_56.c₄ = 496 := by
  simp [primeDef_56, c₄, b₂, b₄]

private lemma abelian_heights_eq_lem_1104 :
    primeDef_56.baseChange ℚ = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [primeDef_56]

private lemma val_eq_lem_234 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) (h' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  have h₁ := (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)
  have h₂ := mt (PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).2
    (by rwa [Ideal.mem_span_singleton])
  omega

private lemma abelian_heights_eq_of_prime_lem_14 (h_step_hyp_15684 : IsPrimeValNeZeroPred8) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : (p : ℤ) ^ n ∣ -161051) (hn' : ¬ (p : ℤ) ^ (n + 1) ∣ -161051)
    (hc : n = 0 ∨ ¬ (p : ℤ) ∣ 496) :
    conductorExponent ((primeDef_56.baseChange ℚ).baseChange ℚ_[p]) + max n 1 = n + 1 := by
  have hΔ : (primeDef_56.baseChange ℤ_[p]).Δ = ((-161051 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_Δ, abelian_heights_eq_of_prime_lem_50]
  have hc₄ : (primeDef_56.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_c₄, abelian_heights_eq_of_prime_lem_6]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (primeDef_56.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have h_dvd_hyp_104 : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (primeDef_56.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have sumDef_264 : IsAbsEqZeroPred26 (primeDef_56.baseChange ℤ_[p]) (.val_fld_2236 n) := by
    refine ⟨hdvd, h_dvd_hyp_104, hc.imp_right fun h => ?_⟩
    rwa [hc₄, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
  have h_step_hyp_7706 : IsModelOf (primeDef_56.baseChange ℤ_[p])
      ((primeDef_56.baseChange ℚ).baseChange ℚ_[p]) := by
    refine ⟨1, ?_⟩
    ext <;> simp [primeDef_56] <;> norm_cast
  have hE : ((primeDef_56.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simp [baseChange, map_Δ, abelian_heights_eq_of_prime_lem_50]
  simpa [AbelianHeightsNs354.IsPrimeAbsPropPred4, val_eq_lem_234 hdvd h_dvd_hyp_104] using
    h_step_hyp_15684 p _ hE _ _ h_step_hyp_7706 sumDef_264

theorem prime_eq_lem_170 : IsWittSubspaceEqPred608 := by
  intro h_step_hyp_15684
  rw [IsWittSubspaceEqPred1008, ← abelian_heights_eq_lem_1104, ConductorCount.conductor_2,
    finprod_eq_single _ ⟨11, by norm_num⟩]
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h := abelian_heights_eq_of_prime_lem_14 h_step_hyp_15684 11 5 (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
    simp only at h ⊢
    rw [show conductorExponent ((primeDef_56.baseChange ℚ).baseChange ℚ_[11]) = 1 by omega,
      pow_one]
  · intro q hq
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hq' : (q : ℕ) ≠ 11 := fun h => hq (Subtype.ext h)
    have h_dvd_hyp_104 : ¬ ((q : ℕ) : ℤ) ∣ -161051 := by
      rw [Int.dvd_neg, show (161051 : ℤ) = ((11 ^ 5 : ℕ) : ℤ) by norm_num,
        Int.natCast_dvd_natCast]
      exact fun h => hq' ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 (q.2.dvd_of_dvd_pow h))
    have h := abelian_heights_eq_of_prime_lem_14 h_step_hyp_15684 q 0 (by simp) (by simpa using h_dvd_hyp_104) (Or.inl rfl)
    rw [show conductorExponent ((primeDef_56.baseChange ℚ).baseChange ℚ_[q]) = 0 by omega,
      pow_zero]

end Corollaries
