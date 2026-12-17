module

public import Proofs.Weierstrass.WeierstrassPrime4

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

private def weierstrassDef_15 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private lemma aux_eq_lem_12360 : weierstrassDef_15.Δ = -161051 := by
  simp [weierstrassDef_15, Δ, b₂, b₄, b₆, b₈]

private lemma aux_eq_lem_3514 : weierstrassDef_15.c₄ = 496 := by
  simp [weierstrassDef_15, c₄, b₂, b₄]

private lemma aux_eq_lem_5581 :
    weierstrassDef_15.baseChange ℚ = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [weierstrassDef_15]

private lemma aux_eq_lem_7887 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) (h' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  have h₁ := (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)
  have h₂ := mt (PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).2
    (by rwa [Ideal.mem_span_singleton])
  omega

private lemma eq_of_prime_lem_34 (h_step_13847 : weierstrassPrimeDef_35) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : (p : ℤ) ^ n ∣ -161051) (hn' : ¬ (p : ℤ) ^ (n + 1) ∣ -161051)
    (hc : n = 0 ∨ ¬ (p : ℤ) ∣ 496) :
    conductorExponentInternal ((weierstrassDef_15.baseChange ℚ).baseChange ℚ_[p]) + max n 1 = n + 1 := by
  have hΔ : (weierstrassDef_15.baseChange ℤ_[p]).Δ = ((-161051 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_Δ, aux_eq_lem_12360]
  have hc₄ : (weierstrassDef_15.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_c₄, aux_eq_lem_3514]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (weierstrassDef_15.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have h_step_22107 : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (weierstrassDef_15.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have aux_sym_4336 : weierstrassDef_58 (weierstrassDef_15.baseChange ℤ_[p]) (.ctor_4 n) := by
    refine ⟨hdvd, h_step_22107, hc.imp_right fun h => ?_⟩
    rwa [hc₄, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
  have h_step_6774 : IsModelOfInternal (weierstrassDef_15.baseChange ℤ_[p])
      ((weierstrassDef_15.baseChange ℚ).baseChange ℚ_[p]) := by
    refine ⟨1, ?_⟩
    ext <;> simp [weierstrassDef_15] <;> norm_cast
  have hE : ((weierstrassDef_15.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simp [baseChange, map_Δ, aux_eq_lem_12360]
  simpa [KodairaSymbolInternal.auxDef_7558, aux_eq_lem_7887 hdvd h_step_22107] using
    h_step_13847 p _ hE _ _ h_step_6774 aux_sym_4336

theorem aux_lem_21285 : auxDef_5162 := by
  intro h_step_13847
  rw [weierstrassDef_47, ← aux_eq_lem_5581, AuxNs531.aux_decl_261,
    finprod_eq_single _ ⟨11, by norm_num⟩]
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h := eq_of_prime_lem_34 h_step_13847 11 5 (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
    simp only at h ⊢
    rw [show conductorExponentInternal ((weierstrassDef_15.baseChange ℚ).baseChange ℚ_[11]) = 1 by omega,
      pow_one]
  · intro q hq
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hq' : (q : ℕ) ≠ 11 := fun h => hq (Subtype.ext h)
    have h_step_22107 : ¬ ((q : ℕ) : ℤ) ∣ -161051 := by
      rw [Int.dvd_neg, show (161051 : ℤ) = ((11 ^ 5 : ℕ) : ℤ) by norm_num,
        Int.natCast_dvd_natCast]
      exact fun h => hq' ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 (q.2.dvd_of_dvd_pow h))
    have h := eq_of_prime_lem_34 h_step_13847 q 0 (by simp) (by simpa using h_step_22107) (Or.inl rfl)
    rw [show conductorExponentInternal ((weierstrassDef_15.baseChange ℚ).baseChange ℚ_[q]) = 0 by omega,
      pow_zero]

end AuxNs3019
