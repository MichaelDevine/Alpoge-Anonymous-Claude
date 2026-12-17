import Proofs.NumberField.NumberFieldIdealPrime

namespace aux_sym_5167.E.AuxNs377
open NumberField IsDedekindDomain

def auxDef_10501 (a c : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | v.valuation ℚ ((a : ℚ) / c) ≠ 1 ∨ v.valuation ℚ ((a : ℚ) / c - 1) ≠ 1}

theorem ideal_mem_lem_13 (hV : idealPrimeDef_4) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (v : HeightOneSpectrum (𝓞 ℚ)) (aux_sym_6589 : v ∈ auxDef_10501 a c) :
    Ideal.absNorm v.asIdeal ∈ (a * b * c).primeFactors := by
  obtain ⟨hp, aux_sym_1515⟩ := hV v
  have hc : 0 < c := by omega
  have key : ∀ n : ℕ, 0 < n → v.valuation ℚ (((n : ℤ) : ℚ)) ≠ 1 → Ideal.absNorm v.asIdeal ∣ n := by
    intro n hn h
    have h' := (aux_sym_1515 (n : ℤ) (by exact_mod_cast hn.ne')).1 h
    exact_mod_cast h'
  have e1 : ((a : ℚ) / c) = ((a : ℤ) : ℚ) / ((c : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast]
  have e2 : ((a : ℚ) / c - 1) = -(((b : ℤ) : ℚ) / ((c : ℤ) : ℚ)) := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hcab : (c : ℚ) = a + b := by exact_mod_cast habc.symm
    rw [Int.cast_natCast, Int.cast_natCast, div_sub_one hc', hcab]
    ring
  have hdvd : Ideal.absNorm v.asIdeal ∣ a ∨ Ideal.absNorm v.asIdeal ∣ b ∨ Ideal.absNorm v.asIdeal ∣ c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have va : v.valuation ℚ (((a : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h1 (key a ha h)
    have vb : v.valuation ℚ (((b : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h2 (key b hb h)
    have aux_sym_5049 : v.valuation ℚ (((c : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h3 (key c hc h)
    rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    · apply aux_sym_6589
      rw [e1, map_div₀, va, aux_sym_5049, div_one]
    · apply aux_sym_6589
      rw [e2, Valuation.map_neg, map_div₀, vb, aux_sym_5049, div_one]
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, by positivity⟩
  rcases hdvd with h | h | h
  · exact (h.mul_right b).mul_right c
  · exact (h.mul_left a).mul_right c
  · exact h.mul_left (a * b)

theorem aux_lem_14469 : auxDef_10982 := by
  intro hV hN a b c ha hb h_step_30072 habc
  unfold aux_sym_4157.finrankIdealLogDef_6
  rw [Module.finrank_self, Nat.cast_one, div_one]
  change ∑ᶠ v ∈ auxDef_10501 a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' auxDef_10501 a c ⊆
      (((a * b * c).primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    exact ideal_mem_lem_13 hV ha hb habc v aux_sym_6589
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) (auxDef_10501 a c) :=
    hN.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' auxDef_10501 a c).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ auxDef_10501 a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' auxDef_10501 a c,
          Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (aux_sym_4157.aux_sym_9553 (a * b * c) : ℝ) := by
        rw [aux_sym_4157.aux_sym_9553, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end aux_sym_5167.E.AuxNs377
