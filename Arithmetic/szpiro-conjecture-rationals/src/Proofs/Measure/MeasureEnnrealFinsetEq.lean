module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma aux_eq_lem_15084 (x : ℤ) (p : ℕ) :
    ∃ k : ℕ, (if (p : ℤ) ∣ x then p ^ 2 else p) = p ^ k := by
  split_ifs
  · exact ⟨2, rfl⟩
  · exact ⟨1, (pow_one p).symm⟩

theorem aux_lem_5817 : auxDef_4842 := by
  intro h_step_22239 h_step_20964 h_step_17145 W M f a _ hE hf
  obtain ⟨-, aux_sym_4153, hrec⟩ := hE
  have h_step_24842 : a 1 ≠ 0 := by rw [aux_sym_4153]; exact one_ne_zero
  unfold aux_sym_5228 prodDef_40
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨k, hk⟩ := aux_eq_lem_15084 W.c₄ p
    obtain ⟨l, hl⟩ := aux_eq_lem_15084 W.c₄ q
    simp only [Function.onFun]
    rw [hk, hl, ← Nat.coprime_iff_isRelPrime]
    exact Nat.coprime_pow_primes k l (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hpq
  · intro p hp
    obtain ⟨hpp, h_step_3224, -⟩ := Nat.mem_primeFactors.1 hp
    have hdvd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 h_step_3224
    have aux_sym_5024 : ∀ n, a (p * n) = aux_sym_1277 W p * a n := by
      intro n
      simp [hrec p n hpp, aux_sym_3242, hdvd]
    have aux_sym_6778 := (h_step_22239 W p hpp).2 hdvd
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at aux_sym_6778
      have h0 : aux_sym_1277 W p = 0 := (pow_eq_zero_iff two_ne_zero).1 aux_sym_6778
      exact h_step_17145 M p f a hpp hf h_step_24842 fun n => by rw [aux_sym_5024, h0, zero_mul]
    · exact h_step_20964 M p f a (aux_sym_1277 W p) hpp hf h_step_24842 aux_sym_5024

end AuxNs3019
