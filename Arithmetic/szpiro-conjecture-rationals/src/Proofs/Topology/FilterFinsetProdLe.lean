module
public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 Filter

private lemma aux_le_lem_9912 (h_step_32598 : auxDef_6949) (f : ℕ → ℤ → ℤ → ℕ) (p : Nat.Primes)
    (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) : 1 ≤ auxDef_427 f p := by
  have h5 : 5 ≤ (p : ℕ) := p.2.five_le_of_ne_two_of_ne_three h2 h3
  rw [auxDef_427, ite_eq_right (by omega)]
  exact (h_step_32598 p h5).2.2

private lemma prod_le_of_finset_lem_12 (h_step_32598 : auxDef_6949) (h_step_53344 : finsetSumDef_157)
    (f : ℕ → ℤ → ℤ → ℕ) (two three : Nat.Primes) (h2 : (two : ℕ) = 2) (h3 : (three : ℕ) = 3)
    (s : Finset Nat.Primes) (hs : {two, three} ⊆ s) :
    sumDef_121 f 2 * sumDef_121 f 3 ≤ ∏ p ∈ s, auxDef_427 f p := by
  have h_step_12352 : 1 ≤ ∏ p ∈ s \ {two, three}, auxDef_427 f p := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact aux_le_lem_9912 h_step_32598 f p (fun h => hp.2.1 (Subtype.ext (h.trans h2.symm)))
      (fun h => hp.2.2 (Subtype.ext (h.trans h3.symm)))
  have aux_sym_8036 : two ≠ three := ne_of_apply_ne (fun p : Nat.Primes => (p : ℕ)) (by omega)
  rw [← Finset.prod_sdiff hs, Finset.prod_pair aux_sym_8036, h2, h3, auxDef_427, auxDef_427,
    ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have aux_sym_5848 := (h_step_53344 f 2 (Or.inl rfl)).2.1
  have h_step_26305 := (h_step_53344 f 3 (Or.inr rfl)).2.1
  exact le_mul_of_one_le_left (mul_pos aux_sym_5848 h_step_26305).le h_step_12352

theorem aux_lem_8250 : auxDef_12304 := by
  intro h_step_14236 h_step_32598 h_step_53344 h_step_28906 f hf
  obtain ⟨hmul, -⟩ := h_step_14236 f hf
  refine ⟨hmul, mul_pos ?_ ?_⟩
  · exact add_pos (h_step_28906 1 (Or.inl rfl)).2.1 (h_step_28906 (-1) (Or.inr rfl)).2.1
  · have aux_sym_5848 := (h_step_53344 f 2 (Or.inl rfl)).2.1
    have h_step_26305 := (h_step_53344 f 3 (Or.inr rfl)).2.1
    exact (mul_pos aux_sym_5848 h_step_26305).trans_le <| ge_of_tendsto hmul.hasProd <|
      (eventually_ge_atTop _).mono <|
        prod_le_of_finset_lem_12 h_step_32598 h_step_53344 f ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ rfl rfl

end AuxNs3019.AuxNs531
