module

public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open Real

private theorem of_coprime_lem_13 {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

private theorem eq_of_coprime_lem_12 {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    aux_sym_9229 (m * n) A B = aux_sym_9229 m A B * aux_sym_9229 n A B := by
  rw [aux_sym_9229, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (of_coprime_lem_13 h)]
  rfl

private theorem eq_of_coprime_lem_7 (f : ℕ → ℤ → ℤ → ℕ) {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    prodDef_65 f (m * n) A B = prodDef_65 f m A B * prodDef_65 f n A B := by
  rw [prodDef_65, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (of_coprime_lem_13 h)]
  rfl

private theorem aux_lem_28153 (hper : auxDef_1771) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : auxDef_8062 f) (n : ℕ) :
    auxDef_2930 (n ^ 6) fun A B =>
      (aux_sym_9229 n A B : ℝ) * prodDef_65 f n A B ^ ((5 : ℝ) / 6) := by
  intro A B A' B' hA hB
  dsimp only
  push_cast at hA hB
  obtain ⟨hs, aux_sym_9897⟩ := hper f hf n A B A' B' hA hB
  by_cases h0 : aux_sym_9229 n A B = 0
  · simp [h0, ← hs]
  · rw [hs, aux_sym_9897 h0]

theorem aux_lem_20433 : auxDef_3175 := by
  intro h_step_7283 hper aux_sym_7917 f hf
  refine ⟨by simp [auxDef_8328, finsetSumDef_74], by simp [auxDef_8328, finsetSumDef_74, aux_sym_9229,
    prodDef_65], fun m n hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(Nat.coprime_zero_left _).mp hmn, auxDef_8328, finsetSumDef_74]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Nat.coprime_zero_right _).mp hmn, auxDef_8328, finsetSumDef_74]
  calc auxDef_8328 f (m * n)
      = finsetSumDef_74 (m ^ 6 * n ^ 6) fun A B =>
          ((aux_sym_9229 m A B : ℝ) * prodDef_65 f m A B ^ ((5 : ℝ) / 6)) *
            ((aux_sym_9229 n A B : ℝ) * prodDef_65 f n A B ^ ((5 : ℝ) / 6)) := by
        rw [auxDef_8328, mul_pow]
        congr 1
        funext A B
        rw [eq_of_coprime_lem_12 hmn, eq_of_coprime_lem_7 f hmn, Int.cast_mul,
          mul_rpow ((aux_sym_7917 f m A B).2 hm).1.le ((aux_sym_7917 f n A B).2 hn).1.le]
        ring
    _ = auxDef_8328 f m * auxDef_8328 f n :=
        h_step_7283 _ _ _ _ (pow_pos hm 6) (pow_pos hn 6) (hmn.pow 6 6)
          (aux_lem_28153 hper hf m) (aux_lem_28153 hper hf n)

end AuxNs3019.AuxNs531
