module

public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Real

private theorem disjoint_supp_prop_of_coprime_lem {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

private theorem core_arithmetic_eq_of_coprime_lem_26 {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    wittSubspaceDef_884 (m * n) A B = wittSubspaceDef_884 m A B * wittSubspaceDef_884 n A B := by
  rw [wittSubspaceDef_884, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (disjoint_supp_prop_of_coprime_lem h)]
  rfl

private theorem core_arithmetic_eq_of_coprime_lem_14 (f : ℕ → ℤ → ℤ → ℕ) {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    wittSubspaceDef_886 f (m * n) A B = wittSubspaceDef_886 f m A B * wittSubspaceDef_886 f n A B := by
  rw [wittSubspaceDef_886, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (disjoint_supp_prop_of_coprime_lem h)]
  rfl

private theorem core_arithmetic_eq_lem_21796 (hper : IsCoreArithmeticNeZeroPred4) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : IsWittSubspaceNeZeroPred30 f) (n : ℕ) :
    IsWittSubspaceEqPred346 (n ^ 6) fun A B =>
      (wittSubspaceDef_884 n A B : ℝ) * wittSubspaceDef_886 f n A B ^ ((5 : ℝ) / 6) := by
  intro A B A' B' hA hB
  dsimp only
  push_cast at hA hB
  obtain ⟨hs, mvpoly_poly_supp_mem_lem_114⟩ := hper f hf n A B A' B' hA hB
  by_cases h0 : wittSubspaceDef_884 n A B = 0
  · simp [h0, ← hs]
  · rw [hs, mvpoly_poly_supp_mem_lem_114 h0]

theorem abs_eq_lem_932 : IsCoreArithmeticEqPred668 := by
  intro h_sum_hyp_46 hper supp_coeff_le_of_mvpoly_poly_lem_80 f hf
  refine ⟨by simp [wittSubspaceDef_632, sumDef_338], by simp [wittSubspaceDef_632, sumDef_338, wittSubspaceDef_884,
    wittSubspaceDef_886], fun m n hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(Nat.coprime_zero_left _).mp hmn, wittSubspaceDef_632, sumDef_338]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Nat.coprime_zero_right _).mp hmn, wittSubspaceDef_632, sumDef_338]
  calc wittSubspaceDef_632 f (m * n)
      = sumDef_338 (m ^ 6 * n ^ 6) fun A B =>
          ((wittSubspaceDef_884 m A B : ℝ) * wittSubspaceDef_886 f m A B ^ ((5 : ℝ) / 6)) *
            ((wittSubspaceDef_884 n A B : ℝ) * wittSubspaceDef_886 f n A B ^ ((5 : ℝ) / 6)) := by
        rw [wittSubspaceDef_632, mul_pow]
        congr 1
        funext A B
        rw [core_arithmetic_eq_of_coprime_lem_26 hmn, core_arithmetic_eq_of_coprime_lem_14 f hmn, Int.cast_mul,
          mul_rpow ((supp_coeff_le_of_mvpoly_poly_lem_80 f m A B).2 hm).1.le ((supp_coeff_le_of_mvpoly_poly_lem_80 f n A B).2 hn).1.le]
        ring
    _ = wittSubspaceDef_632 f m * wittSubspaceDef_632 f n :=
        h_sum_hyp_46 _ _ _ _ (pow_pos hm 6) (pow_pos hn 6) (hmn.pow 6 6)
          (core_arithmetic_eq_lem_21796 hper hf m) (core_arithmetic_eq_lem_21796 hper hf n)

end Corollaries.ConductorCount
