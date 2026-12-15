module
public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

public section

namespace Corollaries.ConductorCount

private lemma core_arithmetic_eq_lem_3540 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    sumDef_338 m (fun A B => φ A B + ψ A B) = sumDef_338 m φ + sumDef_338 m ψ := by
  simp only [sumDef_338, Finset.sum_add_distrib, add_div]

private lemma core_arithmetic_eq_lem_15528 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    sumDef_338 m (fun A B => φ A B - ψ A B) = sumDef_338 m φ - sumDef_338 m ψ := by
  simp only [sumDef_338, Finset.sum_sub_distrib, sub_div]

private lemma core_arithmetic_eq_lem_17890 (m : ℕ) (φ : ℤ → ℤ → ℝ) :
    sumDef_338 m (fun A B => -φ A B) = -sumDef_338 m φ := by
  simp only [sumDef_338, Finset.sum_neg_distrib, neg_div]

private lemma core_arithmetic_eq_lem_6292 (m : ℕ) (φ : ℤ → ℤ → ℝ) (c : ℝ) :
    sumDef_338 m (fun A B => φ A B * c) = sumDef_338 m φ * c := by
  simp only [sumDef_338, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma prime_eq_zero_lem_46 (m : ℕ) : sumDef_338 m (fun _ _ => 0) = 0 := by
  simp [sumDef_338]

private lemma core_arithmetic_eq_of_prime_lem_34 {p : ℕ} (hp : p.Prime) (e : ℕ) (A B : ℤ) :
    wittSubspaceDef_884 (p ^ e) A B = wittSubspaceDef_1056 p e A B := by
  rw [wittSubspaceDef_884, hp.factorization_pow, Finsupp.prod_single_index (by simp [wittSubspaceDef_1056])]

private lemma core_arithmetic_eq_of_prime_lem_108 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (A B : ℤ) : wittSubspaceDef_886 f (p ^ e) A B = IsWittSubspaceLtPred12 f p e A B := by
  rw [wittSubspaceDef_886, hp.factorization_pow, Finsupp.prod_single_index (by simp [IsWittSubspaceLtPred12])]

private lemma core_arithmetic_eq_lem_21920 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (prop_fld_1748 : 5 ≤ p) (k : ℕ) (A B : ℤ) :
    IsWittSubspaceLtPred12 f p (k + 2) A B = (p : ℝ) ^ k := by
  simp [IsWittSubspaceLtPred12, show ¬ p < 5 by omega]

private lemma core_arithmetic_eq_of_prime_lem_16 (prod_prop_lem : IsConvexMeasureLePred82) (h_eq_hyp_2502 : IsPrimeLePred34) {p : ℕ}
    (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (k : ℕ) :
    sumDef_338 (p ^ ((k + 2) * 6)) (fun A B => absDef_376 p A B k) =
      if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp (disch := omega) [absDef_376, core_arithmetic_eq_lem_15528, prime_eq_zero_lem_46,
        prod_prop_lem p hp.one_lt.le, h_eq_hyp_2502 p hp prop_fld_1748]
    all_goals field_simp
    all_goals ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    split_ifs with h₁ h₂
    · omega
    · omega
    · exact prime_eq_zero_lem_46 _

private lemma core_arithmetic_eq_of_prime_lem_12 (hsplit : IsPrimeEqZeroPred12) (h_step_hyp_9356 : IsPrimeLePred8)
    (prod_prop_lem : IsConvexMeasureLePred82) (h_eq_hyp_2502 : IsPrimeLePred34) {p : ℕ} (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (k : ℕ) :
    sumDef_338 (p ^ ((k + 2) * 6)) (fun A B => (wittSubspaceDef_1056 p (k + 2) A B : ℝ)) =
      IsWittSubspaceEqZeroPred8 p k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(hsplit p hp prop_fld_1748 _ _).2.1, sumDef_338, IsWittSubspaceEqZeroPred8]
  have h_step_hyp_63322 : (fun A B => (wittSubspaceDef_1056 p (k + 2) A B : ℝ)) = fun A B =>
      wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 1) A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 2) A B) +
      ((if 5 ≤ k then
        wittSubspaceDef_934 (IsAbsDvdPred p (k - 4) A B) - wittSubspaceDef_934 (IsAbsDvdPred p (k - 3) A B)
      else 0) + absDef_376 p A B k) := by
    funext A B
    rw [(hsplit p hp prop_fld_1748 A B).2.2 k hk, add_assoc]
  rw [h_step_hyp_63322, core_arithmetic_eq_lem_3540, core_arithmetic_eq_lem_15528, core_arithmetic_eq_lem_3540,
    core_arithmetic_eq_of_prime_lem_16 prod_prop_lem h_eq_hyp_2502 hp prop_fld_1748,
    h_step_hyp_9356 p hp prop_fld_1748 _ _ (by omega) (by omega), h_step_hyp_9356 p hp prop_fld_1748 _ _ (by omega) (by omega)]
  rcases lt_or_ge k 5 with h5 | h5
  · simp only [not_le.mpr h5, hk.ne', ↓reduceIte, prime_eq_zero_lem_46, IsWittSubspaceEqZeroPred8]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show j + 5 - 4 = j + 1 by omega, show j + 5 - 3 = j + 2 by omega]
    simp only [h5, hk.ne', ↓reduceIte, core_arithmetic_eq_lem_15528, IsWittSubspaceEqZeroPred8,
      h_eq_hyp_2502 p hp prop_fld_1748 (j + 1) ((j + 5 + 2) * 6) (by omega) (by omega),
      h_eq_hyp_2502 p hp prop_fld_1748 (j + 2) ((j + 5 + 2) * 6) (by omega) (by omega)]
    field_simp
    ring

theorem core_arithmetic_ne_zero_lem_196 : IsCoreArithmeticEqPred1072 := by
  intro hsplit h_step_hyp_9356 prod_prop_lem h_eq_hyp_2502 f p hp prop_fld_1748
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, fun k => ?_⟩
  · have hcoeff : wittSubspaceDef_632 f p = wittSubspaceDef_632 f (p ^ 1) := by rw [pow_one]
    have h_step_hyp_63322 : (fun A B => (wittSubspaceDef_1056 p 1 A B : ℝ)) = fun A B =>
        -(wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p 2 A B) + wittSubspaceDef_934 (IsWittSubspaceDvdPred8   p 1 2 A B)) :=
      funext₂ fun A B => (hsplit p hp prop_fld_1748 A B).1
    rw [hcoeff, wittSubspaceDef_632]
    simp only [core_arithmetic_eq_of_prime_lem_34 hp, core_arithmetic_eq_of_prime_lem_108 f hp]
    simp only [IsWittSubspaceLtPred12, Nat.one_lt_two, ↓reduceIte, Real.one_rpow, mul_one, ← pow_mul, h_step_hyp_63322,
      core_arithmetic_eq_lem_17890, core_arithmetic_eq_lem_3540, h_step_hyp_9356 p hp prop_fld_1748 2 (1 *      6) (by omega) (by omega),
      prod_prop_lem p hp.one_lt.le 1 2 (1 * 6) (by omega) (by omega)]
    field_simp
    ring
  · simp only [wittSubspaceDef_632, core_arithmetic_eq_of_prime_lem_34 hp, core_arithmetic_eq_of_prime_lem_108 f hp,
      core_arithmetic_eq_lem_21920 f prop_fld_1748, core_arithmetic_eq_lem_6292, ← pow_mul,
      core_arithmetic_eq_of_prime_lem_12 hsplit h_step_hyp_9356 prod_prop_lem h_eq_hyp_2502 hp prop_fld_1748]

end Corollaries.ConductorCount
