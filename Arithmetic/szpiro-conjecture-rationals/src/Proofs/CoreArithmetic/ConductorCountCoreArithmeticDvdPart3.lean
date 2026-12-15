module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 MonoidAlgebra

private theorem core_arithmetic_dvd_lem_30 {p : ℕ} {A B : ℤ}
    (h : ¬ IsWittSubspaceDvdPred2 p A B) : (p : ℤ) ^ 2 ∣ wittSubspaceDef_222 A B := by
  obtain ⟨hA, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [IsWittSubspaceDvdPred2] using h
  have hA' : (p : ℤ) ^ 2 ∣ A ^ 3 :=
    ((pow_dvd_pow _ (by norm_num)).trans hA).trans (dvd_pow_self A three_ne_zero)
  have hB' : (p : ℤ) ^ 2 ∣ B ^ 2 :=
    ((pow_dvd_pow _ (by norm_num)).trans hB).trans (dvd_pow_self B two_ne_zero)
  exact dvd_add (dvd_mul_of_dvd_right hA' 4) (dvd_mul_of_dvd_right hB' 27)

private theorem core_arithmetic_prop_lem_562 {p : ℕ} {A B : ℤ} (h : ¬ IsWittSubspaceDvdPred2 p A B) :
    IsWittSubspaceLtPred32 p A B := by
  obtain ⟨-, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [IsWittSubspaceDvdPred2] using h
  exact Or.inr ⟨core_arithmetic_dvd_lem_30 h,
    fun _ ↦ (pow_dvd_pow _ (by norm_num)).trans hB⟩

private noncomputable def coreArithmeticDef_1422 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p e : ℕ) : MonoidAlgebra ℝ ℝ :=
  single (IsWittSubspaceLtPred12 f p e A B) (wittSubspaceDef_1056 p e A B : ℝ)

private theorem core_arithmetic_eq_lem_4476 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p : ℕ) : coreArithmeticDef_1422 f A B p 0 = 1 := by
  simp [coreArithmeticDef_1422, IsWittSubspaceLtPred12, wittSubspaceDef_1056, one_def]

private theorem core_arithmetic_eq_lem_14762 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (n : ℕ) :
    n.factorization.prod (coreArithmeticDef_1422 f A B) = single (wittSubspaceDef_886 f n A B) (wittSubspaceDef_884 n A B : ℝ) := by
  change (n.factorization.prod fun p e ↦ single (IsWittSubspaceLtPred12 f p e A B) (wittSubspaceDef_1056 p e A B : ℝ)) = _
  rw [finsuppProd_single]
  simp [wittSubspaceDef_886, wittSubspaceDef_884, Finsupp.prod]

private noncomputable def wittSubspaceDef_682 (φ : ℝ → ℝ) (x : MonoidAlgebra ℝ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ φ x.coeff

private theorem core_arithmetic_eq_lem_15852 (φ : ℝ → ℝ) (v a : ℝ) :
    wittSubspaceDef_682 φ (single v a) = a * φ v := by
  simp [wittSubspaceDef_682, coeff_single, Finsupp.linearCombination_single]

private theorem sum_mem_lem_1396 {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι)
    (x : ι → MonoidAlgebra ℝ ℝ) : wittSubspaceDef_682 φ (∑ i ∈ s, x i) = ∑ i ∈ s, wittSubspaceDef_682 φ (x i) := by
  simp [wittSubspaceDef_682, coeff_sum, map_sum]

private theorem core_arithmetic_dvd_of_prime_lem_4 (hI : IsPrimeIffPred20) {A B : ℤ}
    (hD : wittSubspaceDef_222 A B ≠ 0) {p : ℕ} (hp : p.Prime) (hs : IsWittSubspaceLtPred32 p A B) :
    p ^ (wittSubspaceDef_744 p A B + 2) ∣ 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 := by
  obtain ⟨matrix_eq_zero_lem_168, hloc⟩ := hI A B hD
  obtain ⟨hfac, -, -, h_step_hyp_6094⟩ := hloc p hp
  have hpi : p ^ wittSubspaceDef_744 p A B ∣ (wittSubspaceDef_222 A B).natAbs :=
    (hfac ▸ Nat.ordProj_dvd (wittSubspaceDef_476 A B) p).trans (Dvd.intro_left _ matrix_eq_zero_lem_168)
  rw [pow_add]
  by_cases h5 : p < 5
  · have h_eq_hyp_8478 : p ^ 2 ∣ 36 := by
      have := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rw [mul_comm]
    exact mul_dvd_mul h_eq_hyp_8478 (hpi.trans (dvd_pow_self _ three_ne_zero))
  · have h1 : wittSubspaceDef_744 p A B ≠ 0 := by have := (h_step_hyp_6094 (by omega)).mp hs; omega
    have h_nat_deg_hyp : p ∣ (wittSubspaceDef_222 A B).natAbs := (dvd_pow_self p h1).trans hpi
    rw [show (wittSubspaceDef_222 A B).natAbs ^ 3 = (wittSubspaceDef_222 A B).natAbs * (wittSubspaceDef_222 A B).natAbs ^ 2 by
      ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpi (pow_dvd_pow_of_dvd h_nat_deg_hyp 2)) 36

private theorem sum_lt_lem_18 (hI : IsPrimeIffPred20) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : wittSubspaceDef_222 A B ≠ 0) {p : ℕ} (hp : p ∈ (36 * (wittSubspaceDef_222 A B).natAbs ^ 3).primeFactors) :
    ∑ e ∈ Finset.range ((36 * (wittSubspaceDef_222 A B).natAbs ^ 3).factorization p + 1),
        coreArithmeticDef_1422 f A B p e =
      single ((p : ℝ) ^ wittSubspaceDef_744 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0))
        (wittSubspaceDef_934 (IsWittSubspaceDvdPred2 p A B)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hM : 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Nat.exists_eq_add_of_le'
    ((hp'.dvd_iff_one_le_factorization hM).mp (Nat.dvd_of_mem_primeFactors hp))
  rw [core_arithmetic_eq_lem_15176, Finset.sum_range_succ', Finset.sum_range_succ']
  by_cases hs : IsWittSubspaceLtPred32 p A B
  · have hlt : wittSubspaceDef_744 p A B < v := by
      have := (hp'.pow_dvd_iff_le_factorization hM).mp (core_arithmetic_dvd_of_prime_lem_4 hI hD hp' hs)
      omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hlt) fun e _ he ↦ by
      simp [coreArithmeticDef_1422, wittSubspaceDef_1056, Ne.symm he]]
    have h1 : wittSubspaceDef_1056 p 1 A B = -1 := by simp [wittSubspaceDef_1056, hs]
    have h2 :
        (wittSubspaceDef_1056 p (wittSubspaceDef_744 p A B + 2) A B : ℝ) = wittSubspaceDef_934 (IsWittSubspaceDvdPred2 p A B) := by
      unfold wittSubspaceDef_1056 wittSubspaceDef_934
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hr : IsWittSubspaceDvdPred2 p A B
      · rw [ite_eq_left ⟨hD, hs, hr, rfl⟩, ite_eq_left hr, Int.cast_one]
      · rw [ite_eq_right fun h ↦ hr h.2.2.1, ite_eq_right hr, Int.cast_zero]
    have h3 : IsWittSubspaceLtPred12 f p (wittSubspaceDef_744 p A B + 1 + 1) A B =
        (p : ℝ) ^ wittSubspaceDef_744 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) := by
      simp [IsWittSubspaceLtPred12]
    have h4 : IsWittSubspaceLtPred12 f p 1 A B = 1 ∧ IsWittSubspaceLtPred12 f p 0 A B = 1 ∧ wittSubspaceDef_1056 p 0 A B = 1 := by
      simp [IsWittSubspaceLtPred12, wittSubspaceDef_1056]
    simp only [coreArithmeticDef_1422, zero_add, h1, h2, h3, h4]
    rw [add_assoc, ← single_add]
    simp
  · have h5 : ¬ p < 5 := fun h ↦ hs (Or.inl h)
    have h0 : wittSubspaceDef_744 p A B = 0 := by
      have := mt (((hI A B hD).2 p hp').2.2.2 (by omega)).mpr hs
      omega
    have hr : IsWittSubspaceDvdPred2 p A B := fun h ↦ hs (core_arithmetic_prop_lem_562 (not_not.mpr h))
    simp [coreArithmeticDef_1422, wittSubspaceDef_1056, IsWittSubspaceLtPred12, hs, h5, h0, hr, wittSubspaceDef_934]

private theorem prod_mem_lem_180 {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) :
    ∏ p ∈ (36 * (wittSubspaceDef_222 A B).natAbs ^ 3).primeFactors, wittSubspaceDef_934 (IsWittSubspaceDvdPred2 p A B) =
      wittSubspaceDef_934 (IsPrimeDvdPred4 A B) := by
  have hM : 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  by_cases h : IsPrimeDvdPred4 A B
  · rw [wittSubspaceDef_934, ite_eq_left h]
    exact Finset.prod_eq_one fun p hp ↦ by
      rw [wittSubspaceDef_934,
        ite_eq_left (show IsWittSubspaceDvdPred2 p A B from h p (Nat.prime_of_mem_primeFactors hp))]
  · rw [wittSubspaceDef_934, ite_eq_right h]
    obtain ⟨p, hp, hnr⟩ : ∃ p, p.Prime ∧ ¬ IsWittSubspaceDvdPred2 p A B := by
      simpa [IsPrimeDvdPred4, IsWittSubspaceDvdPred2] using h
    have h_nat_deg_hyp : p ∣ (wittSubspaceDef_222 A B).natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans (core_arithmetic_dvd_lem_30 hnr))
    refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, ?_, hM⟩) ?_
    · exact (h_nat_deg_hyp.trans (dvd_pow_self _ three_ne_zero)).mul_left 36
    · rw [wittSubspaceDef_934, ite_eq_right hnr]

private theorem abs_prod_lt_lem (hI : IsPrimeIffPred20) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : wittSubspaceDef_222 A B ≠ 0) :
    ∏ p ∈ (36 * (wittSubspaceDef_222 A B).natAbs ^ 3).primeFactors,
        ((p : ℕ) : ℝ) ^ wittSubspaceDef_744 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      ((|wittSubspaceDef_222 A B| : ℤ) : ℝ) / wittSubspaceDef_542 f A B := by
  set M := 36 * (wittSubspaceDef_222 A B).natAbs ^ 3
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  obtain ⟨matrix_eq_zero_lem_168, hloc⟩ := hI A B hD
  have h_lt_hyp_1466 : wittSubspaceDef_476 A B ≠ 0 := right_ne_zero_of_mul (matrix_eq_zero_lem_168.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have val_fld_4070 : IsProdLePred24 A B ≠ 0 :=
    left_ne_zero_of_mul (matrix_eq_zero_lem_168.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have h_step_hyp_7114 : wittSubspaceDef_476 A B ∣ M :=
    ((Dvd.intro_left _ matrix_eq_zero_lem_168).trans (dvd_pow_self _ three_ne_zero)).mul_left 36
  have h_inj_hyp_66 : ∏ p ∈ M.primeFactors, p ^ wittSubspaceDef_744 p A B = wittSubspaceDef_476 A B := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self h_lt_hyp_1466]
    rw [Finsupp.prod_of_support_subset _ (by simpa using Nat.primeFactors_mono h_step_hyp_7114 hM) _
      fun _ _ ↦ pow_zero _]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(hloc p (Nat.prime_of_mem_primeFactors hp)).1]
  have h_prod_mem_hyp_18 : ∏ p ∈ M.primeFactors, (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      2 ^ f 2 A B * 3 ^ f 3 A B := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ M.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) _, hM⟩,
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) _, hM⟩⟩
    rw [← Finset.prod_subset hsub fun p hp hn ↦ ?_, Finset.prod_pair (by norm_num)]
    · norm_num
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h5 : ¬ p < 5 := by
        intro h
        have := hp'.two_le
        interval_cases p <;> simp_all
        norm_num at hp'
      rw [ite_eq_right h5, pow_zero]
  have h_prod_mem_hyp_28 : ∏ p ∈ M.primeFactors, ((p : ℕ) : ℝ) ^ wittSubspaceDef_744 p A B = wittSubspaceDef_476 A B := by
    exact_mod_cast h_inj_hyp_66
  rw [Finset.prod_div_distrib, h_prod_mem_hyp_18, h_prod_mem_hyp_28, ← Int.natCast_natAbs, ← matrix_eq_zero_lem_168, wittSubspaceDef_542]
  push_cast
  field_simp

theorem core_arithmetic_ne_zero_lem_272 : IsCoreArithmeticEqPred1022 := by
  intro hI hP f A B hD φ
  have hM : 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  have key := hP (MonoidAlgebra ℝ ℝ) (coreArithmeticDef_1422 f A B) (core_arithmetic_eq_lem_4476 f A B) _ hM
  rw [Finset.prod_congr rfl fun p hp ↦ sum_lt_lem_18 hI f hD hp, prod_single] at key
  calc ∑ n ∈ (36 * (wittSubspaceDef_222 A B).natAbs ^ 3).divisors,
        (wittSubspaceDef_884 n A B : ℝ) * φ (wittSubspaceDef_886 f n A B)
      = wittSubspaceDef_682 φ (∑ n ∈ (36 * (wittSubspaceDef_222 A B).natAbs ^ 3).divisors,
          n.factorization.prod (coreArithmeticDef_1422 f A B)) := by
        simp only [sum_mem_lem_1396, core_arithmetic_eq_lem_14762, core_arithmetic_eq_lem_15852]
    _ = _ := by
        rw [key, core_arithmetic_eq_lem_15852, prod_mem_lem_180 hD, abs_prod_lt_lem hI f hD]

end Corollaries.ConductorCount
