module
public import Proofs.CoreArithmetic.HeightsTendstoLogEqPart2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
namespace ConvexMeasureNs30

theorem prime_iff_lem {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ coreArithmeticDef_100 m ↔ (ℓ : ℕ) ∈ m.primeFactors :=
  Finset.mem_subtype

theorem log_sum_mem_of_prime_lem_2 (ℓ : Nat.Primes) : coreArithmeticDef_100 ℓ = {ℓ} := by
  ext q
  rw [prime_iff_lem, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩

theorem log_sum_mem_lem_30 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ = Real.log m := by
  have hm : m ≠ 0 := by rintro rfl; exact not_squarefree_zero h
  refine (Finset.sum_subtype_eq_sum_filter (s := m.primeFactors) (fun p : ℕ => Real.log p)).trans ?_
  rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp,
    ← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne',
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

theorem prime_coprime_prod_mem_lem_2 {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ P ∈ s, P.Prime := fun P hP => h P (Finset.mem_insert_of_mem hP)
    have hcop : a.Coprime (∏ P ∈ s, P) := Nat.Coprime.prod_right fun P hP =>
      (Nat.coprime_primes (h a (Finset.mem_insert_self a s)) (hs P hP)).2 fun e => ha (e ▸ hP)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨(h a (Finset.mem_insert_self a s)).prime.squarefree, ih hs⟩

variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

abbrev tendstoDef_8 (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.PolynomialRingsNs1702 :=
  fun i ℓ => (S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_prop_lem_28 {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {x z : S.X} {y y'} (hy : S.CoreArithmeticNs42 y x.1)
    (hy' : S.CoreArithmeticNs42 y' z.1) : Tendsto (S.logSumDef_10 u (S.tendstoDef_8 u y) (S.tendstoDef_8 u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.norm_iff_lem (.fin u)).ν x) ((S.norm_iff_lem (.fin u)).ν z) ^ 2)) := by
  have L := S.convex_measure_eq_lem_6150 h
  obtain ⟨hb, hx⟩ := L.prop_fld_658 x y hy
  obtain ⟨hb', hz⟩ := L.prop_fld_658 z y' hy'
  rw [hx, hz]
  exact L.tensor_liouville_eq_lem_822 _ _ hb hb'

theorem log_sum_mem_lem_8 {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logSumDef_10 u (S.tendstoDef_8 u y) (S.tendstoDef_8 u y') i =
      (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * dist ((S.A.pl ℓ).nu_2 (y i)) ((S.A.pl ℓ).nu_2 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  unfold logSumDef_10 tendstoDef_8
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hf : (u i).factorization ℓ = 1 :=
    Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (prime_iff_lem.1 hℓ))
  simp [hf]

theorem core_arithmetic_le_of_prime_lem_88 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_prime_hyp : Nat.Primes} (hP : P i = h_prime_hyp) (matrixDef_882 : ∀ ℓ ∈ coreArithmeticDef_100 (u i),
      dist ((S.A.pl ℓ).nu_2 (y i)) ((S.A.pl ℓ).nu_2 (y' i)) ≤ dist ((S.A.pl h_prime_hyp).nu_2 (y i)) ((S.A.pl h_prime_hyp).nu_2 (y' i))) :
    S.logSumDef_10 u (S.tendstoDef_8 u y) (S.tendstoDef_8 u y') i ≤ S.logSumDef_10 P (S.tendstoDef_8 P y) (S.tendstoDef_8 P y') i := by
  have hPi : Squarefree (P i) := hP ▸ h_prime_hyp.2.prime.squarefree
  rw [S.log_sum_mem_lem_8 h y y', S.log_sum_mem_lem_8 hPi y y', hP, log_sum_mem_of_prime_lem_2, Finset.sum_singleton]
  have hl : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hl₀ : 0 < Real.log (h_prime_hyp : ℕ) := Real.log_pos (by exact_mod_cast h_prime_hyp.2.one_lt)
  have hsum : ∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * dist ((S.A.pl ℓ).nu_2 (y i)) ((S.A.pl ℓ).nu_2 (y' i)) ^ 2 ≤
      Real.log (u i) * dist ((S.A.pl h_prime_hyp).nu_2 (y i)) ((S.A.pl h_prime_hyp).nu_2 (y' i)) ^ 2 := by
    rw [← log_sum_mem_lem_30 h, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (matrixDef_882 ℓ hℓ) 2) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  calc _ ≤ Real.log (u i) * dist ((S.A.pl h_prime_hyp).nu_2 (y i)) ((S.A.pl h_prime_hyp).nu_2 (y' i)) ^ 2 /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (mul_nonneg hl.le (sq_nonneg _))
    _ = _ := by rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl₀.ne']

theorem core_arithmetic_eq_of_prime_lem_58 {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ coreArithmeticDef_100 (u i)) : (CoreArithmeticNs226.fin fun i => (ℓ i : ℕ)).ConvexMeasureSitesNs2 R := by
  obtain ⟨h2, ⟨C, hC⟩, -⟩ := h
  refine ⟨Filter.Eventually.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun v core_arithmetic_eq_lem_15176 => CoreArithmeticNs226.noConfusion core_arithmetic_eq_lem_15176⟩
  filter_upwards [hC, hℓ, h2] with i hi hl h2i
  have hu : (u i : ℕ) ≠ 0 := by change 2 ≤ u i at h2i; omega
  have hle : (ℓ i : ℕ) ≤ u i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (prime_iff_lem.1 hl))
  change |(((u i : ℕ) : ℤ) : ℝ)| ≤ _ at hi
  change |((((ℓ i : ℕ)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, Nat.abs_cast] at hi ⊢
  exact le_trans (by exact_mod_cast hle) hi

theorem core_arithmetic_eventually_lem_22 {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.norm_iff_lem (.fin u)).ν x) ((S.norm_iff_lem (.fin u)).ν z) ≤
        dist ((S.norm_iff_lem (.fin P)).ν x) ((S.norm_iff_lem (.fin P)).ν z) := by
  have key : ∀ i, ∃ h_prime_hyp : Nat.Primes, (coreArithmeticDef_100 (u i)).Nonempty → h_prime_hyp ∈ coreArithmeticDef_100 (u i) ∧ ∀ ℓ ∈ coreArithmeticDef_100 (u i),
      dist ((S.A.pl ℓ).nu_2 (S.rep x i)) ((S.A.pl ℓ).nu_2 (S.rep z i)) ≤
        dist ((S.A.pl h_prime_hyp).nu_2 (S.rep x i)) ((S.A.pl h_prime_hyp).nu_2 (S.rep z i)) := by
    intro i
    by_cases hs : (coreArithmeticDef_100 (u i)).Nonempty
    · obtain ⟨h_prime_hyp, hm, hmax⟩ := Finset.exists_max_image _
        (fun ℓ : Nat.Primes => dist ((S.A.pl ℓ).nu_2 (S.rep x i)) ((S.A.pl ℓ).nu_2 (S.rep z i))) hs
      exact ⟨h_prime_hyp, fun _ => ⟨hm, hmax⟩⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h' => absurd h' hs⟩
  choose ℓ hℓ using key
  have h2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := h.1
  have coeff_ne_zero_of_val_lem : ∀ᶠ i in (R.U : Filter ℕ), (coreArithmeticDef_100 (u i)).Nonempty := h2.mono fun i hi =>
    ⟨⟨(u i).minFac, Nat.minFac_prime (by omega)⟩,
      prime_iff_lem.2 (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)⟩
  have hmem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ coreArithmeticDef_100 (u i) := coeff_ne_zero_of_val_lem.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, hmem.mono fun i hi => prime_iff_lem.1 hi, ?_⟩
  have hle := le_of_tendsto_of_tendsto (S.tendsto_prop_lem_28 h (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z))
    (S.tendsto_prop_lem_28 (core_arithmetic_eq_of_prime_lem_58 h hmem) (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z)) (by
      filter_upwards [h2, coeff_ne_zero_of_val_lem] with i hi hn
      exact S.core_arithmetic_le_of_prime_lem_88 (sq i) hi rfl (hℓ i hn).2)
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hle

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
