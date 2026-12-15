module

public import Proofs.CoreArithmetic.HeightsTendstoLogEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
namespace ConvexMeasureNs30

theorem prime_iff_lem {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ coreArithmeticDef_100 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem log_sum_mem_of_prime_lem_2 (ℓ : Nat.Primes) : coreArithmeticDef_100 ℓ = {ℓ} := by
  ext val_fld_2370
  rw [prime_iff_lem, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem log_sum_mem_lem_30 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem prime_coprime_prod_mem_lem_2 {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

abbrev tendstoDef_8 (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.PolynomialRingsNs1702 :=
  fun i ℓ => (S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_prop_lem_28 {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {x z : S.X} {y y'} (hy : S.CoreArithmeticNs42 y x.1)
    (hy' : S.CoreArithmeticNs42 y' z.1) : Tendsto (S.logSumDef_10 u (S.tendstoDef_8 u y) (S.tendstoDef_8 u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.norm_iff_lem (.fin u)).ν x) ((S.norm_iff_lem (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.convex_measure_eq_lem_6150 h).prop_fld_658 x y hy
  obtain ⟨b', e'⟩ := (S.convex_measure_eq_lem_6150 h).prop_fld_658 z y' hy'
  rw [e, e']
  exact (S.convex_measure_eq_lem_6150 h).tensor_liouville_eq_lem_822 _ _ b b'

theorem log_sum_mem_lem_8 {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logSumDef_10 u (S.tendstoDef_8 u y) (S.tendstoDef_8 u y') i =
      (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * dist ((S.A.pl ℓ).nu_2 (y i)) ((S.A.pl ℓ).nu_2 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [logSumDef_10]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [tendstoDef_8, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (prime_iff_lem.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem core_arithmetic_le_of_prime_lem_88 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_prime_hyp : Nat.Primes} (hP : P i = h_prime_hyp) (matrixDef_882 : ∀ ℓ ∈ coreArithmeticDef_100 (u i),
      dist ((S.A.pl ℓ).nu_2 (y i)) ((S.A.pl ℓ).nu_2 (y' i)) ≤ dist ((S.A.pl h_prime_hyp).nu_2 (y i)) ((S.A.pl h_prime_hyp).nu_2 (y' i))) :
    S.logSumDef_10 u (S.tendstoDef_8 u y) (S.tendstoDef_8 u y') i ≤ S.logSumDef_10 P (S.tendstoDef_8 P y) (S.tendstoDef_8 P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log h_prime_hyp := Real.log_pos (by exact_mod_cast h_prime_hyp.2.one_lt)
  rw [S.log_sum_mem_lem_8 h, S.log_sum_mem_lem_8 (hP ▸ h_prime_hyp.2.squarefree), hP, log_sum_mem_of_prime_lem_2, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← log_sum_mem_lem_30 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (matrixDef_882 ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem core_arithmetic_eq_of_prime_lem_58 {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ coreArithmeticDef_100 (u i)) : (CoreArithmeticNs226.fin fun i => (ℓ i : ℕ)).ConvexMeasureSitesNs2 R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [CoreArithmeticNs226.u, IsAbelianHeightsLePred24, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (prime_iff_lem.1 mem)

theorem core_arithmetic_eventually_lem_22 {u : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.norm_iff_lem (.fin u)).ν x) ((S.norm_iff_lem (.fin u)).ν z) ≤
        dist ((S.norm_iff_lem (.fin P)).ν x) ((S.norm_iff_lem (.fin P)).ν z) := by
  have pick : ∀ i, ∃ h_prime_hyp : Nat.Primes, 2 ≤ u i → h_prime_hyp ∈ coreArithmeticDef_100 (u i) ∧ ∀ ℓ ∈ coreArithmeticDef_100 (u i),
      dist ((S.A.pl ℓ).nu_2 (S.rep x i)) ((S.A.pl ℓ).nu_2 (S.rep z i)) ≤
        dist ((S.A.pl h_prime_hyp).nu_2 (S.rep x i)) ((S.A.pl h_prime_hyp).nu_2 (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨h_prime_hyp, h₀⟩ := (coreArithmeticDef_100 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).nu_2 (S.rep x i)) ((S.A.pl ℓ).nu_2 (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, prime_iff_lem.2 hp⟩
      exact ⟨h_prime_hyp, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ coreArithmeticDef_100 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => prime_iff_lem.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendsto_prop_lem_28 h (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z))
    (S.tendsto_prop_lem_28 (core_arithmetic_eq_of_prime_lem_58 h mem) (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z)) ?_)
  exact h.1.mono fun i hi => S.core_arithmetic_le_of_prime_lem_88 (sq i) hi rfl (hℓ i hi).2

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
