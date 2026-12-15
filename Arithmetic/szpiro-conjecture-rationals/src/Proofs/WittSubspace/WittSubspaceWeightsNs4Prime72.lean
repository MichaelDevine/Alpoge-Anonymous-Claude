module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

def primeDef_72 {n : ℕ} (p : n.primeFactors) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

def IsPrimeIffPred6 (v : ℤ) : Finset Nat.Primes :=
  v.natAbs.primeFactors.attach.map
    ⟨primeDef_72, fun _ _ h => Subtype.ext (congrArg Subtype.val h :)⟩

theorem witt_subspace_iff_of_prime_lem_4 {v : ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) (q : Nat.Primes) :
    q ∈ IsPrimeIffPred6 v ↔ ((q : ℕ) : ℤ) ∣ v := by
  rw [IsPrimeIffPred6, Finset.mem_map, Int.natCast_dvd]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Nat.dvd_of_mem_primeFactors p.2
  · intro h
    exact ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, Int.natAbs_ne_zero.2 core_arithmetic_eq_lem_15176⟩⟩,
      Finset.mem_attach _ _, rfl⟩

theorem sum_mem_lem_648 (v : ℤ) (g : ℕ → ℝ) :
    ∑ q ∈ IsPrimeIffPred6 v, g q = ∑ n ∈ v.natAbs.primeFactors, g n := by
  rw [IsPrimeIffPred6, Finset.sum_map]
  exact Finset.sum_attach _ _

theorem padic_val_log_sum_mem_lem_6 {v : ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∑ q ∈ IsPrimeIffPred6 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = artinGaloisDef v := by
  have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs core_arithmetic_eq_lem_15176
  have h2 : ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h3 : artinGaloisDef v = ∑ n ∈ v.natAbs.primeFactors, (v.natAbs.factorization n : ℝ) * Real.log n := by
    rw [artinGaloisDef, max_eq_right h1, ← h2, Real.log_nat_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [h3, sum_mem_lem_648 v fun n => (padicValInt n v : ℝ) * Real.log n]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hn), padicValInt]

def primeDef_10 {φ : Type} [DecidableEq φ] (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (matrix_linear_eq_lem_6312 : Nat.Primes → ℕ) (f : φ) : ℕ :=
  ∏ q ∈ Ps.filter (fun q => cls q = f), (q : ℕ) ^ matrix_linear_eq_lem_6312 q

variable {φ : Type} [DecidableEq φ]

theorem witt_subspace_lt_of_prime_lem_8 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (matrix_linear_eq_lem_6312 : Nat.Primes → ℕ)
    (f : φ) : 0 < primeDef_10 Ps cls matrix_linear_eq_lem_6312 f :=
  Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem log_sum_mem_of_prime_lem_6 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (matrix_linear_eq_lem_6312 : Nat.Primes → ℕ)
    (f : φ) : Real.log (primeDef_10 Ps cls matrix_linear_eq_lem_6312 f) =
      ∑ q ∈ Ps.filter (fun q => cls q = f), (matrix_linear_eq_lem_6312 q : ℝ) * Real.log (q : ℕ) := by
  rw [primeDef_10, Nat.cast_prod,
    Real.log_prod fun q _ => by exact_mod_cast (pow_pos q.2.pos (matrix_linear_eq_lem_6312 q)).ne']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

theorem log_le_of_padic_val_prime_lem {v : ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) (cls : Nat.Primes → φ) {matrix_linear_eq_lem_6312 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrix_linear_eq_lem_6312 q ≤ 2 * padicValInt q v) (f : φ) :
    Real.log (primeDef_10 (IsPrimeIffPred6 v) cls matrix_linear_eq_lem_6312 f) ≤ 2 * artinGaloisDef v := by
  have diff_on_diff_exists_lem_8 : ∀ q : Nat.Primes, 0 ≤ Real.log (q : ℕ) := fun q =>
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [log_sum_mem_of_prime_lem_6, ← padic_val_log_sum_mem_lem_6 core_arithmetic_eq_lem_15176, Finset.mul_sum]
  calc ∑ q ∈ (IsPrimeIffPred6 v).filter (fun q => cls q = f), (matrix_linear_eq_lem_6312 q : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ (IsPrimeIffPred6 v).filter (fun q => cls q = f),
          2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := hk q ((witt_subspace_iff_of_prime_lem_4 core_arithmetic_eq_lem_15176 q).1 (Finset.mem_filter.1 hq).1)
        have h' : (matrix_linear_eq_lem_6312 q : ℝ) ≤ 2 * padicValInt q v := by exact_mod_cast h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (diff_on_diff_exists_lem_8 q)
    _ ≤ ∑ q ∈ IsPrimeIffPred6 v, 2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (diff_on_diff_exists_lem_8 q))

theorem padic_val_eq_of_prime_lem (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (matrix_linear_eq_lem_6312 : Nat.Primes → ℕ) {q : Nat.Primes} (hq : q ∈ Ps) :
    padicValNat q (primeDef_10 Ps cls matrix_linear_eq_lem_6312 (cls q)) = matrix_linear_eq_lem_6312 q := by
  rw [← Nat.factorization_def _ q.2, primeDef_10,
    Nat.factorization_prod fun q' _ => (pow_pos q'.2.pos (matrix_linear_eq_lem_6312 q')).ne', Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [Nat.factorization_pow, q.2.factorization]
  · intro q' _ coeff_ne_zero_of_val_lem
    have h : (q' : ℕ) ≠ q := fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)
    simp [Nat.factorization_pow, q'.2.factorization, h]
  · exact fun h => (h (Finset.mem_filter.2 ⟨hq, rfl⟩)).elim

theorem padic_val_log_iff_of_prime_lem {v : ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) (cls : Nat.Primes → φ) {matrix_linear_eq_lem_6312 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrix_linear_eq_lem_6312 q ≤ 2 * padicValInt q v) :
    (∀ q, q ∈ IsPrimeIffPred6 v ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ IsPrimeIffPred6 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = artinGaloisDef v ∧
    (∀ f, 0 < primeDef_10 (IsPrimeIffPred6 v) cls matrix_linear_eq_lem_6312 f ∧
      Real.log (primeDef_10 (IsPrimeIffPred6 v) cls matrix_linear_eq_lem_6312 f) ≤ 2 * artinGaloisDef v) ∧
    ∀ q ∈ IsPrimeIffPred6 v,
      padicValNat q (primeDef_10 (IsPrimeIffPred6 v) cls matrix_linear_eq_lem_6312 (cls q)) = matrix_linear_eq_lem_6312 q :=
  ⟨witt_subspace_iff_of_prime_lem_4 core_arithmetic_eq_lem_15176, padic_val_log_sum_mem_lem_6 core_arithmetic_eq_lem_15176,
    fun f => ⟨witt_subspace_lt_of_prime_lem_8 _ cls matrix_linear_eq_lem_6312 f, log_le_of_padic_val_prime_lem core_arithmetic_eq_lem_15176 cls hk f⟩,
    fun _ hq => padic_val_eq_of_prime_lem _ cls matrix_linear_eq_lem_6312 hq⟩

theorem convexMeasureDef_76 : PadicValLogPrimeStruct4 := fun _ _ _ cls _ core_arithmetic_eq_lem_15176 hk =>
  ⟨_, _, padic_val_log_iff_of_prime_lem core_arithmetic_eq_lem_15176 cls hk⟩

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
