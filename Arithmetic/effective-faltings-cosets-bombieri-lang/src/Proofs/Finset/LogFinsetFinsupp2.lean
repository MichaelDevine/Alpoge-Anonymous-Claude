module
public import Proofs.Galois.GaloisNumberFieldMvpoly6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246

def auxDef_3641 {n : ℕ} (p : n.primeFactors) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

def finsetDef_118 (v : ℤ) : Finset Nat.Primes :=
  v.natAbs.primeFactors.attach.map
    ⟨auxDef_3641, fun _ _ h => Subtype.ext (congrArg Subtype.val h :)⟩

theorem aux_iff_lem_439 {v : ℤ} (aux_sym_6589 : v ≠ 0) (q : Nat.Primes) :
    q ∈ finsetDef_118 v ↔ ((q : ℕ) : ℤ) ∣ v := by
  rw [finsetDef_118, Finset.mem_map, Int.natCast_dvd]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Nat.dvd_of_mem_primeFactors p.2
  · intro h
    exact ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, Int.natAbs_ne_zero.2 aux_sym_6589⟩⟩,
      Finset.mem_attach _ _, rfl⟩

theorem sum_eq_lem_283 (v : ℤ) (g : ℕ → ℝ) :
    ∑ q ∈ finsetDef_118 v, g q = ∑ n ∈ v.natAbs.primeFactors, g n := by
  rw [finsetDef_118, Finset.sum_map]
  exact Finset.sum_attach _ _

theorem log_sum_eq_lem_36 {v : ℤ} (aux_sym_6589 : v ≠ 0) :
    ∑ q ∈ finsetDef_118 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = aux_sym_17 v := by
  have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs aux_sym_6589
  have h2 : ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h3 : aux_sym_17 v = ∑ n ∈ v.natAbs.primeFactors, (v.natAbs.factorization n : ℝ) * Real.log n := by
    rw [aux_sym_17, max_eq_right h1, ← h2, Real.log_nat_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [h3, sum_eq_lem_283 v fun n => (padicValInt n v : ℝ) * Real.log n]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hn), padicValInt]

def finsetProdDef_2 {φ : Type} [DecidableEq φ] (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (aux_sym_5119 : Nat.Primes → ℕ) (f : φ) : ℕ :=
  ∏ q ∈ Ps.filter (fun q => cls q = f), (q : ℕ) ^ aux_sym_5119 q

variable {φ : Type} [DecidableEq φ]

theorem lt_of_finset_lem_18 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (aux_sym_5119 : Nat.Primes → ℕ)
    (f : φ) : 0 < finsetProdDef_2 Ps cls aux_sym_5119 f :=
  Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem log_sum_eq_of_finset_lem_8 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (aux_sym_5119 : Nat.Primes → ℕ)
    (f : φ) : Real.log (finsetProdDef_2 Ps cls aux_sym_5119 f) =
      ∑ q ∈ Ps.filter (fun q => cls q = f), (aux_sym_5119 q : ℝ) * Real.log (q : ℕ) := by
  rw [finsetProdDef_2, Nat.cast_prod,
    Real.log_prod fun q _ => by exact_mod_cast (pow_pos q.2.pos (aux_sym_5119 q)).ne']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

theorem log_le_lem_153 {v : ℤ} (aux_sym_6589 : v ≠ 0) (cls : Nat.Primes → φ) {aux_sym_5119 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → aux_sym_5119 q ≤ 2 * padicValInt q v) (f : φ) :
    Real.log (finsetProdDef_2 (finsetDef_118 v) cls aux_sym_5119 f) ≤ 2 * aux_sym_17 v := by
  have aux_sym_5417 : ∀ q : Nat.Primes, 0 ≤ Real.log (q : ℕ) := fun q =>
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [log_sum_eq_of_finset_lem_8, ← log_sum_eq_lem_36 aux_sym_6589, Finset.mul_sum]
  calc ∑ q ∈ (finsetDef_118 v).filter (fun q => cls q = f), (aux_sym_5119 q : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ (finsetDef_118 v).filter (fun q => cls q = f),
          2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := hk q ((aux_iff_lem_439 aux_sym_6589 q).1 (Finset.mem_filter.1 hq).1)
        have h' : (aux_sym_5119 q : ℝ) ≤ 2 * padicValInt q v := by exact_mod_cast h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (aux_sym_5417 q)
    _ ≤ ∑ q ∈ finsetDef_118 v, 2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (aux_sym_5417 q))

theorem eq_of_finset_lem_31 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (aux_sym_5119 : Nat.Primes → ℕ) {q : Nat.Primes} (hq : q ∈ Ps) :
    padicValNat q (finsetProdDef_2 Ps cls aux_sym_5119 (cls q)) = aux_sym_5119 q := by
  rw [← Nat.factorization_def _ q.2, finsetProdDef_2,
    Nat.factorization_prod fun q' _ => (pow_pos q'.2.pos (aux_sym_5119 q')).ne', Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [Nat.factorization_pow, q.2.factorization]
  · intro q' _ aux_sym_8036
    have h : (q' : ℕ) ≠ q := fun h => aux_sym_8036 (Subtype.ext h)
    simp [Nat.factorization_pow, q'.2.factorization, h]
  · exact fun h => (h (Finset.mem_filter.2 ⟨hq, rfl⟩)).elim

theorem log_sum_iff_lem_2 {v : ℤ} (aux_sym_6589 : v ≠ 0) (cls : Nat.Primes → φ) {aux_sym_5119 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → aux_sym_5119 q ≤ 2 * padicValInt q v) :
    (∀ q, q ∈ finsetDef_118 v ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ finsetDef_118 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = aux_sym_17 v ∧
    (∀ f, 0 < finsetProdDef_2 (finsetDef_118 v) cls aux_sym_5119 f ∧
      Real.log (finsetProdDef_2 (finsetDef_118 v) cls aux_sym_5119 f) ≤ 2 * aux_sym_17 v) ∧
    ∀ q ∈ finsetDef_118 v,
      padicValNat q (finsetProdDef_2 (finsetDef_118 v) cls aux_sym_5119 (cls q)) = aux_sym_5119 q :=
  ⟨aux_iff_lem_439 aux_sym_6589, log_sum_eq_lem_36 aux_sym_6589,
    fun f => ⟨lt_of_finset_lem_18 _ cls aux_sym_5119 f, log_le_lem_153 aux_sym_6589 cls hk f⟩,
    fun _ hq => eq_of_finset_lem_31 _ cls aux_sym_5119 hq⟩

theorem aux_decl_480 : logFinsetSumDef_21 := fun _ _ _ cls _ aux_sym_6589 hk =>
  ⟨_, _, log_sum_iff_lem_2 aux_sym_6589 cls hk⟩

end aux_sym_5167.aux_sym_10678.AuxNs5246
