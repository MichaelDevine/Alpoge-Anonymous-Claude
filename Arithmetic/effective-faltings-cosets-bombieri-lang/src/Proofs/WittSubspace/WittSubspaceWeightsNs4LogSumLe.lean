module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

theorem log_sum_le_lem_32 (n : ℕ) (S : Finset ℕ) :
    ∑ q ∈ S, (n.factorization q : ℝ) * Real.log q ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have h0 : ∀ q : ℕ, 0 ≤ (n.factorization q : ℝ) * Real.log q := fun q =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  calc ∑ q ∈ S, (n.factorization q : ℝ) * Real.log q
      = ∑ q ∈ S ∩ n.factorization.support, (n.factorization q : ℝ) * Real.log q := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro q h_mem_hyp_2486 hq
        have hz : n.factorization q = 0 := by
          by_contra h
          exact hq (Finset.mem_inter.mpr ⟨h_mem_hyp_2486, Finsupp.mem_support_iff.mpr h⟩)
        simp [hz]
    _ ≤ ∑ q ∈ n.factorization.support, (n.factorization q : ℝ) * Real.log q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun q _ _ => h0 q)

theorem padic_val_log_le_of_prime_lem_8 (v : ℤ) (P : Finset Nat.Primes) :
    ∑ q ∈ P, (padicValInt q v : ℝ) * Real.log (q : ℕ) ≤ Real.log v.natAbs := by
  have h := log_sum_le_lem_32 v.natAbs (P.map ⟨(↑), Subtype.coe_injective⟩)
  rw [Finset.sum_map] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) h
  change ((padicValNat q v.natAbs : ℕ) : ℝ) * Real.log (q : ℕ) =
    ((v.natAbs.factorization (q : ℕ) : ℕ) : ℝ) * Real.log (q : ℕ)
  rw [Nat.factorization_def _ q.2]

theorem log_sum_le_of_padic_val_prime_lem (v : ℤ) (A : ℕ) (hA : 0 < A) (P : Finset Nat.Primes)
    (hP : ∀ q ∈ P, A < padicValInt q v) :
    ∑ q ∈ P, Real.log (q : ℕ) ≤ Real.log v.natAbs / A := by
  have hA' : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  rw [le_div_iff₀ hA', Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (padic_val_log_le_of_prime_lem_8 v P)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hP q hq).le) (Real.log_natCast_nonneg _)

theorem log_sum_le_of_prime_lem_42 (E : ℤ) (hE : E ≠ 0) (P : Finset Nat.Primes)
    (hP : ∀ q ∈ P, ((q : ℕ) : ℤ) ∣ E) :
    ∑ q ∈ P, Real.log (q : ℕ) ≤ Real.log E.natAbs := by
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (padic_val_log_le_of_prime_lem_8 E P)
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hd : (q : ℕ) ∣ E.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr (hP q hq)
  have h1 : 1 ≤ padicValNat q E.natAbs := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hE) hd
  show Real.log (q : ℕ) ≤ ((padicValNat q E.natAbs : ℕ) : ℝ) * Real.log (q : ℕ)
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast h1)

theorem log_sum_le_of_prime_lem_16 (δ : ℕ) (P : Finset Nat.Primes) (hP : ∀ q ∈ P, (q : ℕ) ≤ δ) :
    ∑ q ∈ P, Real.log (q : ℕ) ≤ (δ : ℝ) ^ 2 := by
  have hcard : P.card ≤ δ := by
    have h := Finset.card_le_card_of_injOn (fun q : Nat.Primes => (q : ℕ)) (s := P) (t := Finset.Icc 1 δ)
      (by intro q hq; exact Finset.mem_Icc.mpr ⟨q.2.one_lt.le, hP q hq⟩)
      (by intro a _ b _ h; exact Subtype.ext h)
    simpa using h
  have hq : ∀ q ∈ P, Real.log (q : ℕ) ≤ δ := fun q hq => by
    have hpos : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.mpr q.2.pos
    have := Real.log_le_sub_one_of_pos hpos
    have : ((q : ℕ) : ℝ) ≤ δ := by exact_mod_cast hP q hq
    linarith
  calc ∑ q ∈ P, Real.log (q : ℕ) ≤ ∑ _q ∈ P, (δ : ℝ) := Finset.sum_le_sum hq
    _ = P.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ δ * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    _ = (δ : ℝ) ^ 2 := by ring

theorem log_abs_le_lem_186 (v : ℤ) : Real.log v.natAbs ≤ artinGaloisDef v := by
  unfold artinGaloisDef
  rcases eq_or_ne v 0 with rfl | core_arithmetic_eq_lem_15176
  · simp
  · refine Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr core_arithmetic_eq_lem_15176)) ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_max_right _ _

theorem witt_subspace_eq_lem_3428 : IsPadicValLogPrimeNeZeroPred4 := by
  classical
  intro v E A δ Ps h_ne_zero_hyp_954 hE hA hPs
  have h1 := log_sum_le_of_padic_val_prime_lem v A hA (Ps.filter fun q => A < padicValInt q v)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have h2 := log_sum_le_of_prime_lem_42 E hE (Ps.filter fun q => ((q : ℕ) : ℤ) ∣ E)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have h3 := log_sum_le_of_prime_lem_16 δ (Ps.filter fun q => (q : ℕ) ≤ δ) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hsplit : ∑ q ∈ Ps, Real.log (q : ℕ) ≤
      ∑ q ∈ Ps.filter (fun q : Nat.Primes => A < padicValInt q v), Real.log (q : ℕ) +
      ∑ q ∈ Ps.filter (fun q : Nat.Primes => ((q : ℕ) : ℤ) ∣ E), Real.log (q : ℕ) +
      ∑ q ∈ Ps.filter (fun q : Nat.Primes => (q : ℕ) ≤ δ), Real.log (q : ℕ) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have h0 : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
    rcases hPs q hq with h | h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith
  calc ∑ q ∈ Ps, Real.log (q : ℕ)
      ≤ Real.log v.natAbs / A + Real.log E.natAbs + (δ : ℝ) ^ 2 := by linarith
    _ ≤ artinGaloisDef v / A + artinGaloisDef E + δ ^ 2 := by
        push_cast
        gcongr <;> exact log_abs_le_lem_186 _

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
