module

public import Proofs.Prime.PrimeLogFinsupp

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs4796

theorem log_sum_le_lem_75 (s : Finset Nat.Primes) (u : ℤ) :
    ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ ≤ Real.log |(u : ℝ)| := by
  simp only [mul_comm _ (Real.log _)]
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (log_lem u)

theorem log_sum_eq_of_finset_lem_7 {s : Finset Nat.Primes} {u : ℤ} (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) :
    ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ = Real.log |(u : ℝ)| := by
  simp only [mul_comm _ (Real.log _)]
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (log_lem u)
  rw [padicValInt.eq_zero_of_not_dvd (mt (hs ℓ) hℓ), Nat.cast_zero, mul_zero]

theorem aux_lem_31494 {u : ℤ} (hu : u ≠ 0) : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
  ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun _ hℓ =>
    Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)

theorem aux_le_lem_8941 (ℓ : Nat.Primes) {u u' D : ℤ} (hD : D ≠ 0) (h : ∀ m, m ∣ u → m ∣ u' → m ∣ D)
    (le : padicValInt ℓ u ≤ padicValInt ℓ u') : padicValInt ℓ u ≤ padicValInt ℓ D := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  exact ((padicValInt_dvd_iff _ D).1 (h _ (padicValInt_dvd u) ((padicValInt_dvd_iff _ u').2 (.inr le)))).resolve_left hD

theorem sum_lem_126 {k : ℕ} {u : Fin k → ℤ} (hu : ∀ v, u v ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (h : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ B ∧ ∀ m, m ∣ u v → m ∣ u w → m ∣ D) :
    ∃ 𝔓 𝔔 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Disjoint (𝔓 v) (𝔔 v) ∧ (∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u v ↔ ℓ ∈ 𝔓 v ∨ ℓ ∈ 𝔔 v) ∧
      ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (u v) * Real.log ℓ ≤ k * B := by
  rcases isEmpty_or_nonempty (Fin k) with _ | _
  · exact ⟨isEmptyElim, isEmptyElim, fun v => isEmptyElim v, isEmptyElim⟩
  choose a ha using fun ℓ : Nat.Primes => Finite.exists_max fun v => padicValInt ℓ (u v)
  refine ⟨fun v => {ℓ ∈ (aux_lem_31494 (hu v)).toFinset | a ℓ = v}, fun v => {ℓ ∈ (aux_lem_31494 (hu v)).toFinset | a ℓ ≠ v},
    fun v w hvw => ?_, fun v => ⟨Finset.disjoint_filter_filter_not _ _ _, fun ℓ => ?_, ?_⟩⟩
  · exact Finset.disjoint_left.2 fun ℓ h h' => hvw ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2)
  · simp [← and_or_left, em]
  · rw [← Finset.sum_fiberwise _ a]
    refine (Finset.sum_le_card_nsmul _ _ B fun w _ => ?_).trans_eq (by simp)
    rcases eq_or_ne v w with rfl | hvw
    · rwa [Finset.sum_eq_zero fun ℓ hℓ => ?_]
      exact absurd (Finset.mem_filter.1 hℓ).2 (Finset.mem_filter.1 (Finset.mem_filter.1 hℓ).1).2
    · obtain ⟨D, hD, le, dvd⟩ := h hvw
      refine (Finset.sum_le_sum fun ℓ hℓ => ?_).trans ((log_sum_le_lem_75 _ D).trans le)
      have := aux_le_lem_8941 ℓ hD dvd ((Finset.mem_filter.1 hℓ).2 ▸ ha ℓ v)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (Real.log_natCast_nonneg _)

theorem aux_lem_20063 {a b a' b' m : ℤ} {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (h : m ∣ a * p.1 + b * p.2)
    (h' : m ∣ a' * p.1 + b' * p.2) : m ∣ a * b' - b * a' := by
  obtain ⟨x, y, hxy⟩ := hp
  have e : a * b' - b * a' = (a * p.1 + b * p.2) * (x * b' - y * a') + (a' * p.1 + b' * p.2) * (y * a - x * b) := by
    linear_combination (b * a' - a * b') * hxy
  exact e ▸ (h.mul_right _).add (h'.mul_right _)

end AuxNs4796
end aux_sym_4249
