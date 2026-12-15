module
public import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace WittSubspaceNs838

theorem log_sum_le_of_prime_lem_58 (s : Finset Nat.Primes) (u : ℤ) :
    ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ ≤ Real.log |(u : ℝ)| :=
  sum_le_hasSum s (fun ℓ _ => by positivity)
    (by simpa only [mul_comm (Real.log _)] using padic_val_has_sum_log_eq_lem u)

theorem log_sum_mem_of_prime_lem_4 {s : Finset Nat.Primes} {u : ℤ}
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) :
    ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ = Real.log |(u : ℝ)| :=
  (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by
    simp [padicValInt.eq_zero_of_not_dvd fun hd => hℓ (hs ℓ hd)]).unique
    (by simpa only [mul_comm (Real.log _)] using padic_val_has_sum_log_eq_lem u)

theorem padic_val_prime_abs_ne_zero_lem_2 {u : ℤ} (hu : u ≠ 0) : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
  ((Set.finite_le_nat u.natAbs).preimage Subtype.val_injective.injOn).subset fun _ hℓ =>
    Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)

theorem padic_val_le_of_prime_lem_10 (ℓ : Nat.Primes) {u u' D : ℤ} (hD : D ≠ 0)
    (h : ∀ m, m ∣ u → m ∣ u' → m ∣ D)
    (le : padicValInt ℓ u ≤ padicValInt ℓ u') : padicValInt ℓ u ≤ padicValInt ℓ D := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  exact ((padicValInt_dvd_iff _ _).1
    (h _ (padicValInt_dvd _) ((padicValInt_dvd_iff _ _).2 (.inr le)))).resolve_left hD

theorem log_prime_le_of_coprime_lem {k : ℕ} {u : Fin k → ℤ} (hu : ∀ v, u v ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (h : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ B ∧
      ∀ m, m ∣ u v → m ∣ u w → m ∣ D) :
    ∃ 𝔓 𝔔 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Disjoint (𝔓 v) (𝔔 v) ∧ (∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u v ↔ ℓ ∈ 𝔓 v ∨ ℓ ∈ 𝔔 v) ∧
      ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (u v) * Real.log ℓ ≤ k * B := by
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨fun _ => ∅, fun _ => ∅, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  choose a ha using fun ℓ : Nat.Primes => Finite.exists_max fun v => padicValInt ℓ (u v)
  let P : Fin k → Finset Nat.Primes := fun v => (padic_val_prime_abs_ne_zero_lem_2 (hu v)).toFinset
  refine ⟨fun v => (P v).filter (a · = v), fun v => (P v).filter (a · ≠ v),
    fun v w hvw => Finset.disjoint_left.2 fun ℓ core_arithmetic_eq_lem_15176 hw => hvw ((Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2.symm.trans
      (Finset.mem_filter.1 hw).2), fun v => ⟨Finset.disjoint_filter.2 fun _ _ h₁ h₂ => h₂ h₁,
    fun ℓ => by
      simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      tauto, ?_⟩⟩
  rw [← Finset.sum_fiberwise (s := (P v).filter (a · ≠ v)) (g := a)]
  refine (Finset.sum_le_sum fun w _ => ?_).trans (b := ∑ _w : Fin k, B) (by simp)
  rcases eq_or_ne w v with rfl | hwv
  · simpa [Finset.filter_filter] using hB
  obtain ⟨D, hD, h_step_hyp_40508, h_step_hyp_3686⟩ := h hwv.symm
  refine (Finset.sum_le_sum fun ℓ hℓ => ?_).trans ((log_sum_le_of_prime_lem_58 _ D).trans h_step_hyp_40508)
  gcongr
  exact padic_val_le_of_prime_lem_10 ℓ hD h_step_hyp_3686 ((Finset.mem_filter.1 hℓ).2 ▸ ha ℓ v)

theorem witt_subspace_dvd_of_coprime_lem {a b a' b' m : ℤ} {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (h : m ∣ a * p.1 + b * p.2)
    (h' : m ∣ a' * p.1 + b' * p.2) : m ∣ a * b' - b * a' := by
  obtain ⟨x, y, hxy⟩ := hp
  rw [show a * b' - b * a' =
      (a * p.1 + b * p.2) * (x * b' - y * a') + (a' * p.1 + b' * p.2) * (y * a - x * b) by
    linear_combination (-(a * b' - b * a')) * hxy]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)

end WittSubspaceNs838
end PlacedTensorLiouville
