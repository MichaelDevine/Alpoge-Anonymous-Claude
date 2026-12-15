module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace CoreArithmeticNs2068
variable (ω : ConvexMeasureNs10)

theorem prime_sum_le_lem_28 {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  rw [← Finset.sum_subset h (fun P _ hP => ω.supp P hP)]
  exact ω.artin_galois_eq_of_sum_lem_26

theorem ConvexMeasureNs2124.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.ConvexMeasureNs2124 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.ConvexMeasureNs2124 ε' Q' := by
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h ⊢
  rw [Finset.sum_filter] at h ⊢
  refine le_trans (Finset.sum_le_sum fun P hP => ?_) (h.trans hε)
  have h0 := ω.nonneg P
  have h1 := hQ P hP
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem matrix_linear_eq_lem_1110 {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.ConvexMeasureNs2124 0 Q := by
  unfold ConvexMeasureNs10.ConvexMeasureNs2124
  rw [Finset.sum_filter]
  refine (Finset.sum_eq_zero fun P hP => ?_).le
  simp [h P hP]

theorem ConvexMeasureNs2124.core_arithmetic_eq_lem_264 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.ConvexMeasureNs2124 ε Q) (h' : ω.ConvexMeasureNs2124 ε' Q') :
    ω.ConvexMeasureNs2124 (ε + ε') fun P => Q P ∧ Q' P := by
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h h' ⊢
  rw [Finset.sum_filter] at h h' ⊢
  have hs := add_le_add h h'
  rw [← Finset.sum_add_distrib] at hs
  refine le_trans (Finset.sum_le_sum fun P _ => ?_) hs
  have h0 := ω.nonneg P
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem matrix_linear_mem_lem_1724 {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.ConvexMeasureNs2124 (ε i) (Q i)) : ω.ConvexMeasureNs2124 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact matrix_linear_eq_lem_1110 ω fun P _ i hi => by simp at hi
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    refine ConvexMeasureNs2124.mono ω (ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl fun P _ hP i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hP.1
    · exact hP.2 i hi'

theorem log_prime_sum_iff_lem_4 {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  calc ∑ P ∈ ω.S, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * B :=
        Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h P hP) (ω.nonneg P)
    _ = B := by rw [← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul]

end CoreArithmeticNs2068
end AnalyticZeroFree
