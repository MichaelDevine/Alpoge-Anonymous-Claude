module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace NnrealFinsetNs7
variable (ω : AuxNs26)

theorem sum_eq_of_finset_lem_168 {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  rw [← Finset.sum_subset h (fun P _ hP => ω.supp P hP)]
  exact ω.aux_sym_7409

theorem AuxNs6603.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.AuxNs6603 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.AuxNs6603 ε' Q' := by
  unfold AuxNs26.AuxNs6603 at h ⊢
  rw [Finset.sum_filter] at h ⊢
  refine le_trans (Finset.sum_le_sum fun P hP => ?_) (h.trans hε)
  have h0 := ω.nonneg P
  have h1 := hQ P hP
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem aux_lem_2689 {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.AuxNs6603 0 Q := by
  unfold AuxNs26.AuxNs6603
  rw [Finset.sum_filter]
  refine (Finset.sum_eq_zero fun P hP => ?_).le
  simp [h P hP]

theorem AuxNs6603.aux_decl_400 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.AuxNs6603 ε Q) (h' : ω.AuxNs6603 ε' Q') :
    ω.AuxNs6603 (ε + ε') fun P => Q P ∧ Q' P := by
  unfold AuxNs26.AuxNs6603 at h h' ⊢
  rw [Finset.sum_filter] at h h' ⊢
  have hs := add_le_add h h'
  rw [← Finset.sum_add_distrib] at hs
  refine le_trans (Finset.sum_le_sum fun P _ => ?_) hs
  have h0 := ω.nonneg P
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem mem_of_finset_lem_74 {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.AuxNs6603 (ε i) (Q i)) : ω.AuxNs6603 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact aux_lem_2689 ω fun P _ i hi => by simp at hi
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    refine AuxNs6603.mono ω (AuxNs6603.aux_decl_400 ω (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl fun P _ hP i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hP.1
    · exact hP.2 i hi'

theorem sum_le_lem_401 {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  calc ∑ P ∈ ω.S, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * B :=
        Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h P hP) (ω.nonneg P)
    _ = B := by rw [← Finset.sum_mul, ω.aux_sym_7409, one_mul]

end NnrealFinsetNs7
end aux_sym_9833
