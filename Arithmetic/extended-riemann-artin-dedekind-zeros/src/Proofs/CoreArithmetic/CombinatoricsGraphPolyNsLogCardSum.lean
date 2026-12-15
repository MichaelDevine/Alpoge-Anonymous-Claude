module

public import Proofs.WittSubspace.CoreArithmeticNs1810WittSubspaceLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2

open PlacedTensorLiouville

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def log_card_sum_le_lem (T : Closed2) (S : T.Sub ι) (r : ℕ → Matrix κ ι ℤ) : ℕ → T.Sub ι
  | 0 => S
  | t + 1 => log_card_sum_le_lem T S r t ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (r t) ⊥

theorem core_arithmetic_mem_of_matrix_lem_30 (T : Closed2) {S : T.Sub ι} (hS : S ∈ T.C ι) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    log_card_sum_le_lem T S r t ∈ T.C ι := by
  induction t with
  | zero => exact hS
  | succ t ih => exact T.convex_measure_prop_of_matrix_lem_4 (r t) (log_card_sum_le_lem T S r t) ih ⊥ (T.bot_mem' κ)

theorem matrix_linear_eq_of_mono_lem (T : Closed2) {S S' : T.Sub ι} (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    log_card_sum_le_lem T S' r t ≤ log_card_sum_le_lem T S r t := by
  induction t with
  | zero => exact h
  | succ t ih => exact inf_le_inf_right _ ih

theorem sum_mem_of_matrix_lem_28 (T : Closed2) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((log_card_sum_le_lem T S r t).map (r t)) ((log_card_sum_le_lem T S' r t).map (r t)) +
      T.rel (log_card_sum_le_lem T S r n) (log_card_sum_le_lem T S' r n) = T.rel S S' := by
  induction n with
  | zero => simp [log_card_sum_le_lem]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    exact (core_arithmetic_eq_of_matrix_lem_782 T (core_arithmetic_mem_of_matrix_lem_30 T hS r n) (core_arithmetic_mem_of_matrix_lem_30 T hS' r n) (matrix_linear_eq_of_mono_lem T h r n) (r n)).symm

theorem sum_le_of_matrix_lem_34 (T : Closed2) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((log_card_sum_le_lem T S r t).map (r t)) ((log_card_sum_le_lem T S' r t).map (r t)) ≤
      T.rel S S' := by
  rw [← sum_mem_of_matrix_lem_28 T hS hS' h r n]
  exact le_self_add

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2
