module

public import Proofs.Polynomial.PolyMatrixIdealLe

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs5681

open aux_sym_4249

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_decl_49 (T : aux_sym_223) (S : T.Sub ι) (r : ℕ → Matrix κ ι ℤ) : ℕ → T.Sub ι
  | 0 => S
  | t + 1 => aux_decl_49 T S r t ⊓ AuxStruct26.Sub.aux_sym_254 (r t) ⊥

theorem mem_of_matrix_lem_25 (T : aux_sym_223) {S : T.Sub ι} (hS : S ∈ T.C ι) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    aux_decl_49 T S r t ∈ T.C ι := by
  induction t with
  | zero => exact hS
  | succ t ih => exact T.aux_sym_1331 (r t) (aux_decl_49 T S r t) ih ⊥ (T.bot_mem' κ)

theorem aux_lem_118 (T : aux_sym_223) {S S' : T.Sub ι} (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    aux_decl_49 T S' r t ≤ aux_decl_49 T S r t := by
  induction t with
  | zero => exact h
  | succ t ih => exact inf_le_inf_right _ ih

theorem finset_sum_eq_of_matrix_lem_5 (T : aux_sym_223) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((aux_decl_49 T S r t).map (r t)) ((aux_decl_49 T S' r t).map (r t)) +
      T.rel (aux_decl_49 T S r n) (aux_decl_49 T S' r n) = T.rel S S' := by
  induction n with
  | zero => simp [aux_decl_49]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    exact (eq_of_matrix_lem_835 T (mem_of_matrix_lem_25 T hS r n) (mem_of_matrix_lem_25 T hS' r n) (aux_lem_118 T h r n) (r n)).symm

theorem finset_sum_le_of_matrix_lem (T : aux_sym_223) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((aux_decl_49 T S r t).map (r t)) ((aux_decl_49 T S' r t).map (r t)) ≤
      T.rel S S' := by
  rw [← finset_sum_eq_of_matrix_lem_5 T hS hS' h r n]
  exact le_self_add

end aux_sym_10207.aux_sym_4778.AuxNs5681
