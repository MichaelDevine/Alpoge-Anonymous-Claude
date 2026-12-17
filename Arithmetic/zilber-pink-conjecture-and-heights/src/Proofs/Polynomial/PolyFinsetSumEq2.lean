module
public import Proofs.Measure.MeasureMvpolyPoly20

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs1156
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem finset_sum_eq_lem_66 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j => by push_cast; ring
    simp_rw [Finset.sum_range_succ (fun d => ∑ j ∈ Finset.range (d + 1), a j), ih, e, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem finset_sum_eq_lem_132 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem aux_eq_lem_7361 {x : M.F} {R : ℕ} (h : AuxNs2652 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

theorem sum_eq_lem_649 {x : M.F} {c : ℕ} (h : AuxNs2652 x c) :
    ∑ j ∈ Finset.range (2 * c), (M.aux_sym_127 - aux_sym_6360 (x.step (c - j))) = aux_decl_680 x c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h.aux_sym_5814]
  delta aux_decl_680; push_cast; ring

theorem finset_sum_eq_lem_60 {x : M.F} {c : ℕ} (h : AuxNs2652 x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.aux_sym_127 - aux_sym_6360 (x.step (c - j))) = aux_decl_620 x c := by
  have h2 := h.aux_sym_9005
  have h4 : ∑ i ∈ Finset.range (2 * c), (2 * (c - i : ℝ) - 1) * aux_sym_6360 (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ Finset.range (2 * c), aux_sym_6360 (x.step (c - i)) -
        2 * ∑ i ∈ Finset.range (2 * c), (i : ℝ) * aux_sym_6360 (x.step (c - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, finset_sum_eq_lem_132]
  delta aux_decl_620; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.aux_sym_5814

theorem aux_lem_23228 {x : M.F} {c : ℕ} (h : AuxNs2652 x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.aux_sym_127 - aux_sym_6360 (x.step (c - j))) =
      q * aux_decl_680 x c - aux_decl_620 x c := by
  have hz : ∀ j ∈ Finset.Ico (2 * c) q, ((q : ℝ) - j) * (M.aux_sym_127 - aux_sym_6360 (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [aux_eq_lem_7361 h (by linarith)]
    simp only [aux_sym_3844.aux_sym_127, sub_self, mul_zero]
  rw [finset_sum_eq_lem_66, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eq_lem_649 h, finset_sum_eq_lem_60 h]

end AuxNs1156
end aux_sym_4249.aux_sym_1256
