module

public import Proofs.Measure.MeasureMvpolyPoly3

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
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem finset_sum_eq_lem_132 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem aux_eq_lem_7361 {x : M.F} {R : ℕ} (h : AuxNs2652 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem sum_eq_lem_649 {x : M.F} {c : ℕ} (h : AuxNs2652 x c) :
    ∑ j ∈ Finset.range (2 * c), (M.aux_sym_127 - aux_sym_6360 (x.step (c - j))) = aux_decl_680 x c := by
  rw [Finset.sum_sub_distrib, ← h.aux_sym_5814, aux_decl_680]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem finset_sum_eq_lem_60 {x : M.F} {c : ℕ} (h : AuxNs2652 x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.aux_sym_127 - aux_sym_6360 (x.step (c - j))) = aux_decl_620 x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * aux_sym_6360 (x.step (c - j)) =
      (2 * c - 1) * (x.aux_sym_181 + c * M.aux_sym_127) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * aux_sym_6360 (x.step (c - j)) := by
    rw [h.aux_sym_5814, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [aux_decl_620, h.aux_sym_9005, e, finset_sum_eq_lem_132]
  push_cast
  ring

theorem aux_lem_23228 {x : M.F} {c : ℕ} (h : AuxNs2652 x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.aux_sym_127 - aux_sym_6360 (x.step (c - j))) =
      q * aux_decl_680 x c - aux_decl_620 x c := by
  rw [finset_sum_eq_lem_66, ← sum_eq_lem_649 h, ← finset_sum_eq_lem_60 h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [aux_eq_lem_7361 h (by linarith), aux_sym_3844.aux_sym_127, sub_self, mul_zero]

end AuxNs1156
end aux_sym_4249.aux_sym_1256
