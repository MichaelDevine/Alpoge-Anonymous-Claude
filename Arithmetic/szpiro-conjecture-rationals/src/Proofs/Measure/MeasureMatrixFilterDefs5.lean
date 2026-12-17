module

public import Proofs.Measure.MeasureMatrixFilter9
import Proofs.Matrix.MatrixEnnrealNnreal5

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable {A : aux_sym_279}

structure AuxNs23 (A : aux_sym_279) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.AuxNs457 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.aux_decl_72
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  fld_2491 : aux_decl_290 e (aux_decl_764 (aux_decl_764 (aux_sym_8652 (aux_sym_4418 g S)) (flat (aux_sym_4418 g S))) (aux_sym_10033.aux_sym_3244 U)) = aux_decl_764 S T

namespace AuxNs23
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : AuxNs23 A ι κ₁ κ₂ μ θ)
def aux_sym_5421 : ℝ := A.aux_sym_358 c.g c.S + A.aux_sym_358 (aux_sym_2340 κ₁ κ₂) (aux_sym_4418 c.g c.S) - aux_sym_3844.aux_sym_6360 c.S * c.r - matrixLogFinsetDef c.g -
  ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (c.U j))
theorem aux_decl_82 (q N : ℕ) {α s : ℝ} (h : A.AuxNs4499 (aux_sym_5050 N c.S) (α - c.r) s) :
    A.AuxNs4499 (aux_sym_5050 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * aux_sym_3844.aux_sym_6360 c.S) + q * (s - N * ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (c.U j))) +
        (q + 1) * N * (A.aux_sym_358 c.g c.S + A.aux_sym_358 (aux_sym_2340 κ₁ κ₂) (aux_sym_4418 c.g c.S) - matrixLogFinsetDef c.g)) := by
  have hw : A.AuxNs457 (aux_sym_4418 c.g c.S) := of_matrix_lem_316 _ c.word
  have hl := (AuxNs4840.aux_eq_lem_12018 (aux_sym_4418 c.g c.S)).trans (AuxNs4840.eq_of_matrix_lem_280 c.inj c.S)
  have hmid := AuxNs4840.sum_lem_187 c.steps ⟨c.e, c.fld_2491⟩ hl N h
  rw [← AuxNs4840.aux_eq_lem_8322, ← AuxNs4840.aux_eq_lem_8847] at hmid
  have h_step_8722 := AuxNs4840.aux_lem_26388 (AuxNs4840.aux_lem_15780 N hw) hmid q
  rw [AuxNs4840.aux_eq_lem_11836 N hw, ← (AuxNs4840.aux_lem_2640 N _).aux_sym_9251, AuxNs4840.aux_eq_lem_15610, AuxNs4840.eq_of_matrix_lem_280 c.inj] at h_step_8722
  have e := ((AuxNs4840.aux_lem_2640 N (aux_sym_4418 c.g c.S)).symm.aux_sym_5050 (q + 1)).trans (AuxNs4840.aux_lem_21995 _ _ _)
  refine (AuxNs4840.of_matrix_log_lem c.inj c.word c.bound _ (e.aux_lem_14596 h_step_8722)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem finset_sum_mem_lem_52 (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem finset_sum_le_lem_57 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_14704 : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h_step_14704]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos h_step_14704 k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem aux_sym_338 (hc : 0 ≤ c.aux_sym_5421) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.AuxNs4499 (aux_sym_5050 (L ^ k) c.S) α
    (α * (L ^ k * aux_sym_3844.aux_sym_6360 c.S) + c.aux_sym_5421 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (AuxNs4499.aux_lem_33068 _ α).mono (by rw [AuxNs4840.aux_eq_lem_15610]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, finset_sum_mem_lem_52]
    refine (c.aux_decl_82 q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => AuxNs4840.aux_le_lem_7086 _)
    unfold aux_sym_5421
    push_cast
    rw [pow_succ]
    linarith

theorem aux_le_lem_8703 : c.aux_sym_5421 ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.aux_sym_5421 := not_le.1 hpos
  obtain ⟨B, hB⟩ := aux_exists_lem_583 c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.aux_sym_5421))
  have aux_sym_6142 : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have h_step_23733 : 2 * B < k * c.aux_sym_5421 := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.aux_sym_338 hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (finset_sum_le_lem_57 aux_sym_6142 (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end AuxNs23

end aux_sym_279
end aux_sym_4249
