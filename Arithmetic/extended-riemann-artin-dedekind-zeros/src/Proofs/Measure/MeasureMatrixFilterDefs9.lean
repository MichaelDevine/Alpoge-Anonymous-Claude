module

public import Proofs.Measure.MeasureMatrixFilter20
import Proofs.Matrix.MatrixEnnrealNnrealMem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable {A : aux_sym_279}

structure AuxNs23 (A : aux_sym_279) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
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
  have hmid := AuxNs4840.sum_lem_187 c.steps ⟨c.e, c.fld_2491⟩
    (by rw [AuxNs4840.aux_eq_lem_12018, AuxNs4840.eq_of_matrix_lem_280 c.inj]) N h
  rw [← AuxNs4840.aux_eq_lem_8322, ← AuxNs4840.aux_eq_lem_8847] at hmid
  have hs := AuxNs4840.aux_lem_26388 (AuxNs4840.aux_lem_15780 N hw) hmid q
  rw [AuxNs4840.aux_eq_lem_11836 N hw, ← (AuxNs4840.aux_lem_2640 N _).aux_sym_9251, AuxNs4840.aux_eq_lem_15610,
    AuxNs4840.eq_of_matrix_lem_280 c.inj] at hs
  have hg := AuxNs4840.of_matrix_log_lem c.inj c.word c.bound (N * (q + 1))
    ((((AuxNs4840.aux_lem_2640 N _).symm.aux_sym_5050 (q + 1)).trans
      (AuxNs4840.aux_lem_21995 (q + 1) N _)).aux_lem_14596 hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

private theorem finset_sum_mem_lem_52 (L : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

private theorem finset_sum_le_lem_57 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_14704 : 0 < L := by rw [hL]; linarith
  have hp : 0 < L ^ k := pow_pos h_step_14704 k
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hjm => ?_
  have hjk := (Finset.mem_range.1 hjm).le
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hb := one_add_mul_le_pow (a := -1 / L) (by rw [le_div_iff₀ h_step_14704]; rw [hL]; linarith) j
  have he : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk],
      show (1 + -1 / L) = (L - 1) / L by field_simp; try ring, div_pow]
    field_simp
    try ring
  have h_step_316 : (j : ℝ) * (-1 / L) ≥ -1 / 2 := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ h_step_14704]; rw [hL]; linarith
  rw [he]
  nlinarith

set_option linter.unusedVariables false in
theorem aux_sym_338 (hc : 0 ≤ c.aux_sym_5421) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) :
    A.AuxNs4499 (aux_sym_5050 (L ^ k) c.S) α (α * (L ^ k * aux_sym_3844.aux_sym_6360 c.S) +
      c.aux_sym_5421 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  induction k generalizing α with
  | zero =>
    refine (AuxNs4499.aux_lem_33068 (aux_sym_5050 (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [AuxNs4840.aux_eq_lem_15610]
    simp
  | succ k ih =>
    have h := c.aux_decl_82 (L - 1) (L ^ k) (ih (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (c.U j)) :=
      Finset.sum_nonneg fun j _ => AuxNs4840.aux_le_lem_7086 _
    rw [finset_sum_mem_lem_52]
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold aux_sym_5421
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ k) hH]

theorem aux_le_lem_8703 : c.aux_sym_5421 ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := aux_exists_lem_583 c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.aux_sym_5421)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.aux_sym_338 hpos.le (2 * (k + 1)) (by omega) (k + 1) 0)
  have hs := finset_sum_le_lem_57 (by omega : 0 < k + 1) (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * (k + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end AuxNs23

end aux_sym_279
end aux_sym_4249
