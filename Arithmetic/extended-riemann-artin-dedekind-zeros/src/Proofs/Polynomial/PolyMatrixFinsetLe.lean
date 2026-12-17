module

public import Proofs.Polynomial.PolyMatrixDet54

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_le_lem_4125 (hM : M.aux_sym_127 = 1) {z : M.F} {aux_sym_7579 : ℕ} (hz : AuxNs2652 z aux_sym_7579) :
    aux_sym_2804 (z.aux_sym_366 aux_sym_7579) ≤ ((2 * aux_sym_7579 : ℕ) : ℝ) := by
  obtain ⟨hc, htop, hbot⟩ := hz
  have hR : (0 : ℝ) ≤ ((2 * aux_sym_7579 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (z.aux_sym_366 aux_sym_7579).step (-((2 * aux_sym_7579 : ℕ) : ℝ)) = ⊤ := by
    rw [aux_sym_6440.aux_sym_3903]
    refine top_le_iff.mp (htop ▸ z.anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg aux_sym_7579 : (0 : ℝ) ≤ aux_sym_7579)]
  have h2 : ∀ a > ((2 * aux_sym_7579 : ℕ) : ℝ), (z.aux_sym_366 aux_sym_7579).step a = ⊥ := by
    intro a ha
    rw [aux_sym_6440.aux_sym_3903, hc]
    refine le_bot_iff.mp (hbot ▸ z.anti ?_)
    have : ((aux_sym_7579 : ℤ) : ℝ) + 1 < a - aux_sym_7579 + 1 := by push_cast at ha ⊢; linarith
    have aux_sym_446 : (aux_sym_7579 : ℤ) + 1 ≤ ⌈a - (aux_sym_7579 : ℝ)⌉ := by
      rw [Int.le_ceil_iff]; push_cast at this ⊢; linarith
    exact_mod_cast aux_sym_446
  have hsq := aux_sym_6440.aux_le_lem_8212 h1 h2
  rw [aux_sym_3844.aux_sym_10508, hM, mul_one] at hsq
  have hn : 0 ≤ aux_sym_2804 (z.aux_sym_366 aux_sym_7579) := dist_nonneg
  nlinarith

theorem aux_le_lem_8162 {aux_sym_7579 b : ℕ} (B : ℕ → AuxNs4727 M) : 0 ≤ sumDef_67 aux_sym_7579 b B := by
  unfold sumDef_67
  refine Finset.sum_nonneg fun i hi => ?_
  have hrk : 0 ≤ (B i).aux_sym_332 := by
    rw [← (B i).aux_sym_5305 (p := ((1 : K), (0 : K))) (by simp)]
    exact aux_sym_3844.aux_le_lem_9167 _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hw : 0 ≤ 2 * ((k * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (b : ℝ)]
  exact mul_nonneg hrk hw

end aux_sym_10207.aux_sym_4778.AuxNs359
