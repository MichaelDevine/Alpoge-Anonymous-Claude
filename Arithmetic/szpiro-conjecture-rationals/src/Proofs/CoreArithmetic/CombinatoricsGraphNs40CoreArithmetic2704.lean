module
public import Proofs.CoreArithmetic.CoreAbsSumEq

@[expose] public section

open scoped BigOperators

namespace Arithmetic2.WittSubspaceWeightNs10.CombinatoricsGraphNs40

open Arithmetic2.WittSubspaceWeightNs10.Core

def coreArithmeticDef_2704 {ι : Type} (y : ι → ℤ) (U : ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {v | ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w}
  add_mem' := by
    rintro _ _ ⟨s, w, rfl⟩ ⟨s', w', rfl⟩
    exact ⟨s + s', w + w', by rw [add_smul, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨s, w, rfl⟩
    exact ⟨-s, -w, by rw [neg_smul, smul_neg, neg_add]⟩

theorem core_arithmetic_eq_lem_24038 {ι : Type} (y : ι → ℤ) (U : ℤ) (v : ι → ℤ) :
    v ∈ coreArithmeticDef_2704 y U ↔ ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w :=
  Iff.rfl

theorem core_arithmetic_prop_of_abs_sum_lem {ι : Type} [Fintype ι] (y : ι → ℤ) (U B : ℕ)
    (hU : (B : ℤ) * ∑ i, |y i| < U)
    (hy : ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) :
    IsAbsSumEqZeroPred2 (coreArithmeticDef_2704 y U) U B := by
  intro μ hμ h_sum_hyp_218
  apply hy μ hμ
  have hmem : y ∈ coreArithmeticDef_2704 y U := (core_arithmetic_eq_lem_24038 _ _ _).2 ⟨1, 0, by simp⟩
  refine Int.eq_zero_of_abs_lt_dvd (h_sum_hyp_218 y hmem) ?_
  calc |∑ i, μ i * y i| ≤ ∑ i, |μ i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (B : ℤ) * |y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
    _ = (B : ℤ) * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
    _ < U := hU

theorem core_arithmetic_le_lem_3486 (M B : ℕ) (hB : 0 < B) : √((M : ℝ) / B) ≤ M + 1 := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have val_fld_5832 : (M : ℝ) / B ≤ ((M : ℝ) + 1) ^ 2 :=
    calc (M : ℝ) / B ≤ M := div_le_self hM hB1
      _ ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
  calc √((M : ℝ) / B) ≤ √(((M : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt val_fld_5832
    _ = M + 1 := Real.sqrt_sq (by positivity)

theorem core_arithmetic_lt_lem_394 : IsCoreArithmeticEqPred2468 := by
  intro hind ι _ _ y U B hB hU hy
  have h_le_hyp_6554 : (0 : ℤ) < U :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)) hU
  have h_ideal_norm_ideal_hyp_2 : 0 < U := by exact_mod_cast h_le_hyp_6554
  obtain ⟨v, h_mem_hyp_4258, diff_det_eq_of_matrix_lem_6, hbound⟩ := hind ι (coreArithmeticDef_2704 y U) U B h_ideal_norm_ideal_hyp_2 hB
    (fun w => (core_arithmetic_eq_lem_24038 _ _ _).2 ⟨0, w, by simp⟩)
    (core_arithmetic_prop_of_abs_sum_lem y U B hU hy)
  choose s w' h_step_hyp_14074 using fun b => (core_arithmetic_eq_lem_24038 _ _ _).1 (h_mem_hyp_4258 b)
  have h_eq_hyp_310 : ∀ b, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) = s b % U := fun b =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ h_le_hyp_6554.ne')
  have h_eq_hyp_322 : ∀ b i, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) * y i + (U : ℤ) * (s b / U * y i + w' b i) =
      v b i := by
    intro b i
    rw [h_eq_hyp_310 b, h_step_hyp_14074 b]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y i) * Int.mul_ediv_add_emod (s b) U
  refine ⟨fun b => (s b % (U : ℤ)).toNat, fun b i => s b / U * y i + w' b i, ?_, ?_, ?_, ?_⟩
  · intro b
    beta_reduce
    have h1 := h_eq_hyp_310 b
    have h2 := Int.emod_lt_of_pos (s b) h_le_hyp_6554
    generalize s b % (U : ℤ) = r at h1 h2 ⊢
    omega
  · convert diff_det_eq_of_matrix_lem_6 using 2
    funext b i
    exact h_eq_hyp_322 b i
  · intro b i
    beta_reduce
    rw [h_eq_hyp_322 b i]
    exact hbound b i
  · intro b i
    beta_reduce
    have hk := h_eq_hyp_322 b i
    have val_fld_2864 : (0 : ℤ) ≤ ((s b % (U : ℤ)).toNat : ℤ) := Int.natCast_nonneg _
    have hTU : ((s b % (U : ℤ)).toNat : ℤ) ≤ U := by
      rw [h_eq_hyp_310 b]; exact (Int.emod_lt_of_pos (s b) h_le_hyp_6554).le
    generalize ((s b % (U : ℤ)).toNat : ℤ) = T at hk val_fld_2864 hTU
    generalize s b / (U : ℤ) * y i + w' b i = W at hk ⊢
    have h_le_hyp_1910 : (0 : ℝ) < U := by exact_mod_cast h_ideal_norm_ideal_hyp_2
    have h_le_hyp_10288 : (0 : ℝ) ≤ T := by exact_mod_cast val_fld_2864
    have h_le_hyp_14294 : (T : ℝ) ≤ U := by exact_mod_cast hTU
    have hWr : (U : ℝ) * W = v b i - T * y i := by
      have h : (U : ℤ) * W = v b i - T * y i := by linarith
      exact_mod_cast h
    have hsq := core_arithmetic_le_lem_3486 (Fintype.card ι) B hB
    have h1 : (U : ℝ) * |(W : ℝ)| ≤ U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) :=
      calc (U : ℝ) * |(W : ℝ)| = |(U : ℝ) * W| := by rw [abs_mul, abs_of_pos h_le_hyp_1910]
        _ = |(v b i : ℝ) - T * y i| := by rw [hWr]
        _ ≤ |(v b i : ℝ)| + |(T : ℝ) * y i| := abs_sub _ _
        _ = |(v b i : ℝ)| + T * |(y i : ℝ)| := by rw [abs_mul, abs_of_nonneg h_le_hyp_10288]
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * √((Fintype.card ι : ℝ) / B)) + U * |(y i : ℝ)| :=
            add_le_add (hbound b i) (mul_le_mul_of_nonneg_right h_le_hyp_14294 (abs_nonneg _))
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1)) + U * |(y i : ℝ)| := by
            gcongr
        _ = U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) := by ring
    have h2 : |(W : ℝ)| ≤ |(y i : ℝ)| + ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      have := le_of_mul_le_mul_left h1 h_le_hyp_1910
      linarith
    exact_mod_cast h2

end Arithmetic2.WittSubspaceWeightNs10.CombinatoricsGraphNs40
