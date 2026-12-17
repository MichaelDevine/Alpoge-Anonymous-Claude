import Proofs.Polynomial.PolyMatrixDetLe22
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
section h_step_50577
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : MatrixSumStruct n)
variable [CharZero K]
end h_step_50577
section h_step_1688
variable {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K]
variable {L K}
end h_step_1688
section h_step_3988
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K]
end h_step_3988
theorem aux_lem_6486 [aux_sym_4729.T.Sc] : aux_sym_6671.aux_sym_6929.T.auxDef_9297 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨aux_sym_8407, hf⟩ := aux_le_lem_6719 v L ok
  have aux_sym_3389 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact mem_of_exp_lem_2 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have aux_sym_5150 : ad L K (k.1 *ᵥ y) = ringHomDef_41 k (ad L K y) := hk.aux_eq_lem_13733 k.mul_inv y
    refine ⟨by rw [aux_sym_5150]; exact hn.map (ringHomDef_41 k), ?_⟩
    rw [aux_sym_5150, ← IsNilpotent.map_exp hn (ringHomDef_41 k), ← hg]
    rfl
  · intro y hy
    refine ⟨expDef_39 hy, ⟨hy, rfl⟩, ⟨by rw [aux_sym_6671.L.aux_eq_lem_14178]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [aux_sym_6671.L.aux_eq_lem_14178]
    intro r aux_sym_6612 aux_sym_8370 hr
    have hA := aux_lem_9299 v L aux_sym_6612 hr
    show aux_sym_8736 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (aux_eq_zero_lem_1232 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (aux_sym_8736 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg aux_sym_3389 c) aux_sym_6612) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine aux_lem_8244 (aux_lem_12796 hq aux_sym_3389 (aux_lem_17692 aux_sym_6612 hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_6612 aux_sym_8370 i) aux_sym_3389) aux_sym_6612
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_8407 hi') aux_sym_6612
end aux_sym_6671.aux_sym_6929
