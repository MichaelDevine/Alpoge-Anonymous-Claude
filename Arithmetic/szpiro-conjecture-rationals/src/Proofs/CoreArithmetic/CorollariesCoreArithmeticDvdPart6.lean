module
public import Proofs.MatrixLinear.CorollariesMatrixDet32

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma core_arithmetic_dvd_lem_26 (F : ℍ → ℂ) (x : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] upperRightHom x) τ = F (x +ᵥ τ) := by
  have supp_deg_mem_lem : upperRightHom x • τ = x +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  simp_rw [ModularForm.slash_def, supp_deg_mem_lem]
  simp [σ, denom, val_det_apply]

private lemma convex_measure_mem_lem_366 (M : ℕ) :
    (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T]), ?_⟩
  rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma has_sum_prop_lem_2 {M : ℕ} [NeZero M] (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : CoreArithmeticNs2810 f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos (convex_measure_mem_lem_366 M) τ
  convert hs using 2 with n
  rw [ha n]

private lemma zmod_eq_lem_302 {h : ℕ} [NeZero h] (j : ZMod h) (n : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar (j * (n : ZMod h)) := by
  rw [coe_vadd, show j * (n : ZMod h) = n • j by rw [nsmul_eq_mul, mul_comm],
    AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← mul_pow]
  congr 1
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zmod_eq_of_sum_lem_2 {h : ℕ} [NeZero h] (x y : ZMod h) (c : ℂ) :
    (h : ℂ)⁻¹ * ∑ j : ZMod h, ZMod.stdAddChar (-(j * x)) * (c * ZMod.stdAddChar (j * y)) =
      if y = x then c else 0 := by
  have hj : ∀ j : ZMod h, ZMod.stdAddChar (-(j * x)) * (c * ZMod.stdAddChar (j * y)) =
      c * ZMod.stdAddChar (j * (y - x)) := by
    intro j
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hj, ← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h),
    sub_eq_zero, ZMod.card]
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  split_ifs
  · field_simp
  · simp

theorem core_arithmetic_eq_lem_9816 : IsSumZmodLePred6 := by
  intro M h _ f a x hM ha
  have : NeZero M := ⟨by omega⟩
  funext τ
  have h_abs_hyp_36 : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(j * x)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar (j * (n : ZMod h))))
      (ZMod.stdAddChar (-(j * x)) *
        ((f : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom ((j.val : ℝ) / h)) τ) := by
    intro j
    refine HasSum.mul_left _ ?_
    rw [core_arithmetic_dvd_lem_26]
    have hs := has_sum_prop_lem_2 f ha (((j.val : ℝ) / h) +ᵥ τ)
    simp_rw [zmod_eq_lem_302, ← mul_assoc] at hs
    exact hs
  have hsum := (hasSum_sum (s := Finset.univ) fun j _ ↦ h_abs_hyp_36 j).mul_left (h : ℂ)⁻¹
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [sumZmodZmodDef_30]
  refine HasSum.tsum_eq ?_
  convert hsum using 1
  funext n
  rw [zmod_eq_of_sum_lem_2]

end Corollaries
