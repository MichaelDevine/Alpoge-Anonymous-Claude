module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {g M : ℕ}

private lemma core_arithmetic_eq_lem_6234 (hM : 0 < M) {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) (s : MatrixLinearStruct240 m) (j : Fin g) :
    (M : ℚ) * matrixLinearDef_1440 n s j =
      (((M : ℤ) * n s j + (((matrixLinearDef_1016 s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [matrixLinearDef_1440]
  push_cast
  field_simp

private lemma sum_eq_lem_1930 (hM : 0 < M) {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) :
    matrixLinearDef_664 n = IsPolynomialRingsLtPred52 M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((matrixLinearDef_1016 s).1 j : ℕ) : ℤ)) *
        (((matrixLinearDef_1016 s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, matrixLinearDef_1440 n s j * (((matrixLinearDef_1016 s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((matrixLinearDef_1016 s).1 j : ℕ) : ℤ)) *
        (((matrixLinearDef_1016 s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := core_arithmetic_eq_lem_6234 hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [matrixLinearDef_664, hq, IsPolynomialRingsLtPred52, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma core_arithmetic_mem_lem_1176 (hM : 0 < M) {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) : matrixLinearDef_664 n ∈ mvpolyPolyDef_190 M := by
  rw [sum_eq_lem_1930 hM]
  exact Subfield.zpow_mem (mvpolyPolyDef_190 M)
    (Subfield.subset_closure (Set.mem_singleton (IsPolynomialRingsLtPred52 M 1))) _

private lemma core_arithmetic_prop_lem_1878 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) : (matrixDef_624 n).IsSymm := by
  ext j k
  simp [matrixDef_624, Matrix.sum_apply, mul_comm]

private lemma core_arithmetic_eq_lem_7712 (hM : 0 < M)
    {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ} (n : MatrixLinearStruct240 m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * matrixDef_624 n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * matrixDef_624 n j k =
      ((∑ s, ((M : ℤ) * n s j + (((matrixLinearDef_1016 s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((matrixLinearDef_1016 s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [matrixDef_624, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := core_arithmetic_eq_lem_6234 hM n s j
    have hk := core_arithmetic_eq_lem_6234 hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma core_arithmetic_eq_lem_11288 (hM : 0 < M)
    {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ} (n : MatrixLinearStruct240 m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * matrixLinearDef_1524 n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * matrixLinearDef_1524 n j =
      ((∑ s : MatrixLinearStruct240 m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((matrixLinearDef_1016 s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [matrixLinearDef_1524, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := core_arithmetic_eq_lem_6234 hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem abs_eq_lem_1494 : IsMatrixNeZeroPred12 g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : MatrixLinearStruct240 m → Fin g → ℤ | matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : MatrixLinearStruct240 m → Fin g → ℤ //
      matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : MatrixLinearStruct240 m → Fin g → ℤ //
      matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v}
  refine ⟨?_, fun coeff_ne_zero_of_val_lem => ?_⟩
  · rw [matrixDef_918, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => core_arithmetic_mem_lem_1176 hM n.1
  · obtain ⟨n, hA, core_arithmetic_eq_lem_15176⟩ : ∃ n : MatrixLinearStruct240 m → Fin g → ℤ,
        matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v := by
      by_contra h
      apply coeff_ne_zero_of_val_lem
      have : IsEmpty {n : MatrixLinearStruct240 m → Fin g → ℤ //
          matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [matrixDef_918, tsum_empty]
    subst hA core_arithmetic_eq_lem_15176
    exact ⟨core_arithmetic_prop_lem_1878 n, core_arithmetic_eq_lem_7712 hM n,
      core_arithmetic_eq_lem_11288 hM n⟩

end Arithmetic2.AbelianHeights
