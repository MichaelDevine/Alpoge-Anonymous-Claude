module
public import Proofs.PolynomialRings.AbelianHeightsMatrixStruct6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {g M : ℕ}

private theorem core_arithmetic_mem_lem_1048 (hM : 0 < M) {m : MatrixStruct6 g M →₀ ℕ}
    (n : PolynomialRingsStruct42 m → Fin g → ℤ) : matrixSumDef_34 n ∈ mvpolyPolyDef_190 M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, polynomialRingsDef_588 n s j *
        (((polynomialRingsDef_840 s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((polynomialRingsDef_840 s.1).1 j : ℕ)) *
        ((polynomialRingsDef_840 s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [polynomialRingsDef_588]
    field_simp
  rw [matrixSumDef_34, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((polynomialRingsDef_840 s.1).1 j : ℕ)) *
    ((polynomialRingsDef_840 s.1).2 j : ℕ)
  have h_mem_hyp_634 : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      IsPolynomialRingsLtPred52 M 1 ^ r := by
    rw [IsPolynomialRingsLtPred52, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h_mem_hyp_634]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem abs_eq_of_matrix_lem_4 (hM : 0 < M) (m : MatrixStruct6 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : PolynomialRingsStruct42 m → Fin g → ℤ | matrixDef_694 n = A} := by
  refine (Set.Finite.pi (t := fun _ : PolynomialRingsStruct42 m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : polynomialRingsDef_588 n s j * polynomialRingsDef_588 n s j ≤ A j j := by
    rw [← hn, matrixDef_694, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => polynomialRingsDef_588 n s j * polynomialRingsDef_588 n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((polynomialRingsDef_840 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have polynomial_rings_lt_lem_106 : (((polynomialRingsDef_840 s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((polynomialRingsDef_840 s.1).1 j).isLt
  have hu : polynomialRingsDef_588 n s j =
      n s j + (((polynomialRingsDef_840 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |polynomialRingsDef_588 n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (polynomialRingsDef_588 n s j), abs_nonneg (polynomialRingsDef_588 n s j),
      sq_nonneg (|polynomialRingsDef_588 n s j| - 1)]
  have h1 := le_abs_self (polynomialRingsDef_588 n s j)
  have h2 := neg_abs_le (polynomialRingsDef_588 n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem core_arithmetic_prop_lem_1178 {m : MatrixStruct6 g M →₀ ℕ}
    (n : PolynomialRingsStruct42 m → Fin g → ℤ) : (matrixDef_694 n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [matrixDef_694, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem core_arithmetic_eq_lem_15252 (hM : 0 < M) {m : MatrixStruct6 g M →₀ ℕ}
    (n : PolynomialRingsStruct42 m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * matrixDef_694 n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * matrixDef_694 n j k =
      ((∑ s, (n s j * M + ((polynomialRingsDef_840 s.1).1 j : ℕ)) *
        (n s k * M + ((polynomialRingsDef_840 s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [matrixDef_694, Matrix.sum_apply, Matrix.of_apply, polynomialRingsDef_588]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem core_arithmetic_eq_lem_22054 (hM : 0 < M) {m : MatrixStruct6 g M →₀ ℕ}
    (n : PolynomialRingsStruct42 m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * sumDef_350 n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * sumDef_350 n j =
      ((∑ s, if polynomialRingsDef_1232 s.1 then
        (M : ℤ) * (n s j * M + ((polynomialRingsDef_840 s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [sumDef_350, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [polynomialRingsDef_588]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem abs_eq_lem_1408 (g M : ℕ) : IsMatrixNeZeroPred14 g M := by
  intro hM m A v
  have hfin : Set.Finite {n : PolynomialRingsStruct42 m → Fin g → ℤ |
      matrixDef_694 n = A ∧ sumDef_350 n = v} :=
    (abs_eq_of_matrix_lem_4 hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun coeff_ne_zero_of_val_lem => ?_⟩
  · have : Finite {n : PolynomialRingsStruct42 m → Fin g → ℤ //
        matrixDef_694 n = A ∧ sumDef_350 n = v} := hfin
    have := Fintype.ofFinite {n : PolynomialRingsStruct42 m → Fin g → ℤ //
        matrixDef_694 n = A ∧ sumDef_350 n = v}
    rw [matrixDef_720, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (core_arithmetic_mem_lem_1048 hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, core_arithmetic_eq_lem_15176⟩⟩ : Nonempty {n : PolynomialRingsStruct42 m → Fin g → ℤ //
        matrixDef_694 n = A ∧ sumDef_350 n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact coeff_ne_zero_of_val_lem (by rw [matrixDef_720, tsum_empty])
    subst hA core_arithmetic_eq_lem_15176
    exact ⟨core_arithmetic_prop_lem_1178 n, core_arithmetic_eq_lem_15252 hM n,
      core_arithmetic_eq_lem_22054 hM n⟩

end Arithmetic2.AbelianHeights
