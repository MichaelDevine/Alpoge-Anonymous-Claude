module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

namespace Arithmetic2.AbelianHeights

variable {g M : ℕ}

private lemma sum_eq_lem_1974 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) (j : Fin g) :
    matrixDef_624 n j j = ∑ s, matrixLinearDef_1440 n s j ^ 2 := by
  simp [matrixDef_624, Matrix.sum_apply, sq]

private lemma sum_le_lem_1080 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) (s : MatrixLinearStruct240 m) (j : Fin g) :
    matrixLinearDef_1440 n s j ^ 2 ≤ ∑ i, matrixDef_624 n i i := by
  have diag_nonneg : ∀ i, 0 ≤ matrixDef_624 n i i := fun i => by
    rw [sum_eq_lem_1974]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc matrixLinearDef_1440 n s j ^ 2 ≤ ∑ t, matrixLinearDef_1440 n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => matrixLinearDef_1440 n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = matrixDef_624 n j j := (sum_eq_lem_1974 n j).symm
    _ ≤ ∑ i, matrixDef_624 n i i :=
        Finset.single_le_sum (f := fun i => matrixDef_624 n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma abs_le_lem_548 {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma abs_le_lem_2422 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ} (hM : 0 < M)
    (n : MatrixLinearStruct240 m → Fin g → ℤ) (s : MatrixLinearStruct240 m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |matrixLinearDef_1440 n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((matrixLinearDef_1016 s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have polynomial_rings_lt_lem_106 : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((matrixLinearDef_1016 s).1 j).isLt
  have hu : matrixLinearDef_1440 n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (matrixLinearDef_1440 n s j)
    linarith
  · have := le_abs_self (matrixLinearDef_1440 n s j)
    linarith

theorem core_arithmetic_eq_lem_12016 : IsMatrixAbsLtPred2 g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : MatrixLinearStruct240 m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : matrixDef_624 n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : matrixLinearDef_1440 n s j ^ 2 ≤ T := by
    have := sum_le_lem_1080 n s j
    rwa [hn] at this
  have h1 := abs_le_lem_548 hsq
  have h2 := abs_le_lem_2422 hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end Arithmetic2.AbelianHeights
