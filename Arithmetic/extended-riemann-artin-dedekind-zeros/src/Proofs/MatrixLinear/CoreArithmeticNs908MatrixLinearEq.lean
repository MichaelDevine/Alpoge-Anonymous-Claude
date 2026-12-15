module
public import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmetic740
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_eq_lem_10206 {z : M.F} {MatrixLinearNs1918 : ℕ} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) {a : ℝ} (ha : (MatrixLinearNs1918 : ℝ) + 1 ≤ a) :
    z.step a = ⊥ := by
  have h := z.anti ha
  rw [hz.2.2] at h
  exact le_bot_iff.1 h

theorem matrix_linear_eq_lem_12770 {z : M.F} {MatrixLinearNs1918 : ℕ} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) {a : ℝ} (ha : a ≤ -(MatrixLinearNs1918 : ℝ)) :
    z.step a = ⊤ := by
  have h := z.anti ha
  rw [hz.2.1] at h
  exact top_le_iff.1 h

theorem matrix_linear_eq_lem_586 (z : M.F) (MatrixLinearNs1918 q : ℕ) (a : ℝ) :
    (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a = sum_eq_of_has_deriv_lem fun i : Fin q => z.step (a - (i : ℕ) - MatrixLinearNs1918) := by
  rw [convex_measure_eq_lem_6914]
  congr 1

theorem core_arithmetic_le_lem_1266 (k e q : ℕ) (y : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (matrixCoeffDef_6 ((X : K[X]) ^ k) e q) y i =
      if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k < e then y ⟨(i : ℕ) - k, h.2⟩ else 0 := by
  rw [matrix_sum_iff_lem_12]
  simp only [matrixCoeffDef_6, ← pow_add, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, h.2⟩]
    · rw [if_pos (by simp only; omega), one_smul]
    · intro j _ hj
      rw [if_neg, zero_smul]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_smul]
    intro hij
    exact h ⟨by omega, by have := j.isLt; omega⟩

theorem matrix_linear_eq_zero_lem_908 {S : M.Sub Unit} (hS : S = ⊥) {w : M.W} (hw : (fun _ : Unit => w) ∈ S.1) :
    w = 0 := by
  subst hS
  exact congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 hw) ()

theorem matrix_linear_eq_lem_314 {z : M.F} {MatrixLinearNs1918 : ℕ} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) {q c : ℕ} (hc : 2 * MatrixLinearNs1918 ≤ c) (h_le_hyp_2628 : c ≤ q) :
    (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (c : ℝ) = coreArithmeticDef_740 q MatrixLinearNs1918 (c - 2 * MatrixLinearNs1918) (matrixDef_52 z MatrixLinearNs1918) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 * MatrixLinearNs1918 := ⟨c - 2 * MatrixLinearNs1918, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold coreArithmeticDef_740 matrixDef_52
  rw [matrix_linear_eq_lem_586, convex_measure_eq_lem_6914]
  apply CoreArithmeticNs170.Sub.submodule_iff_lem_212
  intro x
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502, CoreArithmeticNs170.Sub.submodule_matrix_iff_lem]
  constructor
  · intro hx
    refine ⟨arithmeticAction M.W (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q)
      (fun j => if h : k + (j : ℕ) < q then x ⟨k + j, h⟩ else 0), ?_,
      fun i => if k + 2 * MatrixLinearNs1918 ≤ (i : ℕ) then x i else 0, ?_, ?_⟩
    · refine Submodule.mem_map_of_mem ((ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ _).2 fun j => ?_)
      have h : k + (j : ℕ) < q := by have := j.isLt; omega
      have hj := hx ⟨k + j, h⟩
      have e : ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) - (((⟨k + j, h⟩ : Fin q) : ℕ) : ℝ) - MatrixLinearNs1918 = MatrixLinearNs1918 - ((j : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e] at hj
      simpa only [dif_pos h] using hj
    · rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502]
      intro i
      by_cases hi : k + 2 * MatrixLinearNs1918 ≤ (i : ℕ)
      · have hle : ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ 0 := by
          have : ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
          linarith
        rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_pos hle]
        exact CoreArithmeticNs170.Sub.submodule_iff_lem_4 _
      · simp only [if_neg hi]
        exact Submodule.zero_mem _
    · funext i
      rw [Pi.add_apply, core_arithmetic_le_lem_1266]
      by_cases hi : k + 2 * MatrixLinearNs1918 ≤ (i : ℕ)
      · rw [dif_neg (by omega), if_pos hi, zero_add]
      · rw [if_neg hi, add_zero]
        by_cases hk : k ≤ (i : ℕ)
        · rw [dif_pos ⟨hk, by omega⟩, dif_pos (by omega)]
          congr 1
          ext
          simp only
          omega
        · rw [dif_neg (by omega)]
          refine (matrix_linear_eq_zero_lem_908 (matrix_linear_eq_lem_10206 hz ?_) (hx i)).symm
          have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
          push_cast
          linarith
  · rintro ⟨u, hu, w, hw, rfl⟩ i
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hy hw
    have hsplit : (fun _ : Unit => (arithmeticAction M.W (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q) y + w) i) =
        (fun _ : Unit => arithmeticAction M.W (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q) y i) + fun _ : Unit => w i := rfl
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · rw [core_arithmetic_le_lem_1266]
      split_ifs with h
      · have h_step_hyp_59288 := hy ⟨(i : ℕ) - k, h.2⟩
        have e : (MatrixLinearNs1918 : ℝ) - (((⟨(i : ℕ) - k, h.2⟩ : Fin (2 * MatrixLinearNs1918)) : ℕ) : ℝ) =
            ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - MatrixLinearNs1918 := by
          simp only [Nat.cast_sub h.1]
          push_cast
          ring
        rw [e] at h_step_hyp_59288
        exact h_step_hyp_59288
      · exact Submodule.zero_mem _
    · have hle : (0 : M.F).step (((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤
          z.step (((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - MatrixLinearNs1918) := by
        rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
        split_ifs with h0
        · rw [matrix_linear_eq_lem_12770 hz (by linarith)]
        · exact bot_le
      exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 hle _ (hw i)

theorem matrix_linear_eq_lem_8556 {z : M.F} {MatrixLinearNs1918 : ℕ} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) (q : ℕ) (a : ℝ) :
    (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a = (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [matrix_linear_eq_lem_586, matrix_linear_eq_lem_586]
  congr 1
  funext i
  rw [hz.1 (a - ((i : ℕ) : ℝ) - MatrixLinearNs1918), hz.1 (((⌈a⌉ : ℤ) : ℝ) - ((i : ℕ) : ℝ) - MatrixLinearNs1918)]
  simp only [Int.ceil_sub_natCast, Int.ceil_intCast]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908
