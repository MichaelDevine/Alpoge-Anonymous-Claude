module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810NodeCoeffEqZero
public import Proofs.MatrixLinear.MatrixLinearNs688MatrixEq982
public import Proofs.MatrixLinear.MatrixLinearNs1870MatrixLinearMem
public import Proofs.CoreArithmetic.CoreArithmeticNs876MatrixSumEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart19

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def IsMatrixAbsProdNeZeroPred (a : ℕ) (c : Fin k) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1 - n / k) *
    (∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
      |((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℝ)|) *
    ∏ v, |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| ^ (-((2 * F.MatrixLinearNs1918 : ℕ) : ℤ))

theorem abs_prod_ne_of_matrix_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.MatrixLinearNs1918))) {idealDef_250 : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ}
    (hPQ : (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) * idealDef_250 = 1) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
            |((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℚ)| ^ (-((2 * F.MatrixLinearNs1918 : ℕ) : ℤ)) ∧ lam ≠ 0 ∧
      F.matrixDef_382 a c n * idealDef_250 *
          matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) =
        lam • matrixDef_770 (F.coreArithmeticDef_2900 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n) ∧
      F.IsMatrixLtPred14 a c n * idealDef_250 *
          matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) = 0 := by
  obtain ⟨lam, val_fld_4140, artin_galois_le_lem_3434⟩ := F.abs_prod_ne_lem ha hu c n
  have h_le_hyp_11608 : lam ≠ 0 := by
    rw [← abs_pos, val_fld_4140]
    refine mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < a by omega)) _)
      (Finset.prod_pos fun m hm => ?_))
      (Finset.prod_pos fun v _ => zpow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hu _ v))) _)
    rw [abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hm).2 (F.inj h).symm
  refine ⟨lam, val_fld_4140, h_le_hyp_11608, Matrix.ext_iff_mulVec.mpr fun f => ?_, Matrix.ext_iff_mulVec.mpr fun f => ?_⟩
  · have key := artin_galois_le_lem_3434 f (idealDef_250 *ᵥ (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n)
      (k * (2 * F.MatrixLinearNs1918)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext u
    cases u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← key.2]
    rfl
  · have key := artin_galois_le_lem_3434 f (idealDef_250 *ᵥ (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n)
      (k * (2 * F.MatrixLinearNs1918)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext m
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    by_cases hm : (m : ℕ) < n
    · rw [← key.1 m hm]
      simp only [Matrix.mulVec, dotProduct, WittSubspaceNs1028.IsMatrixLtPred14, Matrix.of_apply, if_pos hm]
    · simp only [Matrix.mulVec, dotProduct, WittSubspaceNs1028.IsMatrixLtPred14, Matrix.of_apply, if_neg hm, zero_mul,
        Finset.sum_const_zero]

theorem matrix_prod_exists_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.MatrixLinearNs1918)) :
    ∃ (G : Matrix (Fin (k * (2 * F.MatrixLinearNs1918) - n)) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ)
      (H : Matrix (Fin (k * (2 * F.MatrixLinearNs1918))) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ),
      G * matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) = 1 ∧
      (1 - matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) * G) *
        (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = H * F.IsMatrixLtPred14 a c n := by
  obtain ⟨s, hs⟩ := MatrixLinearNs688.matrix_prod_mem_lem F (a := a) c n (k * (2 * F.MatrixLinearNs1918) - n)
    (k * (2 * F.MatrixLinearNs1918)) (by omega)
  have hG : matrixMatrixDef_262 ℚ s *
      matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) = 1 := by
    rw [← MatrixLinearNs688.prod_mem_lem_260, ← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, hs, CombinatoricsGraphNs838.matrix_lt_lem_2]
  obtain ⟨H, hH⟩ := MatrixLinearNs688.matrix_eq_lem_982 (F.IsMatrixLtPred14 a c n)
    ((1 - matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) *
      matrixMatrixDef_262 ℚ s) * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a)) fun x hx => by
    obtain ⟨f, hf⟩ := F.prod_mem_lem_372 ha hu c hn x fun m hm => by
      have := congrFun hx m
      simpa [WittSubspaceNs1028.IsMatrixLtPred14, Matrix.mulVec, dotProduct, hm] using this
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  exact ⟨matrixMatrixDef_262 ℚ s, H, hG, hH⟩

theorem prod_le_of_matrix_lem_4 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.MatrixLinearNs1918)) {idealDef_250 : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ}
    (hQP : idealDef_250 * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = 1) :
    (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.IsMatrixLtPred14 a c n) ⊥ : A.M.Sub (Fin (2 * F.MatrixLinearNs1918) × Fin k)) ≤
      CoreArithmeticNs170.Sub.map (idealDef_250 * matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n)
        (k * (2 * F.MatrixLinearNs1918))) ⊤ := by
  obtain ⟨G, H, -, hH⟩ := matrix_prod_exists_lem F ha hu c hn
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2] at hx
  have h1 : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) x =
      arithmeticAction A.M.W (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) * G)
        (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) x) := by
    have h2 := congrArg (arithmeticAction A.M.W H) hx
    rw [map_zero, ← core_arithmetic_eq_lem_24950, ← hH, core_arithmetic_eq_lem_24950, matrix_eq_lem_788, core_arithmetic_eq_lem_248] at h2
    exact sub_eq_zero.mp h2
  refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨arithmeticAction A.M.W (G * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a)) x, CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, ?_⟩
  rw [core_arithmetic_eq_lem_24950 idealDef_250, core_arithmetic_eq_lem_24950 G, ← core_arithmetic_eq_lem_24950 _ G, ← h1, ← core_arithmetic_eq_lem_24950 idealDef_250, hQP, core_arithmetic_eq_lem_248]

theorem prod_mem_of_matrix_lem_6 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918)))
    {idealDef_250 : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ}
    (hQP : idealDef_250 * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = 1) (hPQ : (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) * idealDef_250 = 1) :
    F.CombinatoricsGraphNs172 a c n = F.S ⊓ CoreArithmeticNs170.Sub.map (idealDef_250 * matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m)
      (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918))) ⊤ := by
  obtain ⟨lam, -, -, -, hb⟩ := abs_prod_ne_of_matrix_lem F ha hu c n hPQ
  unfold WittSubspaceNs1028.CombinatoricsGraphNs172
  congr 1
  refine le_antisymm (prod_le_of_matrix_lem_4 F ha hu c n.2.le hQP) ?_
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← Matrix.mul_assoc, hb, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]

theorem prod_mem_of_matrix_lem_16 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918)))
    {idealDef_250 : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ}
    (hQP : idealDef_250 * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = 1) (hPQ : (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) * idealDef_250 = 1) :
    (F.CombinatoricsGraphNs172 a c n).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)).map
      (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918))) := by
  have hn := n.2
  have e1 : (F.S.map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)))) =
      F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918)) := by
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, MatrixLinearNs688.matrix_linear_eq_lem_11724 F ha, MatrixLinearNs1870.matrix_linear_eq_lem_832]
  have e2 : (CoreArithmeticNs170.Sub.map (idealDef_250 * matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n)
      (k * (2 * F.MatrixLinearNs1918))) ⊤).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = CoreArithmeticNs170.Sub.map (matrixCoeffDef_6 (∏ m ∈ Finset.range n,
        F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918))) (⊤ : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918) - n))) := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have matrix_linear_eq_lem_9940 := MatrixLinearNs688.prod_mem_lem_336 F ha hu c n (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) (by omega)
  rw [prod_mem_of_matrix_lem_6 F ha hu c n hQP hPQ, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 hPQ hQP, CoreArithmeticNs170.Sub.matrix_eq_lem_32,
    ← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 hPQ hQP, ← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 hPQ hQP, e1, e2, ← matrix_linear_eq_lem_9940, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28,
    inf_comm]

theorem core_arithmetic_eq_lem_3110 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1) = F.CombinatoricsGraphNs172 a c n ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.matrixDef_382 a c n) ⊥ := by
  have key : ∀ (j : ℕ) (x : Fin (2 * F.MatrixLinearNs1918) × Fin k → A.M.W), arithmeticAction A.M.W (F.IsMatrixLtPred14 a c j) x = 0 ↔
      ∀ m : Fin (k * (2 * F.MatrixLinearNs1918)), (m : ℕ) < j → arithmeticAction A.M.W (F.core_arithmetic_prop_of_matrix_log_lem a c) x m = 0 := by
    intro j x
    rw [funext_iff]
    refine forall_congr' fun m => ?_
    by_cases hm : (m : ℕ) < j
    · simp only [matrix_sum_iff_lem_12, WittSubspaceNs1028.IsMatrixLtPred14, Matrix.of_apply, if_pos hm, Pi.zero_apply]
      exact ⟨fun h _ => h, fun h => h hm⟩
    · simp only [matrix_sum_iff_lem_12, WittSubspaceNs1028.IsMatrixLtPred14, Matrix.of_apply, if_neg hm, zero_smul,
        Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨fun _ h => absurd h hm, fun _ => trivial⟩
  have h_poly_hyp_16 : ∀ x : Fin (2 * F.MatrixLinearNs1918) × Fin k → A.M.W,
      arithmeticAction A.M.W (F.matrixDef_382 a c n) x = 0 ↔ arithmeticAction A.M.W (F.core_arithmetic_prop_of_matrix_log_lem a c) x n = 0 := by
    intro x
    simp only [funext_iff, Unique.forall_iff, Pi.zero_apply, matrix_sum_iff_lem_12, WittSubspaceNs1028.matrixDef_382, Matrix.of_apply]
  unfold WittSubspaceNs1028.CombinatoricsGraphNs172
  rw [inf_assoc]
  congr 1
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, key, h_poly_hyp_16]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact h1 m hm
    · rw [show m = n from Fin.ext hm]
      exact h2

theorem core_arithmetic_prop_lem_2270 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    F.E.MatrixLinearNs2764 (primeDef (F.IsConvexMeasureExistsPred2 a w)) := by
  have h := MatrixLinearNs688.matrix_linear_prop_lem_1208 F ha hu w (s := 1) one_ne_zero
  simpa [primeDef, WittSubspaceNs1028.IsConvexMeasureExistsPred2] using h

theorem core_arithmetic_eq_lem_20292 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    ((F.CombinatoricsGraphNs172 a c n).map (F.matrixDef_382 a c n) : A.M.Sub Unit) =
      (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)).map (matrixDef_770 (primeDef (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n))) (k * (2 * F.MatrixLinearNs1918) - n)) := by
  obtain ⟨idealDef_250, hQP, hPQ⟩ := MatrixLinearNs688.matrix_eq_lem_1178 F ha
  obtain ⟨lam, -, h_le_hyp_11608, artin_galois_le_lem_3434, -⟩ := abs_prod_ne_of_matrix_lem F ha hu c n hPQ
  calc ((F.CombinatoricsGraphNs172 a c n).map (F.matrixDef_382 a c n) : A.M.Sub Unit)
      = (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)).map (matrixDef_770 (F.coreArithmeticDef_2900 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)) := by
        rw [show F.matrixDef_382 a c n = F.matrixDef_382 a c n * idealDef_250 * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) by
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← CoreArithmeticNs170.Sub.matrix_eq_lem_46,
          prod_mem_of_matrix_lem_16 F ha hu c n hQP hPQ, CoreArithmeticNs170.Sub.matrix_eq_lem_46, artin_galois_le_lem_3434,
          CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (IsUnit.mk0 lam h_le_hyp_11608)]
    _ = _ := rfl

theorem core_arithmetic_eq_lem_23724 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    ((F.CombinatoricsGraphNs172 a c n).map (F.matrixDef_382 a c n) : A.M.Sub Unit) =
        (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)))).step ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ)) ∧
      ConvexMeasureNs826.matrixLinearDef_900 ((F.CombinatoricsGraphNs172 a c n).map (F.matrixDef_382 a c n) : A.M.Sub Unit) = F.E.rho ((k * (2 * F.MatrixLinearNs1918)) - n) := by
  have hp := core_arithmetic_prop_lem_2270 F ha hu (F.coreArithmeticDef_12 c n)
  have hidx : F.E.IsArtinGaloisLtPred2 ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ)) = k * (2 * F.MatrixLinearNs1918) - n := by
    have hn := n.2
    unfold ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2
    rw [show ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ)) =
        (((F.E.PolynomialRingsNs1248 : ℤ) - ((k * (2 * F.MatrixLinearNs1918) - n - 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine ⟨?_, ?_⟩
  · rw [core_arithmetic_eq_lem_20292 F ha hu c n, F.E.matrix_linear_eq_lem_7882 hp, hidx]
  · rw [core_arithmetic_eq_lem_20292 F ha hu c n, F.E.witt_subspace_eq_lem_1346 hp]

theorem core_arithmetic_eq_of_matrix_lem_776 (d : ConvexMeasureNs62 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    {idealDef_250 : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ}
    (hQP : idealDef_250 * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = 1) (hPQ : (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) * idealDef_250 = 1)
    (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    tor d (F.CombinatoricsGraphNs172 a c n) (F.matrixDef_382 a c n) =
      tor d (F.CombinatoricsGraphNs172 a c n) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) - tor d (F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1)) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) +
        (F.E.rho ((k * (2 * F.MatrixLinearNs1918)) - n) * Real.log (F.IsMatrixAbsProdNeZeroPred a c n) +
          A.tau_2 (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) ((k * (2 * F.MatrixLinearNs1918)) - n)) (F.E.polynomialRingsDef_1168 ((k * (2 * F.MatrixLinearNs1918)) - n))) := by
  have hn := n.2
  obtain ⟨lam, val_fld_4140, h_le_hyp_11608, artin_galois_le_lem_3434, -⟩ := abs_prod_ne_of_matrix_lem F ha hu c n hPQ
  have hp : F.E.MatrixLinearNs2764 (F.coreArithmeticDef_2900 a (F.coreArithmeticDef_12 c n)) := core_arithmetic_prop_lem_2270 F ha hu (F.coreArithmeticDef_12 c n)
  have hW : A.ConvexMeasureNs104 (F.CombinatoricsGraphNs172 a c n) := convex_measure_eq_lem_690 (MatrixLinearNs688.matrix_linear_eq_lem_3304 F) (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)
  have hG : A.ConvexMeasureNs104 (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) := witt_subspace_le_lem_1076 F.E.toData2 F.E.fin _
  have t1 := core_arithmetic_eq_lem_24606 d hW (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) (F.matrixDef_382 a c n * idealDef_250)
  rw [show F.matrixDef_382 a c n * idealDef_250 * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = F.matrixDef_382 a c n by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← core_arithmetic_eq_lem_3110 F a c n,
    prod_mem_of_matrix_lem_16 F ha hu c n hQP hPQ] at t1
  have t2 := core_arithmetic_eq_lem_24606 d hG (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n)
    (k * (2 * F.MatrixLinearNs1918))) (F.matrixDef_382 a c n * idealDef_250)
  have matrix_linear_mem_lem_1776 := MatrixLinearNs688.prod_eq_zero_lem_14 F d (a := a) c n (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) (by omega) hG
  have matrix_linear_ne_zero_lem_38 := MatrixLinearNs688.prod_eq_zero_lem_14 F d (a := a) c n (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918)) (by omega)
    (convex_measure_eq_lem_690 hG (matrix_eq_lem_860 (F.matrixDef_382 a c n * idealDef_250 * matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m)
      (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918))) convex_measure_eq_lem_6724))
  have e1 : tor d (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) (F.matrixDef_382 a c n * idealDef_250 *
      matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918))) =
        tor d (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) (matrixDef_770 (F.coreArithmeticDef_2900 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)) +
          F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * Real.log |(lam : ℝ)| := by
    rw [artin_galois_le_lem_3434, MatrixLinearNs688.matrix_linear_eq_lem_1520 d hG _ h_le_hyp_11608, F.E.witt_subspace_eq_lem_1346 hp]
  have e2 : tor d (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) (matrixDef_770 (F.coreArithmeticDef_2900 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)) =
      A.tau_2 (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)) (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) := by
    have h := matrix_linear_eq_of_matrix_lem_1204 d hG (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n))
    rwa [WittSubspaceNs838.matrix_linear_eq_lem_1740] at h
  have matrix_linear_eq_lem_9940 : |(lam : ℝ)| = F.IsMatrixAbsProdNeZeroPred a c n := by
    rw [← Rat.cast_abs, val_fld_4140, WittSubspaceNs1028.IsMatrixAbsProdNeZeroPred]
    push_cast
    ring
  rw [matrix_linear_eq_lem_9940] at e1
  linarith

theorem log_sum_eq_lem_6 (d : ConvexMeasureNs62 A) {a : ℕ} (ha : 1 ≤ a) :
    tor d F.S (F.PolynomialRingsNs64 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.MatrixLinearNs1918),
      ((2 * F.MatrixLinearNs1918 - j : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((F.E.z v).step ((F.MatrixLinearNs1918 : ℝ) - j))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have det_exists_lem_30 : F.S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.PolynomialRingsNs64 a) ⊥ = ⊥ := by
    refine le_antisymm (le_trans inf_le_right ?_) bot_le
    calc CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.PolynomialRingsNs64 a) ⊥ ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.PolynomialRingsNs64 a) (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (MatrixLinearNs688.IsMatrixLePred26 F a) ⊥) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le
      _ = ⊥ := by rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, MatrixLinearNs688.matrix_linear_ne_zero_lem_102 F ha, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  have h_eq_hyp_4536 : F.PolynomialRingsNs64 a = blockDiagonal fun _ : Fin k =>
      diagonal fun j : Fin (2 * F.MatrixLinearNs1918) => (a : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - j : ℕ) : ℤ)) := by
    ext ⟨j, v⟩ ⟨j', v'⟩
    simp only [WittSubspaceNs1028.PolynomialRingsNs64, diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
    by_cases core_arithmetic_eq_lem_15176 : v = v' <;> by_cases hj : j = j' <;> simp [core_arithmetic_eq_lem_15176, hj]
  have core_arithmetic_eq_lem_15176 : ∀ v, d.matrixDef_868 (matrixDef_52 (F.E.z v) F.MatrixLinearNs1918)
      (diagonal fun j : Fin (2 * F.MatrixLinearNs1918) => (a : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - j : ℕ) : ℤ))) =
      -(Real.log a * ∑ j : Fin (2 * F.MatrixLinearNs1918),
        ((2 * F.MatrixLinearNs1918 - j : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((F.E.z v).step ((F.MatrixLinearNs1918 : ℝ) - j))) := by
    intro v
    unfold matrixDef_52
    rw [CoreArithmeticNs876.matrix_sum_eq_lem_28 d (fun i => (F.E.fin v).2 _) _ (fun j => zpow_ne_zero _ ha0),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_card_lt_hyp_24 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    push_cast
    rw [abs_of_pos (zpow_pos h_card_lt_hyp_24 _), Real.log_zpow]
    push_cast
    ring
  have hvol : d.matrixDef_868 F.S (F.PolynomialRingsNs64 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.MatrixLinearNs1918),
      ((2 * F.MatrixLinearNs1918 - j : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((F.E.z v).step ((F.MatrixLinearNs1918 : ℝ) - j))) := by
    rw [h_eq_hyp_4536]
    unfold WittSubspaceNs1028.S
    rw [CoreArithmeticNs1568.sum_eq_of_matrix_lem_102 d (fun v => by unfold matrixDef_52; exact matrix_linear_prop_lem_1896 fun i => (F.E.fin v).2 _),
      Finset.sum_congr rfl fun v _ => core_arithmetic_eq_lem_15176 v, Finset.sum_neg_distrib, Finset.mul_sum]
  unfold tor
  rw [det_exists_lem_30, MatrixLinearNs688.matrix_linear_eq_lem_11724 F ha, d.matrix_linear_eq_zero_lem_1686, hvol]
  ring

theorem log_prop_of_sum_lem_2 (d : ConvexMeasureNs62 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) :
    ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), tor d (F.CombinatoricsGraphNs172 a c n) (F.matrixDef_382 a c n) =
      A.tau_2 F.MatrixLinearNs16 F.S - Real.log a * ∑ v, ∑ j : Fin (2 * F.MatrixLinearNs1918),
          ((2 * F.MatrixLinearNs1918 - j : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((F.E.z v).step ((F.MatrixLinearNs1918 : ℝ) - j)) +
        ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (F.E.rho ((k * (2 * F.MatrixLinearNs1918)) - n) * Real.log (F.IsMatrixAbsProdNeZeroPred a c n) +
          A.tau_2 (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) ((k * (2 * F.MatrixLinearNs1918)) - n)) (F.E.polynomialRingsDef_1168 ((k * (2 * F.MatrixLinearNs1918)) - n))) := by
  obtain ⟨idealDef_250, hQP, hPQ⟩ := MatrixLinearNs688.matrix_eq_lem_1178 F ha
  have h_eq_hyp_4264 := MatrixLinearNs688.matrix_linear_eq_lem_3304 F
  have h_finrank_sum_mem_hyp : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (tor d (F.CombinatoricsGraphNs172 a c n) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) -
      tor d (F.CombinatoricsGraphNs172 a c ((n : ℕ) + 1)) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a)) =
      tor d (F.CombinatoricsGraphNs172 a c 0) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) -
        tor d (F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918))) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) :=
    (Fin.sum_univ_eq_sum_range (fun j => tor d (F.CombinatoricsGraphNs172 a c j) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) -
      tor d (F.CombinatoricsGraphNs172 a c (j + 1)) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a)) _).trans (Finset.sum_range_sub' _ _)
  have hS0 : F.CombinatoricsGraphNs172 a c 0 = F.S := by
    unfold WittSubspaceNs1028.CombinatoricsGraphNs172
    rw [show F.IsMatrixLtPred14 a c 0 = 0 by ext m artinGaloisDef_1574; simp [WittSubspaceNs1028.IsMatrixLtPred14], CoreArithmeticNs170.Sub.matrix_abs_lt_lem,
      inf_top_eq]
  have h_le_hyp_9800 : F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    haveI : IsEmpty (Fin (k * (2 * F.MatrixLinearNs1918) - k * (2 * F.MatrixLinearNs1918))) := by rw [Nat.sub_self]; infer_instance
    calc F.CombinatoricsGraphNs172 a c (k * (2 * F.MatrixLinearNs1918)) ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.IsMatrixLtPred14 a c (k * (2 * F.MatrixLinearNs1918))) ⊥ := inf_le_right
      _ ≤ CoreArithmeticNs170.Sub.map (idealDef_250 * matrixCoeffDef_6 (∏ m ∈ Finset.range (k * (2 * F.MatrixLinearNs1918)), F.PolynomialRingsChainNs4 a c m)
            (k * (2 * F.MatrixLinearNs1918) - k * (2 * F.MatrixLinearNs1918)) (k * (2 * F.MatrixLinearNs1918))) ⊤ :=
          prod_le_of_matrix_lem_4 F ha hu c le_rfl hQP
      _ = ⊥ := by
          rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (⊤ : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918) - k * (2 * F.MatrixLinearNs1918)))) ⊥,
            CoreArithmeticNs170.Sub.matrix_eq_lem_58]
  have val_fld_2864 : tor d F.S (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = A.tau_2 F.MatrixLinearNs16 F.S + tor d F.S (F.PolynomialRingsNs64 a) := by
    have t0 := core_arithmetic_eq_lem_24606 d h_eq_hyp_4264 (F.PolynomialRingsNs64 a) (matrixMatrixDef_262 ℚ F.MatrixLinearNs16)
    have det_exists_lem_30 : F.S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) ⊥ = ⊥ := by
      refine le_antisymm (le_trans inf_le_right ?_) bot_le
      calc CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) ⊥ ≤
            CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 idealDef_250 ⊥) := CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le
        _ = ⊥ := by rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, hQP, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
    rw [det_exists_lem_30, MatrixLinearNs688.mvpoly_poly_ideal_ne_zero_lem_12, MatrixLinearNs688.matrix_linear_eq_lem_11724 F ha, matrix_linear_eq_of_matrix_lem_1204 d h_eq_hyp_4264] at t0
    linarith
  rw [Finset.sum_congr rfl fun n _ => core_arithmetic_eq_of_matrix_lem_776 F d ha hu c hQP hPQ n, Finset.sum_add_distrib,
    h_finrank_sum_mem_hyp, hS0, h_le_hyp_9800, MatrixLinearNs688.mvpoly_poly_ideal_ne_zero_lem_12, val_fld_2864, log_sum_eq_lem_6 F d ha]
  ring

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
