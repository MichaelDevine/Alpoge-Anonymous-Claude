import Proofs.MatrixLinear.BSum606

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex MatrixLinearNs2372

variable {g r : ℕ}

theorem matrix_linear_eq_of_matrix_lem_992 (x y : artinGaloisDef_1040 g → ℝ) : x ⬝ᵥ J (Fin g) ℝ *ᵥ y = -(y ⬝ᵥ J (Fin g) ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem core_arithmetic_eq_lem_1654 (B : MatrixLinearNs2262 g r ℝ) (m : Fin r → ℝ) (w : artinGaloisDef_1040 g → ℝ) : m ⬝ᵥ Bᵀ *ᵥ w = B *ᵥ m ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem core_arithmetic_eq_lem_7840 (B V : MatrixLinearNs2262 g r ℝ) (m : Fin r → ℝ) :
    m ⬝ᵥ matrixLinearDef_962 B V *ᵥ m = -2 * (B *ᵥ m ⬝ᵥ J (Fin g) ℝ *ᵥ V *ᵥ m) := by
  rw [matrixLinearDef_962, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, core_arithmetic_eq_lem_1654, core_arithmetic_eq_lem_1654,
    matrix_linear_eq_of_matrix_lem_992 (V *ᵥ m)]
  ring

theorem core_arithmetic_eq_lem_670 (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) (y : artinGaloisDef_1040 (g + r) → ℚ) :
    matrixDef_400 (combinatorics_graph_eq_lem_20 1 b c *ᵥ y) = matrixDef_400 y - b *ᵥ complexAnalyticDef_6 y ∧ complexAnalyticDef_6 (combinatorics_graph_eq_lem_20 1 b c *ᵥ y) = complexAnalyticDef_6 y ∧ matrix_det_ne_zero_of_lin_indep_lem_4 (combinatorics_graph_eq_lem_20 1 b c *ᵥ y) =
      matrix_det_ne_zero_of_lin_indep_lem_4 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ matrixDef_400 y - c *ᵥ complexAnalyticDef_6 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ complexAnalyticDef_6 y := by
  have e0 : y ∘ matrix_linear_eq_lem_9940 g r = Sum.elim (matrixDef_400 y) (Sum.elim (matrix_det_ne_zero_of_lin_indep_lem_4 y) (-complexAnalyticDef_6 y)) := by
    funext k
    rcases k with i | j | j
    exacts [rfl, rfl, (neg_neg _).symm]
  have e : (combinatorics_graph_eq_lem_20 1 b c *ᵥ y) ∘ matrix_linear_eq_lem_9940 g r = Sum.elim (matrixDef_400 y - b *ᵥ complexAnalyticDef_6 y) (Sum.elim (matrix_det_ne_zero_of_lin_indep_lem_4 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ matrixDef_400 y -
      c *ᵥ complexAnalyticDef_6 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ complexAnalyticDef_6 y) (-complexAnalyticDef_6 y)) := by
    rw [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e0, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      fromCols_mulVec_sumElim, fromRows_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.mul_one, one_mulVec, zero_mulVec, zero_add, mulVec_neg, neg_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec]
    funext k
    rcases k with i | j | j
    · simp [sub_eq_add_neg]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    · simp
  exact ⟨funext fun i => congrFun e (.inl i), funext fun j => neg_eq_iff_eq_neg.2 (congrFun e (.inr (.inr j))),
    funext fun j => congrFun e (.inr (.inl j))⟩

theorem matrix_eq_lem_2090 : toR (1 : AbelianHeightsNs14 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem core_arithmetic_eq_lem_1828 (h2 : ArtinGaloisNs94) (h3 : IsMatrixLinearIffPred138) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℚ) (b : MatrixLinearNs2262 g r ℚ)
    (c : MatrixLinearNs1734 r ℚ) (hc : c.IsSymm) (hb : ∀ p q : MatrixLinearNs2262 g r ℝ, (matrixLinearDef_962 p q).IsSymm) :
    matrix_linear_ne_zero_lem_22 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c) T) (combinatorics_graph_eq_lem_20 1 b c *ᵥ y) = matrix_linear_ne_zero_lem_22 T y := by
  obtain ⟨a1, a2, -⟩ := (h3 g r).1 T hT
  have a3 := ((h3 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ a2).2.2.2.2 1 (one_mem _) b c hc
  rw [a1, ((h2 g).2.2.1 _).1, matrix_eq_lem_2090, Matrix.one_mul] at a3
  have matrix_linear_eq_lem_2540 : ∀ a b c : ℂ, ex a * b * ex c = ex (a + c) * b := fun a b c => by rw [artin_galois_eq_lem_10166, mul_right_comm]
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (h3 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b)
    (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T)))
    (a2.add (IsSymm.map (A := submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T)) ((hc.map _).add ((hb _ _).smul _)) ofReal))
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_eq_lem_670 b c y
  have matrix_eq_zero_lem_168 : submoduleMatrixMatrixDef_2 (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [submoduleMatrixMatrixDef_2, J, one_apply, apply_ite]
  have witt_subspace_eq_lem_336 : matrix_linear_eq_lem_11738 (matrixDef_400 y - b *ᵥ complexAnalyticDef_6 y) = matrix_linear_eq_lem_11738 (matrixDef_400 y) - submoduleMatrixMatrixDef_2 b *ᵥ matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y) := by
    rw [← sum_eq_of_matrix_lem_212]; funext i; simp [matrix_linear_eq_lem_11738]
  have matrix_linear_ne_zero_lem_334 : matrix_linear_eq_lem_11738 (matrix_det_ne_zero_of_lin_indep_lem_4 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ matrixDef_400 y - c *ᵥ complexAnalyticDef_6 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ complexAnalyticDef_6 y) =
      matrix_linear_eq_lem_11738 (matrix_det_ne_zero_of_lin_indep_lem_4 y) - (submoduleMatrixMatrixDef_2 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ matrix_linear_eq_lem_11738 (matrixDef_400 y) - submoduleMatrixMatrixDef_2 c *ᵥ matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y) +
        (2 : ℝ)⁻¹ • (submoduleMatrixMatrixDef_2 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ submoduleMatrixMatrixDef_2 b *ᵥ matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y) := by
    rw [← matrix_eq_zero_lem_168, show (submoduleMatrixMatrixDef_2 b)ᵀ = submoduleMatrixMatrixDef_2 bᵀ from rfl]
    simp only [← sum_eq_of_matrix_lem_212]
    funext i; simp only [matrix_linear_eq_lem_11738, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [a3, matrix_linear_eq_lem_13050 mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, matrix_linear_eq_lem_13050 hT, g1, g2, coreArithmeticDef_2204, witt_subspace_eq_lem_336, matrix_linear_ne_zero_lem_334, core_arithmetic_le_lem_36, core_arithmetic_le_lem_36, add_mulVec, sub_add_add_cancel, matrix_linear_eq_lem_2540, matrix_linear_eq_lem_2540]
  generalize matrix_linear_eq_lem_11738 (matrixDef_400 y) = x
  generalize matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y) = m
  generalize matrix_linear_eq_lem_11738 (matrix_det_ne_zero_of_lin_indep_lem_4 y) = β
  refine congrArg (ex · * _) ?_
  have k : -((x - submoduleMatrixMatrixDef_2 b *ᵥ m) ⬝ᵥ J (Fin g) ℝ *ᵥ (polynomial_rings_eq_lem_2610 T *ᵥ m + submoduleMatrixMatrixDef_2 b *ᵥ m)) +
      (m ⬝ᵥ (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T)) *ᵥ m + m ⬝ᵥ (β - (submoduleMatrixMatrixDef_2 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ x - submoduleMatrixMatrixDef_2 c *ᵥ m +
        (2 : ℝ)⁻¹ • (submoduleMatrixMatrixDef_2 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ submoduleMatrixMatrixDef_2 b *ᵥ m)) = -(x ⬝ᵥ J (Fin g) ℝ *ᵥ polynomial_rings_eq_lem_2610 T *ᵥ m) + m ⬝ᵥ β := by
    simp only [add_mulVec, smul_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      core_arithmetic_eq_lem_7840, core_arithmetic_eq_lem_1654, smul_eq_mul]
    linarith [matrix_linear_eq_of_matrix_lem_992 (submoduleMatrixMatrixDef_2 b *ᵥ m) x, matrix_linear_eq_of_matrix_lem_992 (submoduleMatrixMatrixDef_2 b *ᵥ m) (submoduleMatrixMatrixDef_2 b *ᵥ m)]
  have k' := congrArg ofReal k
  rw [ofReal_add, ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, sum_eq_lem_1046 m, sum_eq_lem_1046 m, sum_eq_lem_1046 m, matrix_eq_lem_2888] at k'
  rw [add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination (1 / 2 : ℂ) * k'

def coreArithmeticDef_1940 {M : ℕ} (k : tensorLiouvilleDef_74 g r M) : artinGaloisDef_1040 (g + r) → ℚ := Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j => -suppCoeffDef k.1 j)

theorem abs_eq_zero_lem_256 {M : ℕ} (T : ArtinGaloisNs1088 (g + r)) (k : tensorLiouvilleDef_74 g r M) : co M T k = matrix_linear_ne_zero_lem_22 T (coreArithmeticDef_1940 k) := by
  rw [co, coreArithmeticDef_1940]
  congr 3
  funext j
  refine Fin.addCases (fun i => by simp) (fun i => ?_) j
  rcases k with ⟨_ | p, c⟩
  · simp [suppCoeffDef]
  · simp only [Fin.addCases_right, suppCoeffDef, Option.elim]; split_ifs <;> simp

theorem core_arithmetic_eq_zero_lem_586 {M : ℕ} (k : tensorLiouvilleDef_74 g r M) : matrix_linear_eq_lem_11738 (matrixDef_400 (coreArithmeticDef_1940 k)) = (fun i => ((k.2 i : ℕ) : ℝ) / M) ∧ complexAnalyticDef_6 (coreArithmeticDef_1940 k) = suppCoeffDef k.1 ∧
    sumDef (matrix_linear_eq_lem_11738 (matrix_det_ne_zero_of_lin_indep_lem_4 (coreArithmeticDef_1940 k))) = 0 := by
  refine ⟨funext ?_, funext fun j => by simp [complexAnalyticDef_6, coreArithmeticDef_1940], funext fun j => by simp [sumDef, matrix_linear_eq_lem_11738, matrix_det_ne_zero_of_lin_indep_lem_4, coreArithmeticDef_1940]⟩
  rintro (i | i)
  · show ((coreArithmeticDef_1940 k (.inl (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [coreArithmeticDef_1940]
  · show ((coreArithmeticDef_1940 k (.inr (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [coreArithmeticDef_1940]

theorem complex_analytic_eq_lem_226 {M : ℕ} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (k : tensorLiouvilleDef_74 g r M) : co M T k =
    convex_measure_eq_lem_120 M (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ matrix_linear_eq_lem_11738 (suppCoeffDef k.1)) k.2 * ex (sumDef (matrix_linear_eq_lem_11738 (suppCoeffDef k.1)) ⬝ᵥ matrixLinearDef_1370 T *ᵥ sumDef (matrix_linear_eq_lem_11738 (suppCoeffDef k.1)) / 2) := by
  rw [abs_eq_zero_lem_256, matrix_linear_eq_lem_13050 hT, (core_arithmetic_eq_zero_lem_586 k).1, (core_arithmetic_eq_zero_lem_586 k).2.1, (core_arithmetic_eq_zero_lem_586 k).2.2, add_zero]; rfl

theorem core_arithmetic_eq_lem_23640 {M : ℕ} {T : ArtinGaloisNs1088 (g + r)} (hT : T.IsSymm) (k : tensorLiouvilleDef_74 g r M) : co M T k =
    witt_subspace_prop_lem_328 (tau_2 T) (fun i => ((k.2 i : ℕ) : ℝ) / M) (submoduleDef_176 T *ᵥ sumDef (matrix_linear_eq_lem_11738 (suppCoeffDef k.1))) *
      ex (sumDef (matrix_linear_eq_lem_11738 (suppCoeffDef k.1)) ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ sumDef (matrix_linear_eq_lem_11738 (suppCoeffDef k.1)) / 2) := by
  rw [abs_eq_zero_lem_256, sum_eq_lem_480, tsum_congr (matrix_linear_eq_lem_7240 hT _), tsum_mul_right, (core_arithmetic_eq_zero_lem_586 k).1, (core_arithmetic_eq_zero_lem_586 k).2.1,
    (core_arithmetic_eq_zero_lem_586 k).2.2, add_zero]; rfl

theorem core_arithmetic_eq_lem_15104 {M : ℕ} (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = IsArtinGaloisLePred46 τ fun i => ((c i : ℕ) : ℝ) / M := by
  rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, CoreArithmeticNs4000.sum_eq_lem_1106, core_arithmetic_eq_lem_21248]
  congr 1
  funext i; simp

theorem convex_measure_eq_zero_lem_810 {M : ℕ} (τ : ArtinGaloisNs1088 g) : convex_measure_eq_lem_120 M τ 0 = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ := funext fun c => by
  rw [convex_measure_eq_lem_120, core_arithmetic_le_lem_36, core_arithmetic_eq_lem_15104, add_zero]; simp [torus_fourier_ne_zero_lem]

theorem matrix_linear_eq_lem_7618 {M : ℕ} {T : ArtinGaloisNs1088 (g + r)} (hT : T.IsSymm) (c : MatrixLinearNs1568 g M) : co M T (none, c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c := by
  have : sumDef (matrix_linear_eq_lem_11738 (suppCoeffDef (none : complexAnalyticDef_96 r))) = 0 := funext fun j => by simp [sumDef, matrix_linear_eq_lem_11738, suppCoeffDef]
  rw [core_arithmetic_eq_lem_23640 hT, this, mulVec_zero, zero_dotProduct, zero_div, torus_fourier_ne_zero_lem, mul_one, core_arithmetic_eq_lem_15104, combinatorics_graph_eq_lem_2566]

section Prod
variable {g₁ r₁ : ℕ}

theorem core_arithmetic_eq_lem_16738 {s : ArtinGaloisNs1088 (g₁ + r₁)} {T : ArtinGaloisNs1088 (g + r)} (hs : s ∈ absDef_574 g₁ r₁) (hT : T ∈ absDef_574 g r)
    (y : artinGaloisDef_1040 ((g₁ + g) + (r₁ + r)) → ℚ) : matrix_linear_ne_zero_lem_22 (zmodDef_96 s T) y =
      matrix_linear_ne_zero_lem_22 s (y ∘ Sum.map (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl) (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl)) *
        matrix_linear_ne_zero_lem_22 T (y ∘ Sum.map (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr) (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr)) := by
  rw [sum_eq_lem_480, sum_eq_lem_480, sum_eq_lem_480, tsum_mul_tsum_of_summable_norm (norm_eq_lem_258 hs _) (norm_eq_lem_258 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have d : ∀ {R : Type} [CommRing R] (u v : Fin ((g₁ + g) + (r₁ + r)) → R), u ⬝ᵥ v =
      (u ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl) ⬝ᵥ (v ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl) +
        (u ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr) ⬝ᵥ (v ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr) := fun u v =>
    ((convex_measure_eq_lem_4402 g₁ r₁ g r).sum_comp fun k => u k * v k).symm.trans (Fintype.sum_sum_type _)
  have u1 : sumDef_606 y (Fin.appendEquiv g₁ g n) ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl =
      sumDef_606 (y ∘ Sum.map (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl) (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl)) n.1 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [convex_measure_eq_lem_4402]
  have core_arithmetic_eq_lem_20322 : sumDef_606 y (Fin.appendEquiv g₁ g n) ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr =
      sumDef_606 (y ∘ Sum.map (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr) (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr)) n.2 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [convex_measure_eq_lem_4402]
  have m : ∀ u : Fin ((g₁ + g) + (r₁ + r)) → ℂ, (zmodDef_96 s T *ᵥ u) ∘ convex_measure_eq_lem_4402 g₁ r₁ g r =
      Sum.elim (s *ᵥ (u ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl)) (T *ᵥ (u ∘ convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr)) := fun u => by
    rw [zmodDef_96, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  rw [matrixLinearDef_1064, matrixLinearDef_1064, matrixLinearDef_1064, ← artin_galois_eq_lem_10166, d, d (sumDef_606 _ _), d (matrix_linear_eq_lem_11738 _), ← Function.comp_assoc (zmodDef_96 s T *ᵥ _),
    ← Function.comp_assoc (zmodDef_96 s T *ᵥ _), m, Sum.elim_comp_inl, Sum.elim_comp_inr, ← u1, ← core_arithmetic_eq_lem_20322]
  congr 1
  simp only [ofReal_add, ofReal_div, ofReal_ofNat]
  have k : ∀ a b c d e f : ℂ, (a + b) / 2 + (c + d + (e + f) / 2) = a / 2 + (c + e / 2) + (b / 2 + (d + f / 2)) :=
    fun a b c d e f => by ring
  exact k _ _ _ _ _ _

theorem complex_analytic_exists_lem : Function.Injective (suppCoeffDef : complexAnalyticDef_96 r → Fin r → ℚ) := by
  have k : ∀ p q : {p : Fin r × Fin r // p.1 ≤ p.2}, suppCoeffDef (some p) = suppCoeffDef (some q) → ∀ j,
      j = p.1.1 ∨ j = p.1.2 → j = q.1.1 ∨ j = q.1.2 := fun p q h j hj => by
    by_contra hc
    simpa only [suppCoeffDef, Option.elim, if_pos hj, if_neg hc, one_ne_zero] using congrFun h j
  rintro (_ | p) (_ | q) h
  · rfl
  · simpa [suppCoeffDef] using congrFun h q.1.1
  · simpa [suppCoeffDef] using congrFun h p.1.1
  · have h1 := k p q h _ (.inl rfl)
    have h2 := k p q h _ (.inr rfl)
    have h3 := k q p h.symm _ (.inl rfl)
    have h4 := k q p h.symm _ (.inr rfl)
    have h5 := p.2
    have core_arithmetic_eq_lem_23628 := q.2
    simp only [Fin.ext_iff, Fin.le_def] at h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem abs_eq_lem_238 {R : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) (o : complexAnalyticDef_96 R) : ∃ o' : complexAnalyticDef_96 r, suppCoeffDef o' = suppCoeffDef o ∘ f := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl⟩
  have hi := fun j k => hf.injective.eq_iff (a := j) (b := k)
  by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(a, b), hf.le_iff_le.1 h⟩, funext fun j => by simp [suppCoeffDef, hi]⟩
  · obtain ⟨a, rfl⟩ := ha
    exact ⟨some ⟨(a, a), le_rfl⟩, funext fun j => by simp [suppCoeffDef, hi, not_exists.1 hb j]⟩
  · obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(b, b), le_rfl⟩, funext fun j => by simp [suppCoeffDef, hi, not_exists.1 ha j]⟩
  · exact ⟨none, funext fun j => by simp [suppCoeffDef, not_exists.1 ha j, not_exists.1 hb j]⟩

theorem core_arithmetic_eq_of_zmod_lem_216 {R r' : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) {f' : Fin r' → Fin R} (hd : ∀ j i, f' j ≠ f i)
    (o' : complexAnalyticDef_96 r) : ∃ o : complexAnalyticDef_96 R, suppCoeffDef o ∘ f = suppCoeffDef o' ∧ suppCoeffDef o ∘ f' = suppCoeffDef none := by
  rcases o' with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some ⟨(f a, f b), hf.monotone h⟩, funext fun j => by simp [suppCoeffDef, hf.injective.eq_iff],
      funext fun j => by simp [suppCoeffDef, hd]⟩

end Prod

theorem core_arithmetic_eq_lem_15202 (h2 : ArtinGaloisNs94) (hA : MatrixLinearNs1428.HasSumDerivExpStruct) (h1 : IsMatrixLinearIffPred110) (h3 : IsMatrixLinearIffPred138) : WittSubspaceNs1172 := by
  have hc : ∀ {κ : Type} (m : κ → ℚ), sumDef (matrix_linear_eq_lem_11738 m) = fun j => (m j : ℂ) := fun m => funext fun j => by simp [sumDef, matrix_linear_eq_lem_11738]
  refine fun g r => ⟨fun T hT => ⟨fun x b m => ?_, fun y b c hc => core_arithmetic_eq_lem_1828 h2 h3 hT y b c hc fun p q =>
    ((h1 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1, matrix_eq_lem_646 hA hT, fun M k => ⟨?_, matrix_linear_eq_lem_7618 hT.1 _⟩⟩, fun g₁ r₁ M => ?_⟩
  · have e : ∀ k, (Sum.elim x (Sum.elim b (-m)) ∘ (matrix_linear_eq_lem_9940 g r).symm) (matrix_linear_eq_lem_9940 g r k) = Sum.elim x (Sum.elim b (-m)) k :=
      fun k => by simp
    generalize Sum.elim x (Sum.elim b (-m)) ∘ (matrix_linear_eq_lem_9940 g r).symm = Y at e ⊢
    rw [matrix_linear_eq_lem_13050 hT, show matrixDef_400 Y = x from funext fun i => e (.inl i), show matrix_det_ne_zero_of_lin_indep_lem_4 Y = b from funext fun j => e (.inr (.inl j)),
      show complexAnalyticDef_6 Y = m from funext fun j => neg_eq_iff_eq_neg.2 (e (.inr (.inr j))), hc, hc]
    rfl
  · rw [complex_analytic_eq_lem_226 hT, hc]; rfl
  · have s1 : StrictMono (Fin.castAdd r : Fin r₁ → _) := Fin.strictMono_castAdd r
    have s2 : StrictMono (Fin.natAdd r₁ : Fin r → _) := Fin.strictMono_natAdd r₁
    have hd : ∀ (j : Fin r) (i : Fin r₁), Fin.natAdd r₁ j ≠ Fin.castAdd r i := fun j i h => by
      have := congrArg Fin.val h
      have := i.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    choose ρ₁ h_le_hyp_12318 using abs_eq_lem_238 s1
    choose ρ₂ h_le_hyp_13762 using abs_eq_lem_238 s2
    refine ⟨fun k => (ρ₁ k.1, k.2 ∘ Sum.map (Fin.castAdd g) (Fin.castAdd g)),
      fun k => (ρ₂ k.1, k.2 ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)), fun s hs T hT k => ?_, fun k₁ k₂ h => ?_⟩
    · rw [abs_eq_zero_lem_256, abs_eq_zero_lem_256, abs_eq_zero_lem_256, core_arithmetic_eq_lem_16738 hs hT]
      congr 2 <;> funext j <;> rcases j with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [coreArithmeticDef_1940, convex_measure_eq_lem_4402, h_le_hyp_12318, h_le_hyp_13762]
    · obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ : ∃ o : complexAnalyticDef_96 (r₁ + r), suppCoeffDef o ∘ Fin.castAdd r = suppCoeffDef k₁.1 ∧ suppCoeffDef o ∘ Fin.natAdd r₁ = suppCoeffDef k₂.1 := by
        rcases h with h | h <;> rw [h]
        exacts [(core_arithmetic_eq_of_zmod_lem_216 s2 (fun j i => (hd i j).symm) _).imp fun _ => And.symm, core_arithmetic_eq_of_zmod_lem_216 s1 hd _]
      refine ⟨(o, Sum.elim (Fin.append (k₁.2 ∘ .inl) (k₂.2 ∘ .inl)) (Fin.append (k₁.2 ∘ .inr) (k₂.2 ∘ .inr))),
        Prod.ext (complex_analytic_exists_lem ((h_le_hyp_12318 o).trans matrix_linear_le_lem_2040)) (funext ?_), Prod.ext (complex_analytic_exists_lem ((h_le_hyp_13762 o).trans polynomial_rings_le_lem_1078)) (funext ?_)⟩ <;>
        rintro (i | i) <;> simp

end OptimalSubvarieties.B
