import Proofs.PolynomialRings.PolynomialRingsNs58ConvexMeasureEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure MatrixLinearNs44 : Prop where
  sqrtNormIntegralDef : ArtinGaloisNs94
  a2 : MatrixLinearNs2
  m1 : IsMatrixLinearIffPred110
  log_sum_prod_exists_lem : IsMatrixLinearIffPred122
  abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138
  val_fld_1812 : IsDetIffPred6

theorem matrix_linear_eq_lem_6006 {G : ℕ} (γ : AbelianHeightsNs14 G ℤ) (T : ArtinGaloisNs1088 G) : arithmeticAction γ T = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ) T := by
  have : (combinatoricsGraphDef_32 γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by ext i j; simp [combinatoricsGraphDef_32]
  rw [artinGaloisDef_1512, this]; rfl
theorem combinatorics_graph_eq_lem_5380 {R : Type} [Field R] (γ : AbelianHeightsNs14 g R) (b : MatrixLinearNs2262 g r R) (c : MatrixLinearNs1734 r R) (i : artinGaloisDef_1040 g) (j : Fin r) :
    combinatorics_graph_eq_lem_20 γ b c (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = b i j := by simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]
theorem combinatorics_graph_eq_lem_4986 {R : Type} [Field R] (γ : AbelianHeightsNs14 g R) (b : MatrixLinearNs2262 g r R) (c : MatrixLinearNs1734 r R) (i j : Fin r) :
    combinatorics_graph_eq_lem_20 γ b c (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) i j := by
  simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]
theorem MatrixLinearNs1276.mul {γ δ : IsMultiplicativeSpectrumPoint (g + r)} (a : MatrixLinearNs1276 γ) (b : MatrixLinearNs1276 δ) : MatrixLinearNs1276 (γ * δ) := fun j => by
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, ← Matrix.mulVec_mulVec, b j, a j]
theorem MatrixLinearNs1276.core_arithmetic_eq_lem_90 {γ : IsMultiplicativeSpectrumPoint (g + r)} (a : MatrixLinearNs1276 γ) : MatrixLinearNs1276 γ⁻¹ := fun j => by
  conv_lhs => rw [← a j, Matrix.mulVec_mulVec, PolynomialRingsNs244.matrix_linear_exists_lem_144, Matrix.one_mulVec]
theorem MatrixLinearNs1276.mvpoly_poly_eq_lem : MatrixLinearNs1276 (1 : IsMultiplicativeSpectrumPoint (g + r)) := fun _ => Matrix.one_mulVec _
def matrixLinearDef_836 {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map Int.cast
structure CoreArithmeticNs518 (γ : IsMultiplicativeSpectrumPoint (g + r)) (γ₀ : IsMultiplicativeSpectrumPoint g) (b : MatrixLinearNs2262 g r ℤ) (c : MatrixLinearNs1734 r ℚ) : Prop where
  prop_fld_1120 : MatrixLinearNs1276 γ
  IsMatrixSumEqPred2 : c.IsSymm
  eq : combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) (matrixLinearDef_836 b) c
def mvpolyPolyDef_12 (γ₀ : AbelianHeightsNs14 g ℚ) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) (v : MatrixLinearNs2262 g r ℝ) : MatrixLinearNs1734 r ℝ := submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ₀ * v)
theorem matrix_eq_zero_lem_192 {S : MatrixLinearNs1734 r ℝ} (h : S.IsSymm) : (matrixMatrixDef_14 S).IsSymm := h.map _
theorem matrix_linear_eq_zero_of_matrix_lem_26 {m n : Type} (S : Matrix m n ℝ) : (matrixMatrixDef_14 S).map im = 0 := by ext i j; simp [matrixMatrixDef_14]
theorem CoreArithmeticNs518.hb {γ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ b c} (d : CoreArithmeticNs518 γ γ₀ b c) (i j) :
    b i j = γ.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) :=
  Int.cast_injective (α := ℚ) ((combinatorics_graph_eq_lem_5380 _ (matrixLinearDef_836 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm)
theorem CoreArithmeticNs518.IsPolyCoeffNatDegNeZeroPred {γ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ b c} (d : CoreArithmeticNs518 γ γ₀ b c) (i j) :
    (c - (2 : ℚ)⁻¹ • ((matrixLinearDef_836 b)ᵀ * J (Fin g) ℚ * matrixLinearDef_836 b)) i j = γ.1 (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) :=
  (combinatorics_graph_eq_lem_4986 _ (matrixLinearDef_836 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm

namespace MatrixLinearNs44
variable (H : MatrixLinearNs44)
include H
theorem matrix_linear_mem_lem_2392 (γ : IsMultiplicativeSpectrumPoint g) : combinatoricsGraphDef_32 γ.1 ∈ symplecticGroup (Fin g) ℚ := ((H.sqrtNormIntegralDef g).2.1 γ).1
theorem matrix_linear_exists_lem_938 {γ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ b c} (d : CoreArithmeticNs518 γ γ₀ b c) : artin_galois_mem_lem_1100 γ.1 = γ₀.1 :=
  PolynomialRingsNs244.core_arithmetic_exists_lem_626 ((congrArg artin_galois_mem_lem_1100 d.eq).trans (((H.log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (H.matrix_linear_mem_lem_2392 γ₀) _ _).1)
theorem matrix_linear_exists_lem_22 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) : ∃ γ₀ b c, CoreArithmeticNs518 γ γ₀ b c := by
  obtain ⟨polynomialRingsDef_1072, γ₀, b, c, -, e⟩ := (H.log_sum_prod_exists_lem g r).2.2.1 γ h
  obtain ⟨γ', -, b', c', IsMatrixSumEqPred2, e'⟩ := (((H.log_sum_prod_exists_lem g r).1 ℚ).1 _).1 polynomialRingsDef_1072
  have k := e.symm.trans e'
  have artin_galois_le_lem_2990 : b.map (Int.cast : ℤ → ℚ) = b' := by
    ext i j; exact (combinatorics_graph_eq_lem_5380 _ _ _ i j).symm.trans ((congrFun (congrFun k _) _).trans (combinatorics_graph_eq_lem_5380 _ _ _ i j))
  have mvpoly_poly_eq_lem_1066 : (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c' := sub_left_injective (b := (2 : ℚ)⁻¹ • (b'ᵀ * J (Fin g) ℚ * b')) (by
    ext i j; simp only []; rw [← combinatorics_graph_eq_lem_4986 γ' b' c', ← k, combinatorics_graph_eq_lem_4986, artin_galois_le_lem_2990])
  exact ⟨γ₀, b, c', h, IsMatrixSumEqPred2, mvpoly_poly_eq_lem_1066 ▸ e⟩
theorem PolynomialRingsStruct354 (γ₀ : IsMultiplicativeSpectrumPoint g) (b : MatrixLinearNs2262 g r ℤ) {c : MatrixLinearNs1734 r ℚ} (IsMatrixSumEqPred2 : c.IsSymm)
    (h : ∀ i j, ∃ n : ℤ, (c - (2 : ℚ)⁻¹ • ((matrixLinearDef_836 b)ᵀ * J (Fin g) ℚ * matrixLinearDef_836 b)) i j = n) : ∃ γ, CoreArithmeticNs518 γ γ₀ b c := by
  obtain ⟨γ, p, c', e, IsMvpolyPolyCardExistsPred10⟩ := (H.log_sum_prod_exists_lem g r).2.2.2 γ₀ b (-submoduleMatrixMatrixDef_2 c) (Matrix.IsSymm.neg (IsMatrixSumEqPred2.map _))
  refine ⟨γ, p, IsMatrixSumEqPred2, e.trans (congrArg _ (Matrix.ext fun i j => ?_))⟩
  obtain ⟨n, hn⟩ := h i j
  have a : (c' - (2 : ℚ)⁻¹ • ((matrixLinearDef_836 b)ᵀ * J (Fin g) ℚ * matrixLinearDef_836 b)) i j = ((γ.1 _ _ : ℤ) : ℚ) :=
    (combinatorics_graph_eq_lem_4986 _ (matrixLinearDef_836 b) c' i j).symm.trans (congrFun (congrFun e _) _).symm
  generalize γ.1 _ _ = n' at a
  rw [Matrix.sub_apply] at a hn
  have e1 : c' i j = c i j + ((n' - n : ℤ) : ℚ) := by push_cast; linarith
  have := IsMvpolyPolyCardExistsPred10 i j
  simp only [submoduleMatrixMatrixDef_2, Matrix.neg_apply, Matrix.map_apply, e1, Rat.cast_add, neg_add_cancel_left, Rat.cast_intCast] at this
  have z : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := this.trans_lt (by norm_num)
    exact_mod_cast this)
  rw [e1, z, Int.cast_zero, add_zero]
theorem matrix_exists_lem_92 (γ₀ : AbelianHeightsNs14 g ℚ) (b : MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ} (IsMatrixSumEqPred2 : c.IsSymm) (v : MatrixLinearNs2262 g r ℝ) : (mvpolyPolyDef_12 γ₀ b c v).IsSymm :=
  Matrix.IsSymm.add (IsMatrixSumEqPred2.map _) ((((H.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1).smul _)
theorem rep {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : ∃ τ ∈ absDef_314 g, ∃ (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r), s.IsSymm ∧ T = IsConvexMeasureExistsPred2 τ v s :=
  ⟨_, h.2, _, _, ((H.abelian_heights_eq_lem_2914 g r).1 T h).2.1, ((H.abelian_heights_eq_lem_2914 g r).1 T h).1.symm⟩
section
variable {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : MatrixLinearNs2262 g r ℝ) {s : ArtinGaloisNs1088 r} (hs : s.IsSymm)
include hτ hs
theorem convex_measure_mem_lem_12 : IsConvexMeasureExistsPred2 τ v s ∈ absDef_574 g r := ((H.abelian_heights_eq_lem_2914 g r).2.1 τ hτ v s hs).1
theorem matrix_linear_mem_lem_1160 : tau_2 (IsConvexMeasureExistsPred2 τ v s) = τ := ((H.abelian_heights_eq_lem_2914 g r).2.1 τ hτ v s hs).2.1
theorem matrix_linear_eq_lem_10856 : polynomial_rings_eq_lem_2610 (IsConvexMeasureExistsPred2 τ v s) = v := ((H.abelian_heights_eq_lem_2914 g r).2.1 τ hτ v s hs).2.2.1
theorem matrix_linear_eq_lem_4888 : matrixLinearDef_1370 (IsConvexMeasureExistsPred2 τ v s) = s := ((H.abelian_heights_eq_lem_2914 g r).2.1 τ hτ v s hs).2.2.2.1
theorem convex_measure_eq_lem_7214 (S : ArtinGaloisNs1088 r) : IsConvexMeasureExistsPred2 τ v (s + S) = IsConvexMeasureExistsPred2 τ v s + IsMatrixCoeffMatrixEqZeroPred g S := by
  rw [((H.abelian_heights_eq_lem_2914 g r).1 _ (H.convex_measure_mem_lem_12 hτ v hs)).2.2.2 S, H.matrix_linear_mem_lem_1160 hτ v hs, H.matrix_linear_eq_lem_10856 hτ v hs, H.matrix_linear_eq_lem_4888 hτ v hs]
theorem polynomial_rings_mem_lem_434 {γ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ b c} (d : CoreArithmeticNs518 γ γ₀ b c) : arithmeticAction γ.1 (IsConvexMeasureExistsPred2 τ v s) =
    IsConvexMeasureExistsPred2 (arithmeticAction γ₀.1 τ) (toR (combinatoricsGraphDef_32 γ₀.1) * v + submoduleMatrixMatrixDef_2 (matrixLinearDef_836 b)) (s + matrixMatrixDef_14 (mvpolyPolyDef_12 (combinatoricsGraphDef_32 γ₀.1) (matrixLinearDef_836 b) c v)) := by
  rw [matrix_linear_eq_lem_6006, matrix_linear_eq_lem_6006, d.eq]; exact ((H.abelian_heights_eq_lem_2914 g r).2.1 τ hτ v s hs).2.2.2.2 _ (H.matrix_linear_mem_lem_2392 γ₀) _ _ d.IsMatrixSumEqPred2
end
variable {γ δ : IsMultiplicativeSpectrumPoint (g + r)} {T : ArtinGaloisNs1088 (g + r)}
theorem mvpoly_poly_val_exists_lem_10 (h : MatrixLinearNs1276 γ) (hT : T ∈ absDef_574 g r) : arithmeticAction γ.1 T ∈ absDef_574 g r := by
  rw [matrix_linear_eq_lem_6006]; exact ((H.val_fld_1812 g r T hT).2.2.2 _ ((H.log_sum_prod_exists_lem g r).2.2.1 γ h).1).1
theorem linear_recurrence_eq_lem_954 (h : MatrixLinearNs1276 γ) (h' : MatrixLinearNs1276 δ) (hT : T ∈ absDef_574 g r) : arithmeticAction (δ * γ).1 T = arithmeticAction δ.1 (arithmeticAction γ.1 T) := by
  simp only [matrix_linear_eq_lem_6006]
  rw [show combinatoricsGraphDef_32 (δ * γ).1 = combinatoricsGraphDef_32 δ.1 * combinatoricsGraphDef_32 γ.1 from PolynomialRingsNs244.matrix_eq_lem_772 _ _]
  exact ((H.val_fld_1812 g r T hT).2.2.2 _ ((H.log_sum_prod_exists_lem g r).2.2.1 γ h).1).2.2 _ ((H.log_sum_prod_exists_lem g r).2.2.1 δ h').1
theorem matrix_eq_lem_1976 {γ₀ b c} (d : CoreArithmeticNs518 γ γ₀ b c) (hT : T ∈ absDef_574 g r) : tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (tau_2 T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.polynomial_rings_mem_lem_434 hτ v hs d, H.matrix_linear_mem_lem_1160 hτ v hs,
    H.matrix_linear_mem_lem_1160 (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ) _ (hs.add (matrix_eq_zero_lem_192 (H.matrix_exists_lem_92 _ _ d.IsMatrixSumEqPred2 v)))]
theorem core_arithmetic_eq_lem_76 {γ₀ b c} (d : CoreArithmeticNs518 γ γ₀ b c) (T : ArtinGaloisNs1088 (g + r)) : (den γ.1 T).det = (den γ₀.1 (tau_2 T)).det := by
  rw [(H.abelian_heights_eq_lem_2914 g r).2.2.1 γ d.prop_fld_1120, H.matrix_linear_exists_lem_938 d]
theorem lin_indep_det_exists_of_matrix_lem (h : MatrixLinearNs1276 γ) (hT : T ∈ absDef_574 g r) : (den γ.1 T).det ≠ 0 := by
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 h
  rw [H.core_arithmetic_eq_lem_76 d]; exact (((H.sqrtNormIntegralDef g).2.1 γ₀).2 _ hT.2).1
theorem matrix_linear_eq_lem_5092 (h : MatrixLinearNs1276 γ) (h' : MatrixLinearNs1276 δ) : artin_galois_mem_lem_1100 (δ * γ).1 = artin_galois_mem_lem_1100 δ.1 * artin_galois_mem_lem_1100 γ.1 := by
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 h
  obtain ⟨δ₀, b', c', d'⟩ := H.matrix_linear_exists_lem_22 h'
  refine PolynomialRingsNs244.core_arithmetic_exists_lem_626 ?_
  change artin_galois_mem_lem_1100 (combinatoricsGraphDef_32 (δ.1 * γ.1)) = _
  rw [H.matrix_linear_exists_lem_938 d, H.matrix_linear_exists_lem_938 d', PolynomialRingsNs244.matrix_eq_lem_772, PolynomialRingsNs244.matrix_eq_lem_772, d.eq, d'.eq, (((H.log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (H.matrix_linear_mem_lem_2392 δ₀) _ _).2.1]
  exact (((H.log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (mul_mem (H.matrix_linear_mem_lem_2392 δ₀) (H.matrix_linear_mem_lem_2392 γ₀)) _ _).1
theorem det_eq_lem_2 (h : MatrixLinearNs1276 γ) (h' : MatrixLinearNs1276 δ) (hT : T ∈ absDef_574 g r) :
    (den (δ * γ).1 T).det = (den δ.1 (arithmeticAction γ.1 T)).det * (den γ.1 T).det := by
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 h
  obtain ⟨δ₀, b', c', d'⟩ := H.matrix_linear_exists_lem_22 h'
  rw [(H.abelian_heights_eq_lem_2914 g r).2.2.1 _ (MatrixLinearNs1276.mul h' h), H.matrix_linear_eq_lem_5092 h h', H.matrix_linear_exists_lem_938 d, H.matrix_linear_exists_lem_938 d', H.core_arithmetic_eq_lem_76 d, H.core_arithmetic_eq_lem_76 d',
    H.matrix_eq_lem_1976 d hT, ← Matrix.det_mul]
  exact congrArg _ ((((H.sqrtNormIntegralDef g).2.1 γ₀).2 _ hT.2).2 δ₀)
theorem det_norm_eq_lem_20 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (l : ConvexMeasureCellNs8 g M 𝒯) (h : MatrixLinearNs1276 γ) (hT : T ∈ absDef_574 g r) (k : ℕ) :
    ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (arithmeticAction γ.1 T))‖ ^ (2 * k) = ‖(den γ.1 T).det‖ ^ k * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)‖ ^ (2 * k) := by
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 h
  rw [H.matrix_eq_lem_1976 d hT, H.core_arithmetic_eq_lem_76 d, pow_mul, pow_mul, (H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ₀ (tau_2 T) hT.2, mul_pow]
theorem matrix_linear_eq_lem_7178 (h : MatrixLinearNs1276 γ) (hT : T ∈ absDef_574 g r) : (matrixLinearDef_1370 (arithmeticAction γ.1 T)).map im = (matrixLinearDef_1370 T).map im := by
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 h
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.polynomial_rings_mem_lem_434 hτ v hs d, H.matrix_linear_eq_lem_4888 hτ v hs,
    H.matrix_linear_eq_lem_4888 (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ) _ (hs.add (matrix_eq_zero_lem_192 (H.matrix_exists_lem_92 _ _ d.IsMatrixSumEqPred2 v)))]
  ext i j; simp [matrixMatrixDef_14]
theorem artin_galois_exists_lem_268 (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) : T + IsMatrixCoeffMatrixEqZeroPred g S ∈ absDef_574 g r ∧
    tau_2 (T + IsMatrixCoeffMatrixEqZeroPred g S) = tau_2 T ∧ matrixLinearDef_1370 (T + IsMatrixCoeffMatrixEqZeroPred g S) = matrixLinearDef_1370 T + S ∧
    ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → arithmeticAction γ.1 (T + IsMatrixCoeffMatrixEqZeroPred g S) = arithmeticAction γ.1 T + IsMatrixCoeffMatrixEqZeroPred g S ∧
      (den γ.1 (T + IsMatrixCoeffMatrixEqZeroPred g S)).det = (den γ.1 T).det := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.convex_measure_eq_lem_7214 hτ v hs]
  have e : tau_2 (IsConvexMeasureExistsPred2 τ v (s + S)) = tau_2 (IsConvexMeasureExistsPred2 τ v s) := by rw [H.matrix_linear_mem_lem_1160 hτ v hs, H.matrix_linear_mem_lem_1160 hτ v (hs.add hS)]
  refine ⟨H.convex_measure_mem_lem_12 hτ v (hs.add hS), e, by rw [H.matrix_linear_eq_lem_4888 hτ v hs, H.matrix_linear_eq_lem_4888 hτ v (hs.add hS)], fun γ h => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 h
  rw [H.core_arithmetic_eq_lem_76 d, H.core_arithmetic_eq_lem_76 d, e, H.polynomial_rings_mem_lem_434 hτ v hs d, H.polynomial_rings_mem_lem_434 hτ v (hs.add hS) d, add_right_comm,
    H.convex_measure_eq_lem_7214 (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ) _ (hs.add (matrix_eq_zero_lem_192 (H.matrix_exists_lem_92 _ _ d.IsMatrixSumEqPred2 v)))]
  exact ⟨rfl, rfl⟩
end MatrixLinearNs44

theorem abelian_heights_eq_lem_8 (N : ℕ) (hN : 0 < N) (P : IsMultiplicativeSpectrumPoint (g + r) → Prop) : ∃ G : Set (IsMultiplicativeSpectrumPoint (g + r)), G.Finite ∧
    ∀ γ, P γ → ∃ γ' ∈ G, P γ' ∧ TensorLiouvilleNs68 N (γ'⁻¹ * γ).1 1 ∧ TensorLiouvilleNs68 N (γ * γ'⁻¹).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have : ∀ x : AbelianHeightsNs14 (g + r) (ZMod N), ∃ γ' : IsMultiplicativeSpectrumPoint (g + r), ∀ γ, P γ → PolynomialRingsNs244.matrix_linear_exists_lem_470 N γ.1 = x → P γ' ∧ PolynomialRingsNs244.matrix_linear_exists_lem_470 N γ'.1 = x := fun x => by
    by_cases h : ∃ γ, P γ ∧ PolynomialRingsNs244.matrix_linear_exists_lem_470 N γ.1 = x
    · exact h.imp fun _ a _ _ _ => a
    · exact ⟨1, fun γ a b => absurd ⟨γ, a, b⟩ h⟩
  choose f hf using this
  refine ⟨_, Set.finite_range f, fun γ h => ⟨_, ⟨_, rfl⟩, (hf _ γ h rfl).1, ?_, ?_⟩⟩
  · have := PolynomialRingsNs244.matrix_linear_prop_of_matrix_lem_262 (PolynomialRingsNs244.polynomial_rings_eq_lem_5264 N (f (PolynomialRingsNs244.matrix_linear_exists_lem_470 N γ.1))⁻¹.1) (PolynomialRingsNs244.matrix_eq_lem_1104.2 (hf _ γ h rfl).2.symm)
    rwa [PolynomialRingsNs244.matrix_linear_exists_lem_144] at this
  · have := PolynomialRingsNs244.matrix_linear_prop_of_matrix_lem_262 (PolynomialRingsNs244.matrix_eq_lem_1104.2 (hf _ γ h rfl).2.symm) (PolynomialRingsNs244.polynomial_rings_eq_lem_5264 N (f (PolynomialRingsNs244.matrix_linear_exists_lem_470 N γ.1))⁻¹.1)
    rwa [PolynomialRingsNs244.matrix_linear_eq_lem_11938] at this

section
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {s : Set E}
theorem diff_det_eq_of_matrix_lem_2 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s) :
    DifferentiableOn ℂ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  have p : ∀ (σ : n → n) (u : Finset n), DifferentiableOn ℂ (fun x => ∏ i ∈ u, A x (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp only [Finset.prod_insert ha]; exact (h _ _).mul ih
  exact DifferentiableOn.fun_sum fun σ _ => (p σ _).const_mul _
theorem diff_on_diff_eq_lem_6 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) : DifferentiableOn ℂ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((diff_det_eq_of_matrix_lem_2 h).inv h0).mul (diff_det_eq_of_matrix_lem_2 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [differentiableOn_const _, h a b]
end
theorem diff_on_diff_matrix_eq_lem {G : ℕ} (P Q : ArtinGaloisNs1088 G) (s : Set (Fin G → Fin G → ℂ)) (i j : Fin G) :
    DifferentiableOn ℂ (fun T : Fin G → Fin G → ℂ => (P * Matrix.of T + Q) i j) s := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem diff_on_diff_eq_of_det_lem {G : ℕ} (γ : AbelianHeightsNs14 G ℤ) {s : Set (Fin G → Fin G → ℂ)} (h : ∀ T ∈ s, (den γ (Matrix.of T)).det ≠ 0) :
    DifferentiableOn ℂ (fun (T : Fin G → Fin G → ℂ) i j => arithmeticAction γ (Matrix.of T) i j) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  simp only [arithmeticAction, Matrix.mul_apply (N := (den γ _)⁻¹)]
  exact DifferentiableOn.fun_sum fun k _ => (diff_on_diff_matrix_eq_lem _ _ s i k).mul (diff_on_diff_eq_lem_6 (diff_on_diff_matrix_eq_lem _ _ s) h k j)

end OptimalSubvarieties.PolynomialRingsNs58
