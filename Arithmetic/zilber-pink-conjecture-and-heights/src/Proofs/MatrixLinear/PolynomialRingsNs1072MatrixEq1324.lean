import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero
import Proofs.CombinatoricsGraph.PolynomialRingsNs1072ConvexMeasureNs1988
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CombinatoricsGraph.YMvpolyPolySupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Metric Polynomial PureShimura.L
open PureShimura.PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {D : PolynomialRingsNs280} {V : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {N N' : ℕ} {α α' : CoreArithmeticNs1920 D.n ℚ}

theorem matrix_eq_lem_1324 {n : ℕ} (A B : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_2202 (α β : CoreArithmeticNs1920 D.n ℚ) : polynomial_rings_eq_of_matrix_lem_166 (α * β) = polynomial_rings_eq_of_matrix_lem_166 α * polynomial_rings_eq_of_matrix_lem_166 β := Matrix.map_mul (f := Rat.castHom ℂ)
variable (D) in
structure MatrixLinearNs2466 (N : ℕ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop where
  hom : D.Hom D α
  det : α.det ≠ 0
  int : 0 < N ∧ ∃ A, matrixMatrixDef_106 A = (N : ℚ) • α
theorem MatrixLinearNs2466.mul (h : MatrixLinearNs2466 D N α) (h' : MatrixLinearNs2466 D N' α') : MatrixLinearNs2466 D (N * N') (α * α') := by
  obtain ⟨a, A, e⟩ := h.int
  obtain ⟨a', A', e'⟩ := h'.int
  refine ⟨⟨MatrixLinearNs2814.mul h.hom.1 h'.hom.1, fun y hy => ?_⟩, (det_mul _ _).trans_ne (mul_ne_zero h.det h'.det), mul_pos a a', A * A', ?_⟩
  · show submoduleMatrixMatrixDef_2 (α * α') *ᵥ y ∈ D.X
    rw [matrix_eq_lem_2850, ← mulVec_mulVec]
    exact h.hom.2 _ (h'.hom.2 y hy)
  · rw [matrix_eq_lem_1324, e, e', smul_mul_smul_comm, Nat.cast_mul]
theorem MatrixLinearNs2466.submoduleDef_162 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : MatrixLinearNs2466 D 1 (submoduleDef_162 γ) :=
  ⟨⟨matrix_linear_eq_lem_11240 h, fun y hy => (congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) y).symm ▸ WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 h hy⟩, (isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 (R := ℚ) γ).1).ne_zero,
    one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
theorem MatrixLinearNs2466.deriv_norm_integral_le_lem_2 (h : MatrixLinearNs2466 D N α) : CoreArithmeticNs3878 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2 * N) α := by
  obtain ⟨a, A, e⟩ := h.int
  have linear_recurrence_eq_lem_476 : ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℚ) D.mem)
  have IsSchemesCurvesNeZeroPred10 : ∀ (k : ℤ) (M : CoreArithmeticNs1920 D.n ℤ), matrixMatrixDef_106 (k • M) = (k : ℚ) • matrixMatrixDef_106 M := fun k M => Matrix.ext fun i j => Int.cast_mul _ _
  have u := mul_nonsing_inv α h.det.isUnit
  have linear_recurrence_eq_lem_486 : αᵀ * matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ) = matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ) * α⁻¹ := by
    have : αᵀ * matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ) * α = matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ) := MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.hom.1 u
    rw [← mul_one (αᵀ * _), ← u, ← mul_assoc, this]
  have linear_recurrence_eq_lem_500 : matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ).adjugate * matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ) = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) • 1 := by
    rw [← matrix_eq_lem_1324, adjugate_mul, IsSchemesCurvesNeZeroPred10]; exact congrArg _ (Matrix.map_one _ Int.cast_zero Int.cast_one)
  have linear_recurrence_eq_lem_320 : matrixMatrixDef_106 Aᵀ = (N : ℚ) • αᵀ := congrArg transpose e
  have c : (((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2 * N : ℕ) : ℚ) = (matrix_linear_mem_lem_2370 D.L ℤ).det * ((matrix_linear_mem_lem_2370 D.L ℤ).det * N) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]
  refine ⟨mul_pos (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 linear_recurrence_eq_lem_476)) 2) a, h.det, (matrix_linear_mem_lem_2370 D.L ℤ).det • (matrix_linear_mem_lem_2370 D.L ℤ).det • A,
    (matrix_linear_mem_lem_2370 D.L ℤ).det • ((matrix_linear_mem_lem_2370 D.L ℤ).adjugate * (Aᵀ * matrix_linear_mem_lem_2370 D.L ℤ)), ?_, ?_⟩
  · rw [IsSchemesCurvesNeZeroPred10, IsSchemesCurvesNeZeroPred10, e, c, mul_smul, mul_smul]
  · rw [IsSchemesCurvesNeZeroPred10, matrix_eq_lem_1324, matrix_eq_lem_1324, linear_recurrence_eq_lem_320, smul_mul_assoc, linear_recurrence_eq_lem_486, mul_smul_comm, ← mul_assoc, linear_recurrence_eq_lem_500, smul_mul_assoc, one_mul, c, mul_smul, mul_smul,
      smul_comm (N : ℚ)]

theorem core_arithmetic_prop_of_tendsto_lem_2 (o : D.ArtinGaloisNs1668 V y) {a : IsPolynomialRingsEqPred490 D.n ℚ} (ha : a ∈ V) (h : α ∈ Algebra.adjoin ℚ {ad D.L ℚ a})
    (f : ∀ b, ad D.L ℚ a *ᵥ b = 0 → α *ᵥ b = b) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x - y ∈ matrixLinearDef_666 V) : submoduleMatrixMatrixDef_2 α *ᵥ x - y ∈ matrixLinearDef_666 V := by
  rcases eq_or_ne a 0 with rfl | a0
  · rw [show α = 1 from ext_iff_mulVec.2 fun b => (f b (by rw [sum_eq_zero_lem_176, zero_mulVec])).trans (one_mulVec b).symm, matrix_eq_lem_870, one_mulVec]
    exact hx
  have st : ∀ v ∈ matrixLinearDef_666 V, submoduleMatrixMatrixDef_2 (ad D.L ℚ a) *ᵥ v ∈ matrixLinearDef_666 V := fun v core_arithmetic_eq_lem_15176 => by rw [← matrix_eq_lem_2154]; exact matrix_linear_iff_lem_510 o.2.1 _ (submodule_iff_lem_144 ha) v core_arithmetic_eq_lem_15176
  have s0 : submoduleMatrixMatrixDef_2 (ad D.L ℚ a) *ᵥ x ∈ matrixLinearDef_666 V := by
    rw [← sub_add_cancel x y, mulVec_add]
    refine add_mem (st _ hx) ?_
    rw [← matrix_eq_lem_2154, matrix_eq_lem_1910]
    exact neg_mem (o.2.2 a ha)
  have k : ∃ c : ℚ, α *ᵥ a = c • a ∧ submoduleMatrixMatrixDef_2 α *ᵥ x - (c : ℝ) • x ∈ matrixLinearDef_666 V ∧ ∀ v ∈ matrixLinearDef_666 V, submoduleMatrixMatrixDef_2 α *ᵥ v ∈ matrixLinearDef_666 V := by
    clear f
    induction h using Algebra.adjoin_induction with
    | mem β m =>
      obtain rfl := Set.mem_singleton_iff.1 m
      exact ⟨0, (matrix_linear_eq_zero_lem_986 a).trans (zero_smul _ _).symm, by rwa [Rat.cast_zero, zero_smul, sub_zero], st⟩
    | algebraMap r =>
      have e : ∀ v : IsPolynomialRingsEqPred490 D.n ℝ, submoduleMatrixMatrixDef_2 (algebraMap ℚ (CoreArithmeticNs1920 D.n ℚ) r) *ᵥ v = (r : ℝ) • v := fun v => by
        rw [algebraMap_eq_diagonal, submoduleMatrixMatrixDef_2, diagonal_map Rat.cast_zero]
        exact funext fun i => mulVec_diagonal _ _ _
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by rw [e, sub_self]; exact zero_mem _,
        fun v core_arithmetic_eq_lem_15176 => by rw [e]; exact Submodule.smul_mem _ _ core_arithmetic_eq_lem_15176⟩
    | add β β' _ _ i i' =>
      obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      have e : submoduleMatrixMatrixDef_2 (β + β') = submoduleMatrixMatrixDef_2 β + submoduleMatrixMatrixDef_2 β' := Matrix.ext fun _ _ => Rat.cast_add _ _
      refine ⟨c + d, by rw [add_mulVec, c1, d1, add_smul], ?_, fun v core_arithmetic_eq_lem_15176 => by rw [e, add_mulVec]; exact add_mem (matrix_linear_eq_lem_12938 v core_arithmetic_eq_lem_15176) (d3 v core_arithmetic_eq_lem_15176)⟩
      rw [e, add_mulVec, Rat.cast_add, add_smul, add_sub_add_comm]
      exact add_mem c2 d2
    | mul β β' _ _ i i' =>
      obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      refine ⟨d * c, by rw [← mulVec_mulVec, d1, mulVec_smul, c1, mul_smul], ?_,
        fun v core_arithmetic_eq_lem_15176 => by rw [matrix_eq_lem_2850, ← mulVec_mulVec]; exact matrix_linear_eq_lem_12938 _ (d3 v core_arithmetic_eq_lem_15176)⟩
      have := add_mem (matrix_linear_eq_lem_12938 _ d2) (Submodule.smul_mem _ (d : ℝ) c2)
      rwa [mulVec_sub, mulVec_smul, smul_sub, sub_add_sub_cancel, mulVec_mulVec, ← matrix_eq_lem_2850, smul_smul, ← Rat.cast_mul] at this
  obtain ⟨c, c1, c2, -⟩ := k
  obtain rfl : 1 = c := smul_left_injective ℚ a0 ((one_smul _ _).trans ((f a (matrix_linear_eq_zero_lem_986 a)).symm.trans c1))
  rw [Rat.cast_one, one_smul] at c2
  rw [← sub_add_sub_cancel _ x]
  exact add_mem c2 hx

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
