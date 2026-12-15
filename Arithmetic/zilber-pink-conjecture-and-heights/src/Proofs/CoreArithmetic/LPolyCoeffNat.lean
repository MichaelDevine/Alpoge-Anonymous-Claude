import Proofs.CoreArithmetic.LCoreArithmetic1290
import Proofs.TensorLiouville.NMatrixLinearLe

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def IsPolyCoeffNatDegNeZeroPred (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def CoreArithmeticNs158 (c : Fin n → ℂ) : Prop := IsPolyCoeffNatDegNeZeroPred L c * IsPolyCoeffNatDegNeZeroPred L c * IsPolyCoeffNatDegNeZeroPred L c = IsPolyCoeffNatDegNeZeroPred L c
variable (L) in
def CoreArithmeticNs3786 (c v : Fin n → ℂ) : Prop := coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred L c) *ᵥ v = v

theorem core_arithmetic_eq_lem_23454 {y : Fin n → ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) : CoreArithmeticNs158 L (mvpoly_poly_eq_lem_10 y) := by
  rw [CoreArithmeticNs158, ← pow_three', IsPolyCoeffNatDegNeZeroPred, smul_pow, matrix_linear_eq_lem_2648 h, I_pow_three, neg_smul_neg]
theorem core_arithmetic_eq_lem_12116 (c : Fin n → ℂ) : IsPolyCoeffNatDegNeZeroPred L c * IsPolyCoeffNatDegNeZeroPred L c = -ad L ℂ c ^ 2 := by
  rw [IsPolyCoeffNatDegNeZeroPred, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem core_arithmetic_eq_lem_25652 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.pm y = coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) := by
  rw [coreArithmeticDef_1290, core_arithmetic_eq_lem_12116, ← sub_eq_add_neg]; rfl
theorem core_arithmetic_iff_lem_1020 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.mvpoly_poly_coeff_ne_zero_lem y = coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) := by
  rw [coreArithmeticDef_2384, core_arithmetic_eq_lem_12116, ← neg_add', smul_neg, add_comm]; rfl
theorem polynomial_rings_iff_lem_330 (D : PolynomialRingsNs280) (v : CoreArithmeticNs1920 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.WittSubspacePointsNs4 v y ↔ CoreArithmeticNs2718 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) v := by
  rw [PolynomialRingsNs280.WittSubspacePointsNs4, core_arithmetic_eq_lem_25652, core_arithmetic_iff_lem_1020]; rfl
theorem core_arithmetic_eq_lem_17396 (c w : Fin n → ℂ) : ad L ℂ (IsPolyCoeffNatDegNeZeroPred L c *ᵥ w) = IsPolyCoeffNatDegNeZeroPred L c * ad L ℂ w - ad L ℂ w * IsPolyCoeffNatDegNeZeroPred L c := by
  rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_4996, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem CoreArithmeticNs3786.wt (h : CoreArithmeticNs158 L c) {v : Fin n → ℂ} (u : CoreArithmeticNs3786 L c v) : IsPolyCoeffNatDegNeZeroPred L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, core_arithmetic_eq_lem_3972 h, neg_mulVec, u]
theorem CoreArithmeticNs3786.add {v w : Fin n → ℂ} (u : CoreArithmeticNs3786 L c v) (u' : CoreArithmeticNs3786 L c w) : CoreArithmeticNs3786 L c (v + w) := by rw [CoreArithmeticNs3786, mulVec_add, u, u']
theorem CoreArithmeticNs3786.core_arithmetic_prop_lem_12 {v w : Fin n → ℂ} (u : CoreArithmeticNs3786 L c v) (u' : CoreArithmeticNs3786 L c w) : CoreArithmeticNs3786 L c (v - w) := by rw [CoreArithmeticNs3786, mulVec_sub, u, u']
theorem CoreArithmeticNs3786.rel (h : CoreArithmeticNs158 L c) (u : CoreArithmeticNs3786 L c (c - c')) : IsPolyCoeffNatDegNeZeroPred L c * IsPolyCoeffNatDegNeZeroPred L c' - IsPolyCoeffNatDegNeZeroPred L c' * IsPolyCoeffNatDegNeZeroPred L c = IsPolyCoeffNatDegNeZeroPred L c - IsPolyCoeffNatDegNeZeroPred L c' := by
  have e := core_arithmetic_eq_lem_17396 (L := L) c (c - c')
  rw [u.wt h, matrix_linear_eq_lem_11984, matrix_linear_eq_lem_7996] at e
  simp only [IsPolyCoeffNatDegNeZeroPred] at e ⊢
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem CoreArithmeticNs3786.statement_type_bridge (h : CoreArithmeticNs158 L c) (h' : CoreArithmeticNs158 L c') (u : CoreArithmeticNs3786 L c (c - c')) (v : Fin n → ℂ) : CoreArithmeticNs3786 L c v ↔ CoreArithmeticNs3786 L c' v :=
  ⟨fun k => by rw [CoreArithmeticNs3786, ← k, mulVec_mulVec, (convexMeasureDef_370 h (u.rel h)).2],
    fun k => by rw [CoreArithmeticNs3786, ← k, mulVec_mulVec, (convexMeasureDef_370 h' (matrix_linear_eq_lem_2540 (u.rel h))).2]⟩
theorem MatrixLinearNs2814.IsPolyCoeffNatDegNeZeroPred (a : MatrixLinearNs2814 L g) (e : g * g' = 1) (c : Fin n → ℂ) : IsPolyCoeffNatDegNeZeroPred L (g *ᵥ c) = g * IsPolyCoeffNatDegNeZeroPred L c * g' := by
  rw [PureShimura.L.IsPolyCoeffNatDegNeZeroPred, a.matrix_linear_eq_lem_11628 e, PureShimura.L.IsPolyCoeffNatDegNeZeroPred, mul_smul_comm, smul_mul_assoc]
theorem MatrixLinearNs2814.IsCoreArithmeticLtPred24 (a : MatrixLinearNs2814 L g) (e : g * g' = 1) (h : CoreArithmeticNs158 L c) : CoreArithmeticNs158 L (g *ᵥ c) := by
  rw [CoreArithmeticNs158, a.IsPolyCoeffNatDegNeZeroPred e]; exact core_arithmetic_eq_lem_24374 (mul_eq_one_comm.1 e) h
theorem MatrixLinearNs2814.up (a : MatrixLinearNs2814 L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : CoreArithmeticNs3786 L c v) : CoreArithmeticNs3786 L (g *ᵥ c) (g *ᵥ v) := by
  rw [CoreArithmeticNs3786, a.IsPolyCoeffNatDegNeZeroPred e, core_arithmetic_eq_lem_17558 (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem core_arithmetic_eq_lem_6198 {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : MatrixLinearNs2814 L (matrixLinearDef_1088 (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, sum_eq_zero_lem_176, matrix_linear_eq_lem_4996] at a
  rw [core_arithmetic_eq_lem_13966 h a]
  simp only [matrixLinearDef_1088, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_4996]
theorem complex_analytic_eq_zero_lem_64 {y d : Fin n → ℝ} (h : IsPolyCoeffNatDegNeZeroPred L (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 d = -mvpoly_poly_eq_lem_10 d) : d = 0 := funext fun i => by
  rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158] at h
  simpa [mvpoly_poly_eq_lem_10] using congrArg re (congrFun h i)
theorem matrix_eq_lem_2568 {A v : Matrix (Fin n) (Fin n) ℝ} (k : CoreArithmeticNs2718 (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have witt_subspace_eq_lem_2272 : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have linear_recurrence_eq_lem_486 := congrArg σ k.1
  have linear_recurrence_eq_lem_500 := congrArg σ k.2
  simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, witt_subspace_eq_lem_2272] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) linear_recurrence_eq_lem_500 - linear_recurrence_eq_lem_320 + linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_844

theorem matrix_eq_lem_2954 (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498) (z z' : Fin a.m → ℂ) : D.e2 (a.sumDef_266 (z + z')) = D.e2 (a.sumDef_266 z) * D.e2 (a.sumDef_266 z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.sumDef_266 z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, mp]
  have t : ∀ z z' h_step_hyp_54474, ad D.L ℂ (a.sumDef_266 z) * ad D.L ℂ (a.sumDef_266 z') * ad D.L ℂ (a.sumDef_266 h_step_hyp_54474) = 0 := fun z z' h_step_hyp_54474 => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.polynomialRingsDef_124 _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.sumDef_266 z)) (ad D.L ℂ (a.sumDef_266 z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, (a.polynomialRingsDef_124 i j i).1, sum_eq_zero_lem_176])
  show matrixLinearDef_1088 _ = matrixLinearDef_1088 _ * matrixLinearDef_1088 _
  rw [← core_arithmetic_eq_lem_11994 k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem core_arithmetic_mem_lem_478 : N.IsArtinGaloisExistsPred448 := fun D => by
  have IsCoreArithmeticLtPred24 : ∀ {y}, y ∈ D.X → CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 y) := fun h => core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.IsTensorLiouvilleMemPred2 D g x y ↔ y ∈ D.X ∧ CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x) := fun g x y => by
    rw [N.IsTensorLiouvilleMemPred2, core_arithmetic_iff_lem_1020]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (core_arithmetic_eq_lem_2490 h), core_arithmetic_eq_lem_6198 h⟩, matrix_eq_lem_2954 D, fun x hx => ?_⟩
  have matrix_linear_eq_lem_2250 : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (matrix_linear_eq_lem_4560 matrix_linear_eq_lem_2250), matrix_linear_eq_lem_8440 matrix_linear_eq_lem_2250⟩, fun ξ h => ?_,
    fun v k => matrix_eq_lem_2568 (by rwa [polynomial_rings_iff_lem_330, IsPolyCoeffNatDegNeZeroPred, matrix_eq_lem_400] at k), fun g y a t => ?_⟩
  · have e := core_arithmetic_eq_lem_17396 (L := D.L) (mvpoly_poly_eq_lem_10 x) ξ
    rw [show IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, core_arithmetic_eq_lem_25652, core_arithmetic_eq_lem_1734 (IsCoreArithmeticLtPred24 hx), ← core_arithmetic_eq_lem_25652, h]] at e
    have c : _ * _ * _ = _ := IsCoreArithmeticLtPred24 hx
    exact (sum_le_lem_4 (H := -IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : MatrixLinearNs2814 D.L g := a.2
  have c' := a2.IsCoreArithmeticLtPred24 e (IsCoreArithmeticLtPred24 hx)
  have u := (t.2.statement_type_bridge (IsCoreArithmeticLtPred24 t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.statement_type_bridge (IsCoreArithmeticLtPred24 t.1) c' _).2 ((t'.2.statement_type_bridge (IsCoreArithmeticLtPred24 t'.1) c' _).1 t'.2)).core_arithmetic_prop_lem_12 t.2).wt (IsCoreArithmeticLtPred24 t.1)
    rw [sub_sub_sub_cancel_right, show mvpoly_poly_eq_lem_10 y' - mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (complex_analytic_eq_zero_lem_64 this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : MatrixLinearNs2814 D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.statement_type_bridge (IsCoreArithmeticLtPred24 hy') (a3.IsCoreArithmeticLtPred24 e' (IsCoreArithmeticLtPred24 t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.core_arithmetic_prop_lem_12 ((k.statement_type_bridge (IsCoreArithmeticLtPred24 hy') (a3.IsCoreArithmeticLtPred24 e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [polynomial_rings_iff_lem_330, polynomial_rings_iff_lem_330, ← core_arithmetic_iff_lem_328 (mul_eq_one_comm.1 e) e, ← a2.IsPolyCoeffNatDegNeZeroPred e]
    exact ⟨CoreArithmeticNs2718.mvpoly_poly_eq_lem_4 (IsCoreArithmeticLtPred24 t.1) c' (t.2.rel (IsCoreArithmeticLtPred24 t.1)), CoreArithmeticNs2718.mvpoly_poly_eq_lem_4 c' (IsCoreArithmeticLtPred24 t.1) (matrix_linear_eq_lem_2540 (t.2.rel (IsCoreArithmeticLtPred24 t.1)))⟩

end PureShimura.L
