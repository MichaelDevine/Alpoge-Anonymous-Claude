import Proofs.WittSubspace.APolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1720MatrixLinearMvpoly
import Proofs.PolynomialRings.MatrixLinearNs1156MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs1444Rep

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.A
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module
open PolynomialRingsNs606 (CoreArithmeticNs2466)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {π π' g g' : CoreArithmeticNs1920 n K}

variable (L π π') in
structure MatrixLinearNs100 : Prop where
  id : π * π = π
  polynomialRingsDef_692 : πᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * π
  sub : ∀ x, ad L K (π *ᵥ x) * π = π * ad L K (π *ᵥ x)
  cen : ∀ x, ad L K (π *ᵥ x) * π' = 0
  prop_fld_1056 : ∀ c, ad L K c * π = 0 → π' *ᵥ c = c
  o : π * π' = 0
variable (π π') in
def PolynomialRingsNs1822 : NonUnitalSubalgebra K (CoreArithmeticNs1920 n K) where
  carrier := {X | X * π = π * X ∧ X * π' = 0}
  add_mem' a b := ⟨by rw [add_mul, mul_add, a.1, b.1], by rw [add_mul, a.2, b.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  mul_mem' a b := ⟨by rw [mul_assoc, b.1, ← mul_assoc, a.1, mul_assoc], by rw [mul_assoc, b.2, mul_zero]⟩
  smul_mem' c _ a := ⟨by rw [smul_mul_assoc, mul_smul_comm, a.1], by rw [smul_mul_assoc, a.2, smul_zero]⟩
variable (L π π') in
def OptimalSubvarieties (g : CoreArithmeticNs1920 n K) : Prop := MatrixLinearNs2814 L g ∧ g * π = π * g ∧ g * π' = π'
section
omit [CharZero K]
theorem matrix_linear_iff_of_det_lem (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) {y : IsPolynomialRingsEqPred490 n K} (h : ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem matrix_linear_iff_lem_1034 : OptimalSubvarieties L π π' g ↔ MatrixLinearNs2814 L g ∧ g - 1 ∈ PolynomialRingsNs1822 π π' := and_congr_right fun _ => by
  show _ ↔ _ ∧ _
  rw [sub_mul, mul_sub, sub_mul, one_mul, mul_one, one_mul, sub_left_inj, sub_eq_zero]
theorem OptimalSubvarieties.mul (a : OptimalSubvarieties L π π' g) (b : OptimalSubvarieties L π π' g') : OptimalSubvarieties L π π' (g * g') :=
  ⟨a.1.mul b.1, by rw [mul_assoc, b.2.1, ← mul_assoc, a.2.1, mul_assoc], by rw [mul_assoc, b.2.2, a.2.2]⟩
theorem OptimalSubvarieties.mvpoly_poly_eq_lem : OptimalSubvarieties L π π' 1 := ⟨fun x => by simp, by simp, one_mul _⟩
theorem OptimalSubvarieties.pow (a : OptimalSubvarieties L π π' g) (k : ℕ) : OptimalSubvarieties L π π' (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact OptimalSubvarieties.mvpoly_poly_eq_lem
  | succ k ih => rw [pow_succ]; exact ih.mul a
theorem OptimalSubvarieties.core_arithmetic_eq_lem_90 (a : OptimalSubvarieties L π π' g) (i : g * g' = 1) : OptimalSubvarieties L π π' g' := by
  have i' := mul_eq_one_comm.1 i
  refine ⟨a.1.core_arithmetic_eq_lem_90 i, ?_, ?_⟩
  · rw [← mul_one (g' * π), ← i, ← mul_assoc, mul_assoc g', ← a.2.1, ← mul_assoc, i', one_mul]
  · conv_lhs => rw [← a.2.2, ← mul_assoc, i', one_mul]
theorem OptimalSubvarieties.polynomial_rings_exists_lem (a : OptimalSubvarieties L π π' g) {c : IsPolynomialRingsEqPred490 n K} (h : π' *ᵥ c = c) : g *ᵥ c = c := by rw [← h, mulVec_mulVec, a.2.2]
variable (r : MatrixLinearNs100 L π π')
include r
theorem MatrixLinearNs100.pp (x : IsPolynomialRingsEqPred490 n K) : π *ᵥ π *ᵥ x = π *ᵥ x := by rw [mulVec_mulVec, r.id]
theorem MatrixLinearNs100.lin_indep_eq_of_matrix_lem {x : IsPolynomialRingsEqPred490 n K} (h : π *ᵥ x = x) : ad L K x ∈ PolynomialRingsNs1822 π π' := h ▸ ⟨r.sub x, r.cen x⟩
theorem MatrixLinearNs100.matrix_linear_le_of_matrix_lem_2 {x y : IsPolynomialRingsEqPred490 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : π *ᵥ ad L K y *ᵥ x = ad L K y *ᵥ x := by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, m]
theorem MatrixLinearNs100.arithmeticAction {y : IsPolynomialRingsEqPred490 n K} (h : ad L K y * π = π * ad L K y) : ad L K (y - π *ᵥ y) * π = 0 := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, matrix_linear_eq_lem_7996, sub_mulVec, matrix_eq_lem_1910 (π *ᵥ y), mulVec_mulVec y, r.sub, ← mulVec_mulVec, matrix_eq_lem_1910 (π *ᵥ x), mulVec_neg,
    neg_neg, r.matrix_linear_le_of_matrix_lem_2 h (r.pp x), sub_self, zero_mulVec]
theorem MatrixLinearNs100.act' {x y : IsPolynomialRingsEqPred490 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : ad L K (π *ᵥ y) *ᵥ x = ad L K y *ᵥ x := by
  have := congrArg (· *ᵥ x) (r.arithmeticAction h)
  simp only [← mulVec_mulVec, m, matrix_linear_eq_lem_7996, sub_mulVec, zero_mulVec] at this
  exact (sub_eq_zero.1 this).symm
theorem MatrixLinearNs100.matrixLinearDef_2 (x y : IsPolynomialRingsEqPred490 n K) : (π *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, r.polynomialRingsDef_692]
theorem MatrixLinearNs100.convex_measure_mem_lem_12 {x : IsPolynomialRingsEqPred490 n K} : x ∈ LinearMap.range π.mulVecLin ↔ π *ᵥ x = x := ⟨fun ⟨y, e⟩ => e ▸ r.pp y, fun h => ⟨x, h⟩⟩
theorem MatrixLinearNs100.sum_eq_lem_6 : Lie.Sub L (LinearMap.range π.mulVecLin) := fun _ a _ b => r.convex_measure_mem_lem_12.2 (r.matrix_linear_le_of_matrix_lem_2 (r.lin_indep_eq_of_matrix_lem (r.convex_measure_mem_lem_12.1 a)).1 (r.convex_measure_mem_lem_12.1 b))
theorem MatrixLinearNs100.matrix_linear_prop_lem_2132 (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) {y : IsPolynomialRingsEqPred490 n K} (h : ∀ x, π *ᵥ ad L K y *ᵥ π *ᵥ x = ad L K y *ᵥ π *ᵥ x) :
    ad L K y * π = π * ad L K y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← h, ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact matrix_linear_iff_of_det_lem u fun w => by
    rw [← r.matrixLinearDef_2, ← neg_eq_zero, ← matrix_eq_lem_1636, ← h, r.matrixLinearDef_2, mulVec_sub π, r.pp, sub_self, mulVec_zero, dotProduct_zero]
theorem MatrixLinearNs100.core_arithmetic_le_lem_4224 (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (x : IsPolynomialRingsEqPred490 n K) : ad L K (π' *ᵥ x) * π = 0 ∧ π * ad L K (π' *ᵥ x) = 0 := by
  have k : ∀ y, ad L K (π' *ᵥ x) *ᵥ π *ᵥ y = 0 := fun y => by rw [matrix_eq_lem_1910, mulVec_mulVec, r.cen, zero_mulVec, neg_zero]
  exact ⟨ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, k, zero_mulVec], ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact matrix_linear_iff_of_det_lem u fun z => by rw [← r.matrixLinearDef_2, ← neg_eq_zero, ← matrix_eq_lem_1636, k, zero_dotProduct]⟩
end

theorem matrix_linear_eq_lem_3664 (φ : K →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (y : IsPolynomialRingsEqPred490 n K) : φ ∘ (coeff_deg_sum_mem_lem K A *ᵥ y) = A *ᵥ (φ ∘ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem matrix_linear_eq_lem_528 (x : IsPolynomialRingsEqPred490 n ℚ) : coeff_deg_sum_mem_lem K (ad L ℚ x) = ad L K fun i => (x i : K) := matrix_sum_eq_lem_132 _ x
theorem matrix_linear_eq_lem_3606 (A : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : (coeff_deg_sum_mem_lem K A *ᵥ fun i => (x i : K)) = fun i => ((A *ᵥ x) i : K) := sum_eq_lem_322 _ A x
theorem MatrixLinearNs100.map {π π' : CoreArithmeticNs1920 n ℚ} (r : MatrixLinearNs100 L π π') (K : Type) [Field K] [CharZero K] : MatrixLinearNs100 L (coeff_deg_sum_mem_lem K π) (coeff_deg_sum_mem_lem K π') := by
  have k : ∀ x, ad L K (coeff_deg_sum_mem_lem K π *ᵥ x) ∈ PolynomialRingsNs1822 (coeff_deg_sum_mem_lem K π) (coeff_deg_sum_mem_lem K π') := fun x =>
    (Submodule.span_le (p := (PolynomialRingsNs1822 (coeff_deg_sum_mem_lem K π) (coeff_deg_sum_mem_lem K π')).toSubmodule.comap (matrixDef_478 L K ∘ₗ (coeff_deg_sum_mem_lem K π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad L K (coeff_deg_sum_mem_lem K π *ᵥ _) ∈ PolynomialRingsNs1822 _ _
      rw [matrix_linear_eq_lem_3606, ← matrix_linear_eq_lem_528]
      exact ⟨by rw [← map_mul, r.sub, map_mul], by rw [← map_mul, r.cen, map_zero]⟩) ((matrix_linear_mem_of_submodule_lem_112 (U := ⊤)).2 fun _ => trivial)
  refine ⟨by rw [← map_mul, r.id], by rw [← ideal_matrix_prime_exists_lem (Rat.castHom K), ← abs_ne_zero_lem_234, ← map_mul, r.polynomialRingsDef_692, map_mul], fun x => (k x).1,
    fun x => (k x).2, fun c h => funext fun i => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_),
    by rw [← map_mul, r.o, map_zero]⟩
  rw [map_sub, sub_eq_zero]
  refine congrFun ((matrix_linear_eq_lem_3664 φ π' c).trans (r.prop_fld_1056 _ (ext_iff_mulVec.2 fun x => ?_))) i
  rw [← mulVec_mulVec, matrix_eq_lem_1910, ← matrix_linear_eq_lem_3664, matrix_linear_eq_lem_528, ← matrix_linear_eq_lem_3606, matrix_eq_lem_1910, mulVec_mulVec, h, zero_mulVec, zero_mulVec, neg_zero, neg_eq_zero]
  exact funext fun _ => φ.map_zero
theorem OptimalSubvarieties.map {π π' g : CoreArithmeticNs1920 n ℚ} (a : OptimalSubvarieties L π π' g) (K : Type) [Field K] [CharZero K] : OptimalSubvarieties L (coeff_deg_sum_mem_lem K π) (coeff_deg_sum_mem_lem K π') (coeff_deg_sum_mem_lem K g) :=
  ⟨matrix_eq_lem_1494 _ a.1, by rw [← map_mul, a.2.1, map_mul], by rw [← map_mul, a.2.2]⟩

theorem mvpoly_poly_eq_zero_lem_122 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) {D : PolynomialRingsNs280} {U y} (t : D.CoreArithmeticNs236 U y) : ∃ π π', MatrixLinearNs100 D.L π π' ∧ (∀ x, x ∈ U ↔ π *ᵥ x = x) ∧
    ∀ x, x ∈ D.cen U ↔ π' *ᵥ x = x := by
  have u := det_ne_zero_lem_14 (R := ℚ) D.mem
  obtain ⟨N, MatrixLinearNs996, hN⟩ := (core_arithmetic_le_lem_6338 D U _ t.1).1
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun j => hN (Pi.single j 1)
  have N' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  obtain ⟨π, m, k⟩ : ∃ π : CoreArithmeticNs1920 D.n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ x ∈ U, matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = πᵀ *ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x :=
    ⟨of fun i j => (N : ℚ)⁻¹ * submoduleDef_248 (b j) i, fun x => by
      rw [mulVec_eq_sum]; exact sum_mem fun j _ => U.smul_of_tower_mem _ (U.smul_mem (N : ℚ)⁻¹ (mvpoly_poly_eq_lem_1986 j)), fun x a => funext fun j => by
      have := polynomial_rings_eq_lem_4406 j x a
      rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show submoduleDef_248 (Pi.single j 1) = Pi.single j 1 from funext fun i => by
        simp [submoduleDef_248, Pi.single_apply], single_one_dotProduct] at this
      show _ = ((N : ℚ)⁻¹ • submoduleDef_248 (b j)) ⬝ᵥ _
      rw [smul_dotProduct, ← this, inv_smul_smul₀ N']⟩
  have e : matrix_linear_mem_lem_2370 D.L ℚ * π = πᵀ * matrix_linear_mem_lem_2370 D.L ℚ * π := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using k _ (m x)
  have polynomialRingsDef_692 : πᵀ * matrix_linear_mem_lem_2370 D.L ℚ = matrix_linear_mem_lem_2370 D.L ℚ * π := by
    have := congrArg transpose e
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, matrix_eq_zero_lem_248, ← mul_assoc, ← e] at this
  have kf : ∀ x y, (π *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ y = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, polynomialRingsDef_692]
  have f : ∀ x ∈ U, π *ᵥ x = x := fun x a => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero u (by
    rw [mulVec_sub, k x a, mulVec_mulVec, mulVec_mulVec, polynomialRingsDef_692, sub_self]))
  obtain ⟨p, hp⟩ := (D.cen U).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨π', m', f'⟩ : ∃ π' : CoreArithmeticNs1920 D.n ℚ, (∀ x, π' *ᵥ x ∈ D.cen U) ∧ ∀ x ∈ D.cen U, π' *ᵥ x = x :=
    ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ p), fun z => by rw [LinearMap.toMatrix'_mulVec]; exact (p z).2, fun z hz => by
      rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨z, hz⟩)⟩
  refine ⟨π, π', ⟨ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, f _ (m x)], polynomialRingsDef_692, fun x => ext_iff_mulVec.2 fun z => ?_,
    fun x => ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, matrix_linear_iff_lem_1120.1 (m' z) _ (m x), zero_mulVec], fun c h => f' c (matrix_linear_iff_lem_1120.2
      fun x a => by rw [matrix_eq_lem_1910, ← f x a, mulVec_mulVec, h, zero_mulVec, neg_zero]), ext_iff_mulVec.2 fun z => ?_⟩,
    fun x => ⟨f x, fun h => h ▸ m x⟩, fun x => ⟨f' x, fun h => h ▸ m' x⟩⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← f _ (t.1.2.1 _ (m x) _ (m z)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    exact matrix_linear_iff_of_det_lem u fun w => by
      rw [← kf, ← neg_eq_zero, ← matrix_eq_lem_1636, ← f _ (t.1.2.1 _ (m x) _ (m w)), kf, mulVec_sub π, f _ (m z), sub_self, mulVec_zero,
        dotProduct_zero]
  · rw [← mulVec_mulVec, zero_mulVec]
    refine matrix_linear_iff_of_det_lem u fun w => ?_
    rw [← kf]
    have a := ((val_fld_3346 D U y).2 t).2.1.ge (m w)
    generalize π *ᵥ w = v at a
    induction a using Submodule.span_induction with
    | mem v a => obtain ⟨x, a, x', -, rfl⟩ := a; rw [matrix_eq_lem_1636, matrix_linear_iff_lem_1120.1 (m' z) x a, mulVec_zero, dotProduct_zero, neg_zero]
    | zero => exact zero_dotProduct _
    | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

omit [CharZero K] in
theorem matrix_linear_prop_of_det_lem_16 (r : MatrixLinearNs100 L π π') (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (a : MatrixLinearNs2814 L g) (i : g * g' = 1) (h : ∀ x, π *ᵥ x = x → π *ᵥ g *ᵥ x = g *ᵥ x)
    (h' : ∀ x, π *ᵥ x = x → ∃ y, π *ᵥ y = y ∧ g *ᵥ y = x) (c : g * π' = π') : OptimalSubvarieties L π π' g :=
  ⟨a, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← h _ (r.pp x), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine matrix_linear_iff_of_det_lem u fun w => ?_
    obtain ⟨y, e, e'⟩ := h' _ (r.pp w)
    rw [← r.matrixLinearDef_2, ← e', ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a.matrix_linear_mem_lem_2370 i, ← e, r.matrixLinearDef_2, mulVec_sub π, r.pp,
      sub_self, mulVec_zero, dotProduct_zero], c⟩

theorem matrix_linear_exists_lem_112 (A : CoreArithmeticNs1920 n ℚ) : ∃ (d : ℤ) (P : CoreArithmeticNs1920 n ℤ), d ≠ 0 ∧ IsAbsPropPred2 ℚ P = (d : ℚ) • A := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin n × Fin n => A p.1 p.2
  choose T hT using hd
  exact ⟨d, of fun i j => T (i, j), nonZeroDivisors.ne_zero d0, Matrix.ext fun i j => by simpa using hT (i, j)⟩
theorem matrix_linear_exists_of_matrix_lem_56 (f : CoreArithmeticNs1920 n ℚ →ₗ[ℚ] ℚ) {A : CoreArithmeticNs1920 n ℤ} (h : ∀ N : ℕ, 0 < N → ∃ B, MatrixLinearNs774 N A B ∧ f (IsAbsPropPred2 ℚ B) = 0) : f (IsAbsPropPred2 ℚ A) = 0 := by
  obtain ⟨d, P, d0, e⟩ := matrix_linear_exists_lem_112 (of fun i j => f (single i j 1))
  have k : ∀ B : CoreArithmeticNs1920 n ℤ, d * f (IsAbsPropPred2 ℚ B) = (∑ i, ∑ j, B i j * P i j : ℤ) := fun B => by
    rw [matrix_eq_sum_single (IsAbsPropPred2 ℚ B)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (P i j : ℚ) = d * f (single i j 1) from congrFun (congrFun e i) j, mul_left_comm, ← smul_eq_mul (B i j : ℚ), ← map_smul,
      smul_single, smul_eq_mul, mul_one]
    rfl
  refine (mul_eq_zero.1 ((k A).trans (Int.cast_eq_zero.2 ?_))).resolve_left (Int.cast_ne_zero.2 d0)
  obtain ⟨B, c, z⟩ := h _ (Nat.succ_pos (∑ i, ∑ j, A i j * P i j).natAbs)
  have e1 := k (A - B)
  rw [map_sub, map_sub, z, sub_zero, k, Int.cast_inj] at e1
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Dvd.dvd.trans (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
    (c i j).mul_right (P i j)) e1.symm.dvd) (Nat.lt_succ_self _)

def IsSubmoduleAbsIffPred8 : Prop := ∀ (D : PolynomialRingsNs280) U y π π', D.CoreArithmeticNs236 U y → MatrixLinearNs100 D.L π π' → (∀ x, x ∈ U ↔ π *ᵥ x = x) → (∀ x, x ∈ D.cen U ↔ π' *ᵥ x = x) →
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, OptimalSubvarieties D.L π π' (artinGaloisDef_1108 ℚ γ) ∧ A = artinGaloisDef_1108 ℚ γ - 1}
open MatrixLinearNs806 MatrixLinearNs806.MatrixLinearNs1156 PureShimura.WittSubspaceNs26 in
theorem matrix_linear_prop_lem_394 (S : WittSubspaceNs1120) (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (sum_le_lem_864 : WittSubspaceNs26) (alg : ArtinGaloisStruct436) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (polynomial_rings_eq_lem_4466 : F.IsLinearRecurrenceExistsPred8) (matrix_linear_le_lem_842 : F.IsCompactExistsPred)
    (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (c1 : SchemesCurvesNs34) (c2 : F.ArtinGaloisNs674) (combinatoricsGraphDef_634 : PolynomialRingsNs1868) : IsSubmoduleAbsIffPred8 := by
  intro D U y π π' ht r mU polynomialRingsDef_1172
  have u := det_ne_zero_lem_14 (R := ℚ) D.mem
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  have MatrixLinearNs2862 := (alg U y ht.1).1
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, polynomial_rings_lt_lem_158⟩, polynomial_rings_iff_lem_290, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, convexMeasureDef_126, mono⟩ := sum_le_lem_864 D 3 _ θ 𝒯 three_pos dvd_rfl b _ MatrixLinearNs2862
  obtain ⟨⟨T, s1, s2⟩, witt_subspace_eq_lem_2272⟩ := (polynomial_rings_eq_lem_776 D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 (matrix_linear_exists_lem_464 hh)
  obtain ⟨f, f1, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ f ∈ T, ∃ z ∈ D.submoduleAbsDef U y, f z ≠ 0 := by
    by_contra! k
    exact polynomial_rings_lt_lem_158 (witt_subspace_eq_lem_2272.subset (matrix_linear_subset_lem_24 (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) hw)).2
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := polynomial_rings_eq_lem_4466 D U y O ht.1 matrix_linear_le_lem_2040 ⟨z, (polynomial_rings_le_lem_1078.subset ⟨matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_1776.1⟩).1, matrix_linear_mem_lem_1776⟩
  obtain ⟨ε, a, x', hx', ex⟩ := polynomial_rings_iff_lem_290 x (polynomial_rings_mem_lem_546 _ _ hg.1) fun h0 => (polynomial_rings_le_lem_1078.symm.subset ⟨x1, hg.1.1⟩).1 ((s2.subset ⟨hg.1.1, h0⟩).2 f f1)
  have IsFinrankSubmoduleExistsPred4 := hB.trans (artin_galois_subset_lem_16 MatrixLinearNs2862.1)
  have m₂ := ((S.C D).one x' (IsFinrankSubmoduleExistsPred4 hx') x fun _ => ε.1).2 ⟨ε, a, ex, fun _ _ => artin_galois_eq_lem_6518⟩
  obtain ⟨δ, a', ⟨t, t1, t2⟩, matrix_linear_mem_lem_2820⟩ := combinatoricsGraphDef_634 D (matrixLinearDef_1564 (S.C D)) _ x' x _ U y B (c1 D _) m₂ ht.1 hx' IsFinrankSubmoduleExistsPred4 complex_analytic_eq_zero_of_mvpoly_poly_lem_12 fun b k =>
    ⟨b, hB k, polynomial_rings_eq_lem_3350 (T := matrixLinearDef_1564 (S.C D)) (N := 3) (v := fun _ => 1) m₂ ⟨fun _ => 1, ((S.C D).one b (IsFinrankSubmoduleExistsPred4 k) b _).2
      ⟨1, one_mem _, (WittSubspaceNs26.core_arithmetic_eq_lem_248 b).symm, fun _ _ => artin_galois_eq_lem_6518⟩, artin_galois_eq_lem_6518⟩⟩
  rw [polynomial_rings_eq_lem_5726 (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, core_arithmetic_iff_lem_162]))] at matrix_linear_mem_lem_2820
  have key : ∀ v ∈ U'.map (submoduleDef_162 ε).mulVecLin, ad D.L ℚ v ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, OptimalSubvarieties D.L π π' (artinGaloisDef_1108 ℚ γ) ∧ A = artinGaloisDef_1108 ℚ γ - 1} := by
    rintro _ ⟨v, mv, rfl⟩
    obtain ⟨_, c, γ, hγ, e⟩ := mono v mv
    refine (matrix_linear_eq_lem_7176 (polynomial_rings_eq_lem_90 a) v).symm ▸ ?_
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun i _ => ?_
    have m := mul_mem (mul_mem a (hγ i).1) (inv_mem a)
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, (matrix_linear_eq_lem_8980 ε).1, ← matrix_eq_lem_940, ← matrix_eq_lem_940]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m, matrix_linear_iff_lem_1034.2 ⟨matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 m), ?_⟩, rfl⟩)
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (PolynomialRingsNs1822 π π').toSubmodule _).1 fun φ hφ => ?_
    have := matrix_linear_exists_of_matrix_lem_56 φ (A := (ε * γ i * ε⁻¹).1 - 1) fun N p => by
      obtain ⟨_, submodule_eq_lem_196, v, m₁, c⟩ := matrix_linear_mem_lem_2820 N p _ ((hγ i).2 x' hx')
      obtain ⟨β, coreArithmeticDef_2492, rfl, c'⟩ := ((S.C D).one _ (IsFinrankSubmoduleExistsPred4 ((hγ i).2 x' hx')) _ v).1 m₁
      have m' := mul_mem (mul_mem coreArithmeticDef_2492 (hγ i).1) (inv_mem a)
      obtain ⟨g1, g2⟩ := c2 D U y _ m' ht (hg.2 _ m' (by rwa [ex, WittSubspaceNs26.core_arithmetic_eq_lem_24950, core_arithmetic_iff_lem_162, WittSubspaceNs26.core_arithmetic_eq_lem_24950]))
      refine ⟨(β * γ i * ε⁻¹).1 - 1, fun p' q => ?_, (Submodule.mem_dualAnnihilator φ).1 hφ _ ?_⟩
      · rw [sub_sub_sub_cancel_right]
        exact matrix_dvd_lem_12 (matrix_dvd_lem_12 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 c) (c' N p)) artin_galois_eq_lem_6518) artin_galois_eq_lem_6518 p' q
      · rw [map_sub, map_one]
        exact (matrix_linear_iff_lem_1034.1 (matrix_linear_prop_of_det_lem_16 r u (matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 m')) (matrix_linear_eq_lem_8980 _).1 (fun x m => (mU _).1 (g1.le ⟨x, (mU x).2 m, rfl⟩))
          (fun x m => (g1.ge ((mU x).2 m)).imp fun _ k => ⟨(mU _).1 k.1, k.2⟩) (ext_iff_mulVec.2 fun x => by
            rw [← mulVec_mulVec]; exact g2 _ ((polynomialRingsDef_1172 _).2 (r.prop_fld_1056 _ (r.core_arithmetic_le_lem_4224 u x).1))))).2
    rwa [map_sub, map_one] at this
  have iso := fun γ (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) => complex_analytic_eq_lem_634 D D _ U' x' ((card_abs_eq_lem_4 D 3).2 γ (polynomial_rings_eq_lem_90 m)) (convexMeasureDef_126 x' hx').1.1
  have li : ∀ v ∈ U'.map (submoduleDef_162 ε).mulVecLin, ad D.L ℚ v ∈ PolynomialRingsNs1822 π π' := fun v m =>
    (Submodule.span_le (p := (PolynomialRingsNs1822 π π').toSubmodule)).2 (by rintro _ ⟨γ, -, k, rfl⟩; exact (matrix_linear_iff_lem_1034.1 k).2) (key v m)
  have le : U'.map (submoduleDef_162 ε).mulVecLin ≤ U := ((val_fld_3346 D _ _).2 ((iso ε a).2.2.2.2 (convexMeasureDef_126 x' hx').1)).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨v, m, v', m', rfl⟩
    have e := congrArg (· *ᵥ (v' - π *ᵥ v')) (li v m).2
    simp only [← mulVec_mulVec, r.prop_fld_1056 _ (r.arithmeticAction (li v' m').1), zero_mulVec] at e
    rw [mulVec_sub, sub_eq_zero] at e
    exact (mU _).2 (by rw [e]; exact r.matrix_linear_le_of_matrix_lem_2 (li v m).1 (r.pp v'))))
  obtain ⟨γ, m, s⟩ := (matrix_linear_le_lem_842 D U' x' (convexMeasureDef_126 x' hx').1.1).2 3 U y ht.1 ((polynomial_rings_mem_lem_546 _ _).trans ((MatrixLinearNs2862.2.2 _ _ (alg U' x' (convexMeasureDef_126 x' hx').1.1).1.1
    (matrix_linear_exists_lem_464 hh) fun t a => (em (h t = 0)).elim (fun z => .inr ⟨artin_galois_subset_lem_16 MatrixLinearNs2862.1 a, z⟩)
      fun z => .inl (matrix_linear_subset_lem_24 (convexMeasureDef_126 x' hx').2 (polynomial_rings_iff_lem_290 t a z))).resolve_right fun s => polynomial_rings_lt_lem_158 (s hw).2))
  have q : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = artinGaloisDef_1108 ℝ γ := E.MatrixLinearNs1604.matrix_eventually_lem_2 γ
  have := Submodule.finrank_mono (((val_fld_3346 D U y).2 ht).2.2 _ _ (iso γ m).1 (by rw [← (iso γ m).2.1, q]; exact s))
  rw [artin_galois_eq_lem_5810, ← artin_galois_eq_lem_5810 ε U'] at this
  exact Submodule.eq_of_le_of_finrank_le le this ▸ key

inductive AbsVariant2 (H : CoreArithmeticNs1920 n K) : IsPolynomialRingsEqPred490 n K → Prop
  | z : AbsVariant2 H 0
  | s (k : ℤ) (v : IsPolynomialRingsEqPred490 n K) : AbsVariant2 H (H *ᵥ v - (k : K) • v) → AbsVariant2 H v
theorem matrix_linear_prop_lem_1634 {E F H : CoreArithmeticNs1920 n K} (h1 : E * F - F * E = H) (h2 : H * E - E * H = (2 : K) • E) (nil : IsNilpotent E) (v : IsPolynomialRingsEqPred490 n K) :
    AbsVariant2 H v := by
  obtain ⟨m, e⟩ := nil
  have artin_galois_eq_lem_8148 : E * H = H * E - (2 : K) • E := by rw [← h2, sub_sub_cancel]
  have sh : ∀ (c : K) v, E *ᵥ (H *ᵥ v - c • v) = H *ᵥ E *ᵥ v - (c + 2) • E *ᵥ v := fun c v => by
    rw [mulVec_sub, mulVec_mulVec, artin_galois_eq_lem_8148, sub_mulVec, smul_mulVec, mulVec_smul, add_smul, ← mulVec_mulVec]; abel
  have polynomial_rings_iff_lem_218 : ∀ (i : ℕ) u, E ^ (i + 1) *ᵥ F *ᵥ u = F *ᵥ E *ᵥ E ^ i *ᵥ u + ((i : K) + 1) • (H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u) :=
    fun i u => by
    have b : ∀ w, E *ᵥ F *ᵥ w = F *ᵥ E *ᵥ w + H *ᵥ w := fun w => by
      rw [← h1, sub_mulVec, mulVec_mulVec, mulVec_mulVec, add_sub_cancel]
    induction i with
    | zero => simpa only [zero_add, pow_one, pow_zero, one_mulVec, Nat.cast_zero, one_smul, zero_smul, sub_zero] using b u
    | succ i ih =>
      rw [pow_succ' E (i + 1), ← mulVec_mulVec, ih, mulVec_add, b, mulVec_smul, sh, pow_succ' E i, ← mulVec_mulVec, Nat.cast_succ]
      module
  have linear_recurrence_eq_lem_476 : ∀ j i, i + j = m → ∀ u, E *ᵥ E ^ i *ᵥ u = 0 → AbsVariant2 H (E ^ i *ᵥ u) := fun j => by
    induction j with
    | zero => rintro i rfl u -; rw [show E ^ i = 0 from e, zero_mulVec]; exact .z
    | succ j ih =>
      intro i hi u z
      have e1 : E ^ (i + 1) *ᵥ (((i : K) + 1)⁻¹ • F *ᵥ u) = H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u := by
        rw [mulVec_smul, polynomial_rings_iff_lem_218, z, mulVec_zero, zero_add, inv_smul_smul₀ (Nat.cast_add_one_ne_zero i)]
      refine .s i _ ?_
      rw [Int.cast_natCast, ← e1]
      exact ih _ (by omega) _ (by rw [e1, sh, z, mulVec_zero, smul_zero, sub_zero])
  have linear_recurrence_eq_lem_486 : ∀ w, AbsVariant2 H w → ∀ v, E *ᵥ v = w → AbsVariant2 H v := fun w a => by
    induction a with
    | z => exact fun v z => by simpa using linear_recurrence_eq_lem_476 m 0 (zero_add m) v (by simpa using z)
    | s k w _ ih => rintro v rfl; exact .s (k - 2) v (ih _ (by rw [sh]; push_cast; rw [sub_add_cancel]))
  have linear_recurrence_eq_lem_500 : ∀ (j : ℕ) v, E ^ j *ᵥ v = 0 → AbsVariant2 H v := fun j => by
    induction j with
    | zero => exact fun v z => by rw [pow_zero, one_mulVec] at z; exact z ▸ .z
    | succ j ih => exact fun v z => linear_recurrence_eq_lem_486 _ (ih _ (by rwa [mulVec_mulVec, ← pow_succ])) v rfl
  exact linear_recurrence_eq_lem_500 m v (by rw [e, zero_mulVec])
omit [CharZero K] in
theorem abs_exists_lem_44 {H : CoreArithmeticNs1920 n K} {v : IsPolynomialRingsEqPred490 n K} (h : AbsVariant2 H v) : v ∈ ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := by
  induction h with
  | z => exact zero_mem _
  | s k v _ ih =>
    obtain ⟨S, hS⟩ : ∃ S, S = ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : End K (IsPolynomialRingsEqPred490 n K), f = toLin' H - (k : K) • 1 := ⟨_, rfl⟩
    have st : S.map f ≤ S := by
      rw [hS, Submodule.map_iSup]
      exact iSup_mono fun j => Submodule.map_le_iff_le_comap.2 (End.mapsTo_maxGenEigenspace_of_comm
        (hf ▸ (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)) _)
    obtain ⟨_, ⟨j, rfl⟩, mvpolyPolySumDef_62⟩ := (wellFounded_lt (α := CoreArithmeticNs2466 n K)).has_min (Set.range fun j : ℕ => S.map (f ^ j)) ⟨_, 0, rfl⟩
    obtain ⟨u, mu, e⟩ := (eq_of_le_of_not_lt (show S.map (f ^ (j + 1)) ≤ S.map (f ^ j) by
      rw [pow_succ, End.mul_eq_comp, Submodule.map_comp]; exact Submodule.map_mono st) (mvpolyPolySumDef_62 _ ⟨j + 1, rfl⟩)).ge
      ⟨f v, by rw [hS, hf]; exact ih, rfl⟩
    rw [← sub_add_cancel v u]
    exact add_mem (Submodule.mem_iSup_of_mem k ((End.mem_maxGenEigenspace _ _ _).2 ⟨j + 1, by
      rw [← hf, map_sub, e, pow_succ, End.mul_apply, sub_self]⟩)) (hS ▸ mu)

theorem submoduleDef_10 {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (r : MatrixLinearNs100 L π π') {Z : IsPolynomialRingsEqPred490 n K} (m : π *ᵥ Z = Z) (nil : IsNilpotent (ad L K Z)) :
    ∃ h, ad L K h ∈ PolynomialRingsNs1822 π π' ∧ ⨆ k, ConvexMeasureNs1494 (ad L K h) k = ⊤ ∧ Z ∈ ConvexMeasureNs1494 (ad L K h) 2 := by
  classical
  obtain ⟨z, hz⟩ := MatrixLinearNs1452.MatrixLinearNs1444.matrix_linear_exists_lem_1440 (det_ne_zero_lem_14 matrix_eq_zero_lem_168) nil
  obtain ⟨h, hh⟩ : ∃ h, h = ad L K Z *ᵥ ((-2 : K) • π *ᵥ z) := ⟨_, rfl⟩
  have c := (r.lin_indep_eq_of_matrix_lem m).1
  have IsConvexMeasureExistsPred82 : ad L K h *ᵥ Z = (2 : K) • Z := by
    rw [matrix_eq_lem_1910, hh, mulVec_smul, mulVec_smul, mulVec_mulVec z, c, mulVec_mulVec, ← mul_assoc, c, mul_assoc, ← mulVec_mulVec, hz, m,
      neg_smul, neg_neg]
  have li := r.lin_indep_eq_of_matrix_lem (x := h) (hh ▸ r.matrix_linear_le_of_matrix_lem_2 c (by rw [mulVec_smul, r.pp]))
  obtain ⟨W, hW⟩ : ∃ W : ℤ → CoreArithmeticNs2466 n K, W = fun k : ℤ => End.maxGenEigenspace (toLin' (ad L K h)) k := ⟨_, rfl⟩
  have top : ⨆ k, W k = ⊤ := eq_top_iff.2 fun v _ => hW ▸ abs_exists_lem_44 (matrix_linear_prop_lem_1634 ((matrix_linear_eq_lem_4996 _ _).symm.trans (congrArg _ hh.symm))
    (by rw [← matrix_linear_eq_lem_4996, IsConvexMeasureExistsPred82, matrix_linear_eq_zero_lem_1314]) nil v)
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hW ▸ (End.independent_maxGenEigenspace _).comp Int.cast_injective) top
  obtain ⟨S, hS⟩ : ∃ S : CoreArithmeticNs1920 n K, ∀ k, ∀ w ∈ W k, S *ᵥ w = (k : K) • w :=
    ⟨LinearMap.toMatrix' (DirectSum.toModule K ℤ _ (fun k => (k : K) • (W k).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) int).symm.toLinearMap), fun k w m => by
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
        (show w = _ from (DirectSum.coeLinearMap_lof W k ⟨w, m⟩).symm), DirectSum.toModule_lof]
      rfl⟩
  have ex : ∀ B C : CoreArithmeticNs1920 n K, (∀ k, ∀ w ∈ W k, B *ᵥ w = C *ᵥ w) → B = C := fun B C e => ext_iff_mulVec.2 fun w =>
    (top.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial
  have matrix_linear_le_of_matrix_lem_2 : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, ad L K x *ᵥ y ∈ W (i + j) := fun i j x a y b => by
    letI := LT.primeDef_224 L K; letI := LT.la L K
    rw [hW] at a b ⊢
    simp only [Int.cast_add]
    exact LieModule.lie_mem_maxGenEigenspace_toEnd (R := K) (x := h) a b
  have ev : ∀ (k : ℤ) w, ad L K h *ᵥ w = (k : K) • w → w ∈ W k := fun k w e => hW ▸ (End.mem_maxGenEigenspace _ _ _).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 e⟩
  obtain ⟨y, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 matrix_eq_zero_lem_168 (δ := S) fun x => ex _ _ fun j w b => by
    have := ex (ad L K w * S) (S * ad L K w - (j : K) • ad L K w) fun i x a => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ a, hS _ _ (matrix_linear_le_of_matrix_lem_2 j i w b x a), mulVec_smul, smul_mulVec, Int.cast_add,
        add_smul, add_sub_cancel_left]
    rw [matrix_eq_lem_1910, mulVec_mulVec, this, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ b, matrix_eq_lem_1910 w,
      mulVec_smul, smul_mulVec, matrix_eq_lem_1910 w, mulVec_neg, smul_neg]
    abel
  refine ⟨y, ⟨ex _ _ fun k w a => ?_, ext_iff_mulVec.2 fun x => ?_⟩, eq_top_iff.2 (top.ge.trans (iSup_mono fun k w a =>
    coeff_iff_lem_68.2 (hS k w a))), coeff_iff_lem_68.2 (hS 2 Z (ev 2 Z (by rw [IsConvexMeasureExistsPred82, Int.cast_ofNat])))⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hS k w a, mulVec_smul]
    refine hS k _ ?_
    rw [hW] at a ⊢
    exact End.mapsTo_maxGenEigenspace_of_comm (g := toLin' π) (LinearMap.ext fun x => by
      simp only [End.mul_apply, toLin'_apply, mulVec_mulVec, li.1]) _ a
  · rw [← mulVec_mulVec, hS 0 _ (ev 0 _ (by rw [mulVec_mulVec, li.2]; simp))]
    simp

open LieAlgebra LieSubalgebra LieModule in
theorem matrix_linear_eq_zero_lem_1076 {𝔤 M : Type} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [AddCommGroup M] [Module K M] [LieRingModule 𝔤 M]
    [LieModule K 𝔤 M] [FiniteDimensional K M] (nd : ∀ y : 𝔤, (∀ z, traceForm K 𝔤 M y z = 0) → y = 0) (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, mvpolyPolySumDef_62⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : LieRing.IsNilpotent (engel K x) := isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, h_step_hyp_21172, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (mvpolyPolySumDef_62 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩
  have core_arithmetic_iff_lem_206 : ∀ (k : ℕ) y z, (LieAlgebra.ad K 𝔤 x ^ k) y = 0 → traceForm K 𝔤 M y ((LieAlgebra.ad K 𝔤 x ^ k) z) = 0 := fun k => by
    induction k with
    | zero => intro y z e; rw [show y = 0 from e]; simp
    | succ k ih =>
      intro y z e
      rw [pow_succ', End.mul_apply, LieAlgebra.ad_apply, ← neg_eq_zero, ← traceForm_apply_lie_apply']
      exact ih _ _ (by rwa [pow_succ] at e)
  haveI : IsLieAbelian (engel K x) := isLieAbelian_of_ker_traceForm_eq_bot K (engel K x) M (eq_bot_iff.2 fun y hy =>
    Subtype.ext (nd y.1 fun z => by
      obtain ⟨k, hk⟩ := (mem_engel_iff _ _ _).1 y.2
      obtain ⟨j, c, le⟩ := ((LieAlgebra.ad K 𝔤 x).eventually_codisjoint_ker_pow_range_pow.and (Filter.eventually_ge_atTop k)).exists
      obtain ⟨p, mp, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (c.top_le (Submodule.mem_top (x := z)))
      rw [map_add, core_arithmetic_iff_lem_206 j _ _ (End.pow_map_zero_of_le le hk), add_zero]
      exact LinearMap.congr_fun hy ⟨p, (mem_engel_iff _ _ _).2 ⟨j, mp⟩⟩))
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

theorem matrix_linear_exists_lem_454 {V : CoreArithmeticNs2466 n K} (s : Lie.Sub L V) (nd : ∀ y ∈ V, (∀ z ∈ V, y ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ z = 0) → y = 0) {h : IsPolynomialRingsEqPred490 n K} (m : h ∈ V) :
    ∃ a ∈ V, ∀ b ∈ V, (ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧ (ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧
      ∀ b' ∈ V, ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0) := by
  letI := LT.primeDef_224 L K; letI := LT.la L K
  let A : LieSubalgebra K (IsPolynomialRingsEqPred490 n K) := ⟨V, fun a b => s _ a _ b⟩
  obtain ⟨a, k, k'⟩ := matrix_linear_eq_zero_lem_1076 (K := K) (𝔤 := A) (M := IsPolynomialRingsEqPred490 n K)
    (fun y e => Subtype.ext (nd y.1 y.2 fun z a => (LT.matrix_linear_eq_lem_9486 L K y.1 z).symm.trans (e ⟨z, a⟩))) ⟨h, m⟩
  have e : ∀ (j : ℕ) (b : A), ((LieAlgebra.ad K A ⟨h, m⟩ ^ j) b).1 = ad L K h ^ j *ᵥ b.1 := fun j b => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; rfl
  exact ⟨a.1, a.2, fun b coreArithmeticDef_2492 => ⟨fun z => congrArg Subtype.val (k ⟨b, coreArithmeticDef_2492⟩ (Subtype.ext z)), fun z =>
    ⟨(k' ⟨b, coreArithmeticDef_2492⟩ (Subtype.ext z)).1.imp fun j hj => (e j ⟨b, coreArithmeticDef_2492⟩).symm.trans (congrArg Subtype.val hj),
      fun b' mb' z' => congrArg Subtype.val ((k' ⟨b, coreArithmeticDef_2492⟩ (Subtype.ext z)).2 ⟨b', mb'⟩ (Subtype.ext z'))⟩⟩⟩

end PureShimura.ArtinGaloisNs896.A
