import Proofs.MatrixLinear.SMatrixLinearNs42

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix PureShimura PureShimura.L
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 PolynomialRingsNs660)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 MatrixLinearNs2262 MatrixLinearNs1734 IsMatrixLinearIffPred110)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R']

variable (D R) in
def PolynomialRingsNs8 (χ : IsPolynomialRingsEqPred490 n ℚ) : CoreArithmeticNs1920 n R := -((PolynomialRingsNs244 D R)ᵀ * (of fun a => matrix_det_eq_lem_2 R χ ᵥ* (D.L.c a).map Int.cast) * PolynomialRingsNs244 D R)
theorem matrix_linear_eq_lem_5820 (χ : IsPolynomialRingsEqPred490 n ℚ) : mvpolyPolyMvpolyDef_106 R (PolynomialRingsNs8 D ℚ χ) = PolynomialRingsNs8 D R χ := by
  rw [PolynomialRingsNs8, PolynomialRingsNs8, ← matrix_linear_eq_lem_3710 (R := R)]; ext; simp [mvpolyPolyMvpolyDef_106, mul_apply, vecMul, dotProduct, matrix_det_eq_lem_2]
theorem matrix_linear_eq_lem_5228 (χ : IsPolynomialRingsEqPred490 n ℚ) (u v : IsPolynomialRingsEqPred490 n R) : u ⬝ᵥ PolynomialRingsNs8 D R χ *ᵥ v = -(matrix_det_eq_lem_2 R χ ⬝ᵥ ad D.L R (PolynomialRingsNs244 D R *ᵥ u) *ᵥ PolynomialRingsNs244 D R *ᵥ v) := by
  rw [PolynomialRingsNs8, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad, sum_mulVec,
    dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec]; rfl)
theorem abs_lt_lem_276 (f : R →+* R') : (J (Fin g) R).map f = J (Fin g) R' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem matrix_linear_eq_lem_9296 (f : R →+* R') (i j) : f (J (Fin g) R i j) = J (Fin g) R' i j := congrFun (congrFun (abs_lt_lem_276 f) i) j
theorem matrix_linear_eq_lem_10452 (f : R →+* R') (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) :
    (linearRecurrenceDef c a v S).map f = linearRecurrenceDef (f c) (a.map f) (v.map f) (S.map f) := by
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective j <;>
    simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, matrix_linear_eq_lem_9296, mul_apply, one_apply, apply_ite f]
theorem matrix_linear_eq_lem_6560 (f : R →+* R') (p q : MatrixLinearNs2262 g r R) : (matrixLinearDef_962 p q).map f = matrixLinearDef_962 (p.map f) (q.map f) := by
  ext; simp [matrixLinearDef_962, matrix_linear_eq_lem_9296, mul_apply]
theorem complex_analytic_lt_lem_8 (x : IsPolynomialRingsEqPred490 n R) : absDef_436 D R (CoreArithmeticNs20 D R *ᵥ x) = absDef_436 D R x := by
  conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) x, absDef_436, add_dotProduct, add_dotProduct, ← absDef_436, ← absDef_436, ← absDef_436, matrix_linear_eq_zero_lem_582 (prod_eq_lem_6 x), matrix_linear_eq_zero_lem_582 (log_sum_prod_exists_lem x), add_zero, add_zero]

structure PolynomialRingsNs2078 (D : SchemesCurvesNs262 n) (g r : ℕ) where
  χ : Fin r → IsPolynomialRingsEqPred490 n ℚ
  E : Fin r → Matrix (artinGaloisDef_1040 g) (Fin n) ℚ
  F : Fin r → Matrix (Fin n) (artinGaloisDef_1040 g) ℚ
  one : ∑ j, E j * F j = 1
  matrix_det_deriv_eq_lem_18 : ∀ i j, F i * E j = if i = j then PolynomialRingsNs244 D ℚ else 0
  polynomial_rings_iff_lem_218 : ∀ i j, (E i)ᵀ * J (Fin g) ℚ * E j = if i = j then PolynomialRingsNs8 D ℚ (χ j) else 0
theorem matrix_linear_eq_lem_12606 {J₀ : IsPolynomialRingsEqPred490 n ℝ} (h : ConvexMeasureNs26 D J₀) (χ : Fin r → IsPolynomialRingsEqPred490 n ℚ) (p : ∀ j, MatrixLinearNs2040 D J₀ (matrix_det_eq_lem_2 ℝ (χ j))) :
    ∃ g, ∃ k : PolynomialRingsNs2078 D g r, k.χ = χ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → IsPolynomialRingsEqPred490 n ℚ) →ₗ[ℚ] (Fin r → IsPolynomialRingsEqPred490 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ PolynomialRingsNs8 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (PolynomialRingsNs8 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (PolynomialRingsNs244 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, prod_eq_lem_6]
  obtain ⟨g, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_mem_of_finrank_submodule_lem B (fun u v => by
      simp only [hB, matrix_linear_eq_lem_5228, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [matrix_eq_lem_1910, dotProduct_neg])
    (Submodule.pi Set.univ fun _ => G D ℚ 1) fun v m q => funext fun j => by_contra fun z => by
      have e : PolynomialRingsNs8 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (PolynomialRingsNs8 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, matrix_linear_eq_lem_5228, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 _)).2.1] at this
        rwa [matrix_linear_eq_lem_5228])
      have m' : matrix_det_eq_lem_2 ℝ (v j) ∈ G D ℝ 1 := matrix_linear_mem_lem_1398 (Rat.castHom ℝ) (m j trivial)
      have := matrix_linear_eq_lem_5228 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ matrix_det_eq_lem_2 ℝ (v j)) (matrix_det_eq_lem_2 ℝ (v j))
      rw [← matrix_linear_eq_lem_5820, matrix_linear_eq_of_matrix_lem_546, e, (matrix_linear_eq_zero_lem_806 m').2.1, (matrix_linear_eq_zero_lem_806 (matrix_linear_eq_zero_lem_640 (j := 0) h.1 m')).2.1, matrix_eq_lem_1910 (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ : ∃ F : Fin r → Matrix (Fin n) (artinGaloisDef_1040 g) ℚ, (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ PolynomialRingsNs8 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (PolynomialRingsNs8 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (mvpoly_poly_eq_lem_1986 i j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← polynomial_rings_eq_lem_4406, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, PolynomialRingsNs8 D ℚ (χ j) * PolynomialRingsNs244 D ℚ = PolynomialRingsNs8 D ℚ (χ j) ∧ (PolynomialRingsNs244 D ℚ)ᵀ * PolynomialRingsNs8 D ℚ (χ j) = PolynomialRingsNs8 D ℚ (χ j) := fun j =>
    ⟨mvpoly_poly_coeff_eq_lem_76 fun u v => by rw [← mulVec_mulVec, matrix_linear_eq_lem_5228, matrix_linear_eq_lem_5228, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 _)).2.1], mvpoly_poly_coeff_eq_lem_76 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_5228, matrix_linear_eq_lem_5228, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 _)).2.1]⟩
  have combinatoricsGraphDef_306 : ∀ M : Matrix (artinGaloisDef_1040 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have matrix_det_deriv_eq_lem_18 : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * PolynomialRingsNs8 D ℚ (χ j))) = if i = j then PolynomialRingsNs244 D ℚ else 0 := fun i j => matrix_eq_lem_776 fun v => by
    have := congrFun (polynomial_rings_eq_lem_3516 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * PolynomialRingsNs8 D ℚ (χ j))) *ᵥ v) - Pi.single j (PolynomialRingsNs244 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => IsPolynomialRingsEqPred490 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, linear_recurrence_eq_lem_228, mulVec_mulVec, combinatoricsGraphDef_306, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * PolynomialRingsNs8 D ℚ (χ j)), F, ?_, matrix_det_deriv_eq_lem_18, fun i j => ?_⟩, rfl⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, linear_recurrence_eq_lem_228, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, combinatoricsGraphDef_306, ← Matrix.mul_assoc, ← transpose_mul, matrix_det_deriv_eq_lem_18]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]

namespace PolynomialRingsNs2078
variable (k : PolynomialRingsNs2078 D g r) {x y : IsPolynomialRingsEqPred490 n R} {i j : Fin r}
theorem submodule_abs_le_of_matrix_lem (u : artinGaloisDef_1040 g → R) : ∑ j, mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ mvpolyPolyMvpolyDef_106 R (k.F j) *ᵥ u = u := by
  have := congrArg (Rat.castHom R).mapMatrix k.one
  rw [map_sum, map_one] at this
  simp only [mulVec_mulVec, ← matrix_eq_lem_2100]
  rw [← sum_mulVec]
  exact (congrArg (· *ᵥ u) this).trans (one_mulVec u)
theorem matrix_linear_eq_lem_10732 (x : IsPolynomialRingsEqPred490 n R) : mvpolyPolyMvpolyDef_106 R (k.F i) *ᵥ mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ x = if i = j then PolynomialRingsNs244 D R *ᵥ x else 0 := by
  rw [mulVec_mulVec, ← matrix_eq_lem_2100, k.matrix_det_deriv_eq_lem_18]
  split_ifs
  exacts [by rw [matrix_linear_eq_lem_3710], by simp [mvpolyPolyMvpolyDef_106]]
theorem matrix_linear_eq_lem_13540 (x y : IsPolynomialRingsEqPred490 n R) : (mvpolyPolyMvpolyDef_106 R (k.E i) *ᵥ x) ⬝ᵥ J (Fin g) R *ᵥ mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ y =
    if i = j then -(matrix_det_eq_lem_2 R (k.χ j) ⬝ᵥ ad D.L R (PolynomialRingsNs244 D R *ᵥ x) *ᵥ PolynomialRingsNs244 D R *ᵥ y) else 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← abs_lt_lem_276 (Rat.castHom R)]
  change x ⬝ᵥ (mvpolyPolyMvpolyDef_106 R (k.E i)ᵀ * mvpolyPolyMvpolyDef_106 R _ * _) *ᵥ y = _
  rw [← matrix_eq_lem_2100, ← matrix_eq_lem_2100, k.polynomial_rings_iff_lem_218]
  split_ifs
  exacts [by rw [matrix_linear_eq_lem_5820, matrix_linear_eq_lem_5228], by simp [mvpolyPolyMvpolyDef_106]]
theorem coreArithmeticDef_660 (x : IsPolynomialRingsEqPred490 n R) : mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ PolynomialRingsNs244 D R *ᵥ x = mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ x := by
  rw [← k.submodule_abs_le_of_matrix_lem (_ *ᵥ x), Finset.sum_eq_single j (fun i _ e => by simp [k.matrix_linear_eq_lem_10732, e, -mulVec_mulVec]) (by simp), k.matrix_linear_eq_lem_10732, ite_eq_left rfl]
theorem polynomial_rings_eq_lem_4284 (u : artinGaloisDef_1040 g → R) : mvpolyPolyMvpolyDef_106 R (k.F j) *ᵥ u ∈ G D R 1 := by
  rw [← k.submodule_abs_le_of_matrix_lem u, mulVec_sum]
  exact sum_mem fun i _ => by rw [k.matrix_linear_eq_lem_10732]; split_ifs; exacts [prod_eq_lem_6 _, zero_mem _]
theorem ext1 {M N : AbelianHeightsNs14 g R} (h : ∀ j, ∀ v ∈ G D R 1, M *ᵥ mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ v = N *ᵥ mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ v) : M = N := matrix_eq_lem_776 fun u => by
  rw [← k.submodule_abs_le_of_matrix_lem u, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (k.polynomial_rings_eq_lem_4284 u)
section
variable (R)
def a : IsPolynomialRingsEqPred490 n R →ₗ[R] AbelianHeightsNs14 g R where
  toFun x := ∑ j, mvpolyPolyMvpolyDef_106 R (k.E j) * ad D.L R x * mvpolyPolyMvpolyDef_106 R (k.F j) - absDef_436 D R x • 1
  map_add' x y := by simp only [matrix_linear_eq_lem_7480, absDef_436, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c x := by simp [matrix_linear_eq_zero_lem_1314, absDef_436, smul_sub, Finset.smul_sum, mul_smul]
def v : IsPolynomialRingsEqPred490 n R →ₗ[R] MatrixLinearNs2262 g r R where
  toFun x := of fun i j => (mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ x) i
  map_add' x y := by ext; simp [mulVec_add]
  map_smul' c x := by ext; simp [mulVec_smul]
def s : IsPolynomialRingsEqPred490 n R →ₗ[R] MatrixLinearNs1734 r R where
  toFun x := diagonal fun j => 2 * matrix_det_eq_lem_2 R (k.χ j) ⬝ᵥ BinaryPolynomial D R *ᵥ x
  map_add' x y := by simp [mulVec_add, mul_add]
  map_smul' c x := by ext; simp [mulVec_smul, diagonal_apply, mul_left_comm]
def ρ₀ (x : IsPolynomialRingsEqPred490 n R) : AbelianHeightsNs14 (g + r) R := linearRecurrenceDef (-absDef_436 D R x) (k.a R x) (k.v R x) (k.s R x)
end
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (M : IsMatrixLinearIffPred110) (x y : IsPolynomialRingsEqPred490 n R) (t : R) : k.ρ₀ R (x + t • y) = k.ρ₀ R x + t • k.ρ₀ R y := by
  simp only [ρ₀, ((M g r).1 R _ _ _ _ _ _ _ _ _).1, map_add, map_smul, absDef_436, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, mul_neg]
variable (R) in
def ρ (M : IsMatrixLinearIffPred110) : IsPolynomialRingsEqPred490 n R →ₗ[R] AbelianHeightsNs14 (g + r) R where
  toFun := k.ρ₀ R
  map_add' x y := by simpa using k.matrix_linear_prop_of_mvpoly_poly_lem_16 M x y 1
  map_smul' c x := by simpa [show k.ρ₀ R 0 = 0 by simpa using k.matrix_linear_prop_of_mvpoly_poly_lem_16 M 0 0 (1 : R)] using k.matrix_linear_prop_of_mvpoly_poly_lem_16 M 0 x c
theorem abs_le_lem_1766 (x : IsPolynomialRingsEqPred490 n R) (h : y ∈ G D R 1) :
    k.a R x *ᵥ mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ y = mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ ad D.L R (CoreArithmeticNs20 D R *ᵥ x) *ᵥ y - absDef_436 D R x • mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ y := by
  change (_ - _ : AbelianHeightsNs14 g R) *ᵥ _ = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single j (fun i _ e => by
    rw [← mulVec_mulVec, k.matrix_linear_eq_lem_10732, ite_eq_right e, mulVec_zero]) (by simp), ← mulVec_mulVec, k.matrix_linear_eq_lem_10732, ite_eq_left rfl, ← mulVec_mulVec,
    (matrix_linear_eq_zero_lem_806 h).2.1, ← k.coreArithmeticDef_660, (matrix_linear_exists_lem_284 x y).2.1, (matrix_linear_eq_zero_lem_806 h).1, (matrix_linear_eq_zero_lem_806 h).2.1, mulVec_zero, add_zero]
theorem absDef_20 (x : IsPolynomialRingsEqPred490 n R) : k.a R (CoreArithmeticNs20 D R *ᵥ x) = k.a R x := k.ext1 fun _ _ h => by rw [k.abs_le_lem_1766 _ h, k.abs_le_lem_1766 _ h, complex_analytic_lt_lem_8, (matrix_linear_eq_zero_lem_1528 (matrix_abs_lt_lem_2 x)).1]
theorem matrix_linear_ne_zero_lem_16 (x : IsPolynomialRingsEqPred490 n R) : k.v R (PolynomialRingsNs244 D R *ᵥ x) = k.v R x := Matrix.ext fun i _ => congrFun (k.coreArithmeticDef_660 x) i
theorem polynomial_rings_le_lem_6 (x : IsPolynomialRingsEqPred490 n R) : k.s R (BinaryPolynomial D R *ᵥ x) = k.s R x := congrArg diagonal (by rw [(polynomial_rings_exists_lem_626 (log_sum_prod_exists_lem x)).2.2])
theorem matrix_linear_eq_lem_12732 (w : CombinatoricsGraphNs300 D) (x : IsPolynomialRingsEqPred490 n R) : PolynomialRingsNs660 (k.a R x) := k.ext1 fun j y h => dotProduct_eq _ _ fun u => by
  rw [← k.submodule_abs_le_of_matrix_lem u, dotProduct_sum, zero_mulVec, zero_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := k.polynomial_rings_eq_lem_4284 (j := i) u
  rw [dotProduct_comm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_transpose, k.abs_le_lem_1766 _ h,
    k.abs_le_lem_1766 _ m]
  have := congrArg (matrix_det_eq_lem_2 R (k.χ j) ⬝ᵥ ·) ((matrix_linear_eq_lem_128 _ _ _).symm.trans (matrix_linear_eq_lem_6646 w (CoreArithmeticNs20 D R *ᵥ x) (matrix_linear_eq_zero_lem_640 m h)))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, k.matrix_linear_eq_lem_13540, complex_analytic_lt_lem_8,
    (matrix_linear_eq_zero_lem_806 h).2.1, (matrix_linear_eq_zero_lem_806 m).2.1, (matrix_linear_eq_zero_lem_806 (matrix_linear_eq_zero_lem_640 (matrix_abs_lt_lem_2 x) h)).2.1, (matrix_linear_eq_zero_lem_806 (matrix_linear_eq_zero_lem_640 (matrix_abs_lt_lem_2 x) m)).2.1, smul_eq_mul] at this ⊢
  split_ifs
  exacts [by linear_combination -this, by simp]
theorem matrix_linear_eq_lem_3352 (x y : IsPolynomialRingsEqPred490 n R) : k.a R (ad D.L R x *ᵥ y) = k.a R x * k.a R y - k.a R y * k.a R x := k.ext1 fun j u h => by
  simp only [sub_mulVec, ← mulVec_mulVec, k.abs_le_lem_1766 _ h, mulVec_sub, mulVec_smul, k.abs_le_lem_1766 _ (matrix_linear_eq_zero_lem_640 (matrix_abs_lt_lem_2 _) h), matrix_linear_eq_zero_lem_242, (matrix_linear_exists_lem_284 x y).1, matrix_linear_eq_lem_4996]
  module
theorem matrix_linear_eq_lem_4074 (x y : IsPolynomialRingsEqPred490 n R) : k.v R (ad D.L R x *ᵥ y) =
    k.a R x * k.v R y - k.a R y * k.v R x + -absDef_436 D R y • k.v R x - -absDef_436 D R x • k.v R y := Matrix.ext fun i j => congrFun (show
      mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ ad D.L R x *ᵥ y = k.a R x *ᵥ mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ y - k.a R y *ᵥ mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ x + -absDef_436 D R y • mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ x -
        -absDef_436 D R x • mvpolyPolyMvpolyDef_106 R (k.E j) *ᵥ y by
    rw [← k.coreArithmeticDef_660, ← k.coreArithmeticDef_660 x, ← k.coreArithmeticDef_660 y, k.abs_le_lem_1766 _ (prod_eq_lem_6 _), k.abs_le_lem_1766 _ (prod_eq_lem_6 _), (matrix_linear_exists_lem_284 x y).2.1, matrix_eq_lem_1910 (PolynomialRingsNs244 D R *ᵥ x), mulVec_add, mulVec_neg]
    module) i
theorem matrix_linear_eq_lem_6978 (w : CombinatoricsGraphNs300 D) (x y : IsPolynomialRingsEqPred490 n R) : k.s R (ad D.L R x *ᵥ y) =
    matrixLinearDef_962 (k.v R x) (k.v R y) + (2 * -absDef_436 D R y) • k.s R x - (2 * -absDef_436 D R x) • k.s R y := Matrix.ext fun i j => by
  have e : ∀ x y, ((k.v R x)ᵀ * J (Fin g) R * k.v R y) i j = _ := fun x y =>
    (congrFun (congrFun (Matrix.mul_assoc _ _ _) i) j).trans (k.matrix_linear_eq_lem_13540 x y)
  simp only [matrixLinearDef_962, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, e, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply,
    (matrix_linear_exists_lem_284 x y).2.2, matrix_eq_lem_1910 (BinaryPolynomial D R *ᵥ x), matrix_eq_lem_1910 (PolynomialRingsNs244 D R *ᵥ y), matrix_linear_eq_lem_6646 w _ (log_sum_prod_exists_lem _), complex_analytic_lt_lem_8, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  split_ifs with c
  exacts [by subst c; ring, by simp]
theorem matrix_linear_eq_lem_1758 (M : IsMatrixLinearIffPred110) (w : CombinatoricsGraphNs300 D) (x y : IsPolynomialRingsEqPred490 n R) : k.ρ R M (ad D.L R x *ᵥ y) = k.ρ R M x * k.ρ R M y - k.ρ R M y * k.ρ R M x := by
  refine Eq.trans ?_ (((M g r).1 R _ _ 0 _ _ _ _ _ _).2.2.2.2 (k.matrix_linear_eq_lem_12732 w x) (k.matrix_linear_eq_lem_12732 w y)).symm
  rw [← k.matrix_linear_eq_lem_3352, ← k.matrix_linear_eq_lem_4074, ← k.matrix_linear_eq_lem_6978 w, ← neg_zero, ← matrix_linear_eq_zero_lem_242 (D := D) x y]; rfl
variable (f : R →+* R')
theorem matrix_det_eq_lem_208 (x : IsPolynomialRingsEqPred490 n R) : (k.a R x).map f = k.a R' (f ∘ x) := by
  change f.mapMatrix (_ - _) = _ - _
  rw [map_sub, map_sum, ← matrix_linear_eq_lem_4172]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [← matrix_eq_lem_1014 f, ← matrix_eq_lem_1014 f, ← matrix_sum_eq_lem_132, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · ext; simp [one_apply, apply_ite f]
theorem matrix_eq_lem_2188 (x : IsPolynomialRingsEqPred490 n R) : (k.v R x).map f = k.v R' (f ∘ x) :=
  Matrix.ext fun i j => (f.map_mulVec _ x i).trans (by rw [matrix_eq_lem_1014]; rfl)
theorem sum_eq_lem_826 (x : IsPolynomialRingsEqPred490 n R) : (k.s R x).map f = k.s R' (f ∘ x) := (diagonal_map f.map_zero).trans (congrArg diagonal (funext fun j => by
  rw [map_mul, map_ofNat, f.map_dotProduct, matrix_eq_lem_1664, ← matrix_mem_lem_158 f, ← funext (f.map_mulVec _ x)]; rfl))
theorem sum_lt_lem_128 (M : IsMatrixLinearIffPred110) (x : IsPolynomialRingsEqPred490 n R) : ∑ i, x i • mvpolyPolyMvpolyDef_106 R (k.ρ ℚ M (Pi.single i 1)) = k.ρ R M x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← show Rat.castHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by by_cases e : j = i <;> simp [e]]
  exact congrArg _ ((matrix_linear_eq_lem_10452 (Rat.castHom R) _ _ _ _).trans (by rw [map_neg, matrix_linear_eq_lem_4172, matrix_det_eq_lem_208, matrix_eq_lem_2188, sum_eq_lem_826]; rfl))
end PolynomialRingsNs2078
end MixedShimura.S
