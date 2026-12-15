module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

attribute [local instance 2000] Pi.Function.module CoreArithmeticNs170.mod

def MatrixLinearNs44 {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance h_step_hyp_19606 {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (MatrixLinearNs44 ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance h_step_hyp_58158 : Module O (MatrixLinearNs44 ω W) where
  smul a w := arithmeticAction W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact core_arithmetic_eq_lem_248 w
  mul_smul a b w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω (a * b)) w =
      arithmeticAction W (Algebra.leftMulMatrix ω a) (arithmeticAction W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact core_arithmetic_eq_lem_24950 _ _ w
  smul_zero a := map_zero (arithmeticAction W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (arithmeticAction W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω (a + b)) w =
      arithmeticAction W (Algebra.leftMulMatrix ω a) w + arithmeticAction W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact matrix_eq_zero_lem_80 _ _ w
  zero_smul w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact matrix_eq_zero_lem_84 w

def prodDef_68 (κ : Type) : (κ → MatrixLinearNs44 ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrix_eq_lem_2546 (x : κ → MatrixLinearNs44 ω W) (k : κ) (d : D) : prodDef_68 ω W κ x (k, d) = x k d :=
  rfl

theorem core_arithmetic_eq_of_matrix_lem_176 (t : Matrix κ' κ O) (x : κ → MatrixLinearNs44 ω W) :
    prodDef_68 ω W κ' (arithmeticAction (MatrixLinearNs44 ω W) t x) = arithmeticAction W (matrixDef_8 ω t) (prodDef_68 ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [matrix_sum_iff_lem_12, Fintype.sum_prod_type, matrix_eq_lem_2546, matrix_sum_iff_lem_12]
  change (∑ i, (arithmeticAction W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (matrix_sum_iff_lem_12 (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem matrix_eq_lem_1092 (t : Matrix κ' κ ℤ) (x : κ → MatrixLinearNs44 ω W) :
    arithmeticAction (MatrixLinearNs44 ω W) (toCoreArithmeticNs16 t : Matrix κ' κ O) x = arithmeticAction (MatrixLinearNs44 ω W) t x := by
  funext k
  rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem matrix_eq_lem_1232 [DecidableEq κ] (a : O) (x : κ → MatrixLinearNs44 ω W) :
    prodDef_68 ω W κ (a • x) = arithmeticAction W (matrixDef_8 ω (a • (1 : Matrix κ κ O))) (prodDef_68 ω W κ x) := by
  rw [← core_arithmetic_eq_of_matrix_lem_176, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]

theorem core_arithmetic_eq_of_matrix_lem_48 (a : O) (t : Matrix κ' κ ℤ) (x : κ → MatrixLinearNs44 ω W) :
    a • arithmeticAction (MatrixLinearNs44 ω W) t x = arithmeticAction (MatrixLinearNs44 ω W) t (a • x) := by
  rw [← matrix_eq_lem_1092, ← matrix_eq_lem_1092]
  exact ((arithmeticAction (MatrixLinearNs44 ω W) (toCoreArithmeticNs16 t : Matrix κ' κ O)).map_smul a x).symm

end AnalyticZeroFree.Field
