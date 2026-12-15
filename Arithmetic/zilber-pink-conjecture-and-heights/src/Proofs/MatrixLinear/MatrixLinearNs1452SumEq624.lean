import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1452Std

set_option autoImplicit false

namespace PureShimura.MatrixLinearNs1452
open Matrix

variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem sum_eq_lem_624 (R : Type) [CommRing R] (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem matrix_linear_eq_lem_10488 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  ext k j; simp [sum_eq_lem_624, add_mul, Finset.sum_add_distrib]

theorem matrix_linear_eq_zero_lem_1308 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  ext k j; simp [sum_eq_lem_624, Finset.mul_sum, mul_assoc]

theorem sum_eq_zero_lem_70 (x : Fin n → ℚ) : ad L ℚ x *ᵥ x = 0 := by
  funext k
  have h1 : (ad L ℚ x *ᵥ x) k = ∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    simp only [mulVec, dotProduct, sum_eq_lem_624, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j, ∑ i, x i * x j * (L.c i k j : ℚ)) = -∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.alt j i k]; push_cast; ring
  rw [h1, Pi.zero_apply]; linarith

theorem sum_eq_lem_1740 (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ)) =
      ∑ k, (L.c i k j : ℚ) • (L.c k).map (Int.cast : ℤ → ℚ) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h ⊢
  exact_mod_cast h

theorem matrix_linear_eq_lem_1820 (x y : Fin n → ℚ) :
    ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x = ad L ℚ (ad L ℚ x *ᵥ y) := by
  have hx : ad L ℚ x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  have hy : ad L ℚ y = ∑ j, y j • (L.c j).map (Int.cast : ℤ → ℚ) := rfl
  have lhs : ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x =
      ∑ i, ∑ j, (x i * y j) • (((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ))) := by
    rw [hx, hy, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [lhs]
  simp only [sum_eq_lem_1740, Finset.smul_sum, smul_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_eq_lem_624, mulVec, dotProduct, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply]; ring

theorem matrix_linear_eq_lem_12106 (x y z : Fin n → ℚ) : ad L ℚ (x + y) *ᵥ z = ad L ℚ x *ᵥ z + ad L ℚ y *ᵥ z := by
  rw [matrix_linear_eq_lem_10488, add_mulVec]

theorem matrix_linear_eq_lem_8572 (x y z : Fin n → ℚ) :
    ad L ℚ x *ᵥ (ad L ℚ y *ᵥ z) = ad L ℚ (ad L ℚ x *ᵥ y) *ᵥ z + ad L ℚ y *ᵥ (ad L ℚ x *ᵥ z) := by
  rw [← matrix_linear_eq_lem_1820, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel

def MatrixLinearStruct156 (_L : MatrixMatrixSumStruct n) : Type := Fin n → ℚ

instance : AddCommGroup (MatrixLinearStruct156 L) := inferInstanceAs (AddCommGroup (Fin n → ℚ))
instance : Module ℚ (MatrixLinearStruct156 L) := inferInstanceAs (Module ℚ (Fin n → ℚ))
instance : FiniteDimensional ℚ (MatrixLinearStruct156 L) := inferInstanceAs (FiniteDimensional ℚ (Fin n → ℚ))

instance : LieRing (MatrixLinearStruct156 L) where
  __ := (inferInstance : AddCommGroup (MatrixLinearStruct156 L))
  bracket x y := (ad L ℚ x *ᵥ y : Fin n → ℚ)
  add_lie x y z := matrix_linear_eq_lem_12106 L x y z
  lie_add x y z := mulVec_add (ad L ℚ x) (y : Fin n → ℚ) z
  lie_self x := sum_eq_zero_lem_70 L x
  leibniz_lie x y z := matrix_linear_eq_lem_8572 L x y z

instance : LieAlgebra ℚ (MatrixLinearStruct156 L) where
  lie_smul a x y := mulVec_smul (ad L ℚ x) a (y : Fin n → ℚ)

theorem matrix_eq_lem_280 (x y : MatrixLinearStruct156 L) : ⁅x, y⁆ = (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) := rfl

end PureShimura.MatrixLinearNs1452

namespace PureShimura.MatrixLinearNs1452
open Matrix

noncomputable section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem matrix_linear_eq_lem_3832 (x v : MatrixLinearStruct156 L) :
    LieModule.toEnd ℚ (MatrixLinearStruct156 L) (MatrixLinearStruct156 L) x v = (ad L ℚ x *ᵥ (v : Fin n → ℚ) : Fin n → ℚ) := rfl

def matrixLinearDef_852 : Module.Basis (Fin n) ℚ (MatrixLinearStruct156 L) := Pi.basisFun ℚ (Fin n)

theorem matrix_linear_eq_lem_1982 (j : Fin n) : (matrixLinearDef_852 L j : Fin n → ℚ) = Pi.single j 1 :=
  Pi.basisFun_apply ℚ (Fin n) j

theorem matrix_eq_lem_1916 (v : MatrixLinearStruct156 L) (i : Fin n) : (matrixLinearDef_852 L).repr v i = (v : Fin n → ℚ) i :=
  Pi.basisFun_repr ℚ (Fin n) v i

theorem matrix_eq_lem_1746 (x : MatrixLinearStruct156 L) :
    LinearMap.toMatrix (matrixLinearDef_852 L) (matrixLinearDef_852 L) (LieModule.toEnd ℚ (MatrixLinearStruct156 L) (MatrixLinearStruct156 L) x) = ad L ℚ x := by
  ext i j
  rw [LinearMap.toMatrix_apply, matrix_eq_lem_1916, matrix_linear_eq_lem_3832, matrix_linear_eq_lem_1982]
  simp [mulVec_single]

theorem matrix_linear_eq_lem_10046 (x y : MatrixLinearStruct156 L) :
    killingForm ℚ (MatrixLinearStruct156 L) x y = (ad L ℚ x * ad L ℚ y).trace := by
  rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (matrixLinearDef_852 L),
    LinearMap.toMatrix_comp (matrixLinearDef_852 L) (matrixLinearDef_852 L) (matrixLinearDef_852 L), matrix_eq_lem_1746, matrix_eq_lem_1746]

theorem matrix_linear_eq_lem_7292 (R : Type) [CommRing R] (j : Fin n) :
    ad L R (Pi.single j 1) = (L.c j).map (Int.cast : ℤ → R) := by
  ext a b
  simp [sum_eq_lem_624, Pi.single_apply]

theorem matrix_linear_eq_lem_9478 (i j : Fin n) :
    matrix_linear_mem_lem_2370 L ℚ i j = ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map (Int.cast : ℤ → ℚ)).trace := by
  simp only [matrix_linear_mem_lem_2370, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem matrix_linear_eq_lem_8290 (x : MatrixLinearStruct156 L) (j : Fin n) :
    killingForm ℚ (MatrixLinearStruct156 L) x (matrixLinearDef_852 L j) = ((x : Fin n → ℚ) ᵥ* matrix_linear_mem_lem_2370 L ℚ) j := by
  rw [matrix_linear_eq_lem_10046]
  have : ad L ℚ (matrixLinearDef_852 L j : Fin n → ℚ) = (L.c j).map (Int.cast : ℤ → ℚ) := by
    rw [matrix_linear_eq_lem_1982, matrix_linear_eq_lem_7292]
  rw [this]
  simp only [vecMul, dotProduct, matrix_linear_eq_lem_9478]
  have hx : ad L ℚ x = ∑ i, (x : Fin n → ℚ) i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  rw [hx, Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace_smul]

instance h_step_hyp_6110 [Fact ((matrix_linear_mem_lem_2370 L ℚ).det ≠ 0)] : LieAlgebra.IsKilling ℚ (MatrixLinearStruct156 L) := by
  constructor
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have core_arithmetic_eq_lem_15176 : (x : Fin n → ℚ) ᵥ* matrix_linear_mem_lem_2370 L ℚ = 0 := by
    funext j
    rw [Pi.zero_apply, ← matrix_linear_eq_lem_8290]
    have h := hx (matrixLinearDef_852 L j) (LieSubmodule.mem_top _)
    rwa [LieModule.traceForm_comm] at h
  have h0 : (x : Fin n → ℚ) = 0 := Matrix.eq_zero_of_vecMul_eq_zero (Fact.out) core_arithmetic_eq_lem_15176
  rw [LieSubmodule.mem_bot]
  exact h0

end
end PureShimura.MatrixLinearNs1452

namespace PureShimura.MatrixLinearNs1452
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (S : Set (Fin n))

structure MatrixLinearStruct234 : Prop where
  diag : ∀ i ∈ S, (L.c i).IsDiag
  iff : ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0

def IsSumEqZeroPred12 (j : Fin n) (x : Fin n → ℚ) : ℚ := ∑ i, x i * (L.c i j j : ℚ)

variable [Fact (MatrixLinearStruct234 L S)]

theorem matrix_linear_eq_zero_lem_824 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) (i : Fin n) {j p : Fin n} (hpj : j ≠ p) :
    x i * (L.c i j p : ℚ) = 0 := by
  by_cases hi : i ∈ S
  · rw [((Fact.out : MatrixLinearStruct234 L S).diag i hi) hpj]; simp
  · rw [hx i hi, zero_mul]

theorem matrix_linear_eq_lem_6728 (x v : Fin n → ℚ) (hx : ∀ j ∉ S, x j = 0) :
    ad L ℚ x *ᵥ v = fun j => IsSumEqZeroPred12 L j x * v j := by
  funext j
  simp only [mulVec, dotProduct, sum_eq_lem_624, IsSumEqZeroPred12]
  rw [Finset.sum_eq_single j]
  · intro p _ hp
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [matrix_linear_eq_zero_lem_824 L S hx i (Ne.symm hp), zero_mul]
  · simp

theorem matrix_linear_eq_zero_lem_768 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {j : Fin n} (hj : j ∈ S) : IsSumEqZeroPred12 L j x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [((Fact.out : MatrixLinearStruct234 L S).iff j).1 hj i hi]; simp
  · rw [hx i hi, zero_mul]

theorem matrix_linear_eq_lem_5918 {i : Fin n} (j : Fin n) : IsSumEqZeroPred12 L j (Pi.single i 1) = L.c i j j := by
  simp [IsSumEqZeroPred12, Pi.single_apply]

def matrixLinearDef_1544 : LieSubalgebra ℚ (MatrixLinearStruct156 L) where
  carrier := {x | ∀ j ∉ S, (x : Fin n → ℚ) j = 0}
  add_mem' {x y} hx hy j hj := by
    show (x : Fin n → ℚ) j + (y : Fin n → ℚ) j = 0
    rw [hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' a x hx j hj := by
    show a * (x : Fin n → ℚ) j = 0
    rw [hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    have e := congrFun (matrix_linear_eq_lem_6728 L S x y hx) j
    refine e.trans ?_
    show IsSumEqZeroPred12 L j x * (y : Fin n → ℚ) j = 0
    rw [hy j hj, mul_zero]

theorem matrix_linear_iff_lem_914 (x : MatrixLinearStruct156 L) : x ∈ matrixLinearDef_1544 L S ↔ ∀ j ∉ S, (x : Fin n → ℚ) j = 0 := Iff.rfl

theorem matrix_linear_eq_zero_lem_898 {i : Fin n} (hi : i ∈ S) : matrixLinearDef_852 L i ∈ matrixLinearDef_1544 L S := by
  intro j hj
  rw [matrix_linear_eq_lem_1982, Pi.single_apply, if_neg (fun h : j = i => hj (by rw [h]; exact hi))]

theorem matrix_linear_eq_zero_lem_656 (x y : MatrixLinearStruct156 L) (hx : x ∈ matrixLinearDef_1544 L S) (hy : y ∈ matrixLinearDef_1544 L S) : ⁅x, y⁆ = 0 := by
  show (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) = 0
  funext j
  have e := congrFun (matrix_linear_eq_lem_6728 L S x y hx) j
  refine e.trans ?_
  show IsSumEqZeroPred12 L j x * (y : Fin n → ℚ) j = 0
  by_cases hj : j ∈ S
  · rw [matrix_linear_eq_zero_lem_768 L S hx hj, zero_mul]
  · rw [hy j hj, mul_zero]

instance h_step_hyp_12758 : IsLieAbelian (matrixLinearDef_1544 L S) := by
  constructor
  intro x y
  apply Subtype.ext
  exact matrix_linear_eq_zero_lem_656 L S x y x.2 y.2

instance h_step_hyp_54266 : (matrixLinearDef_1544 L S).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    intro j hj
    have coeff_ne_zero_of_val_lem : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : MatrixLinearStruct234 L S).iff j).2 h)
    push_neg at coeff_ne_zero_of_val_lem
    obtain ⟨i, hi, hc⟩ := coeff_ne_zero_of_val_lem
    have hm := matrix_linear_eq_zero_lem_898 L S hi
    have h1 : ⁅matrixLinearDef_852 L i, x⁆ ∈ matrixLinearDef_1544 L S := by
      first
        | exact hx _ hm
        | (rw [← lie_skew]; exact neg_mem (hx _ hm))
    have h2 : (ad L ℚ (matrixLinearDef_852 L i) *ᵥ (x : Fin n → ℚ)) j = 0 := h1 j hj
    have e := congrFun (matrix_linear_eq_lem_6728 L S (matrixLinearDef_852 L i) x hm) j
    have h3 : IsSumEqZeroPred12 L j (matrixLinearDef_852 L i) * (x : Fin n → ℚ) j = 0 := e.symm.trans h2
    have e2 : IsSumEqZeroPred12 L j (matrixLinearDef_852 L i) = L.c i j j := by rw [matrix_linear_eq_lem_1982]; exact matrix_linear_eq_lem_5918 L j
    rw [e2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hc)

theorem matrix_linear_eq_lem_12500 (u v : MatrixLinearStruct156 L) (h : ∀ k, (u : Fin n → ℚ) k = (v : Fin n → ℚ) k) : u = v := funext h

theorem matrix_linear_eq_lem_2682 (x : matrixLinearDef_1544 L S) (v : MatrixLinearStruct156 L) (k : Fin n) :
    (LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x v : Fin n → ℚ) k = IsSumEqZeroPred12 L k (x : MatrixLinearStruct156 L) * (v : Fin n → ℚ) k :=
  congrFun (matrix_linear_eq_lem_6728 L S (x : MatrixLinearStruct156 L) v x.2) k

theorem matrix_linear_eq_zero_lem_642 (x : matrixLinearDef_1544 L S) (j : Fin n) :
    (LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x - IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) • 1) (matrixLinearDef_852 L j) = 0 := by
  apply matrix_linear_eq_lem_12500; intro k
  have e := matrix_linear_eq_lem_2682 L S x (matrixLinearDef_852 L j) k
  have e2 : ((LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x - IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) • 1) (matrixLinearDef_852 L j) : Fin n → ℚ) k =
      (LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x (matrixLinearDef_852 L j) : Fin n → ℚ) k -
        IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) * (matrixLinearDef_852 L j : Fin n → ℚ) k := rfl
  rw [e2, e, matrix_linear_eq_lem_1982]
  by_cases hk : k = j
  · subst hk; rw [sub_self]; rfl
  · simp [Pi.single_apply, hk]
    rfl

instance h_step_hyp_28248 : LieModule.IsTriangularizable ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) := by
  constructor
  intro x
  rw [eq_top_iff]
  intro v _
  rw [← (matrixLinearDef_852 L).sum_repr v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L)) ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one]; exact matrix_linear_eq_zero_lem_642 L S x j⟩

end
end PureShimura.MatrixLinearNs1452

namespace PureShimura.MatrixLinearNs1452
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (S : Set (Fin n)) [Fact (MatrixLinearStruct234 L S)]

theorem matrix_linear_eq_lem_5778 (x : matrixLinearDef_1544 L S) (c : ℚ) (j : Fin n) (k : ℕ) (v : MatrixLinearStruct156 L) :
    (((LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x - c • 1) ^ k) v : Fin n → ℚ) j =
      (IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) - c) ^ k * (v : Fin n → ℚ) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e2 : ((LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x - c • 1)
        (((LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x - c • 1) ^ k) v) : Fin n → ℚ) j =
        (LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x
          (((LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x - c • 1) ^ k) v) : Fin n → ℚ) j -
        c * ((((LieModule.toEnd ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) x - c • 1) ^ k) v : MatrixLinearStruct156 L) : Fin n → ℚ) j := rfl
    rw [e2, matrix_linear_eq_lem_2682, ih, pow_succ]
    ring

theorem matrix_linear_eq_lem_11082 (χ : matrixLinearDef_1544 L S → ℚ) (v : MatrixLinearStruct156 L) (core_arithmetic_eq_lem_15176 : v ∈ LieModule.genWeightSpace (MatrixLinearStruct156 L) χ)
    (j : Fin n) (hj : (v : Fin n → ℚ) j ≠ 0) (x : matrixLinearDef_1544 L S) : χ x = IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace _ _ _).1 core_arithmetic_eq_lem_15176 x
  have h := matrix_linear_eq_lem_5778 L S x (χ x) j k v
  rw [hk] at h
  have h0 : (IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) - χ x) ^ k * (v : Fin n → ℚ) j = 0 := h.symm
  by_contra coeff_ne_zero_of_val_lem
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 (Ne.symm coeff_ne_zero_of_val_lem))) hj) h0

end
end PureShimura.MatrixLinearNs1452

namespace PureShimura.MatrixLinearNs1452
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (S : Set (Fin n)) [Fact (MatrixLinearStruct234 L S)]

theorem matrix_linear_mem_lem_2780 (j : Fin n) :
    matrixLinearDef_852 L j ∈ LieModule.genWeightSpace (MatrixLinearStruct156 L) (fun x : matrixLinearDef_1544 L S => IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L)) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  exact ⟨1, by rw [pow_one]; exact matrix_linear_eq_zero_lem_642 L S x j⟩

theorem matrix_linear_ne_zero_lem_548 (j : Fin n) : matrixLinearDef_852 L j ≠ 0 := (matrixLinearDef_852 L).ne_zero j

def matrixLinearDef_236 (j : Fin n) : LieModule.Weight ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L) :=
  ⟨fun x => IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L), fun h => by
    have := matrix_linear_mem_lem_2780 L S j
    rw [h, LieSubmodule.mem_bot] at this
    exact matrix_linear_ne_zero_lem_548 L j this⟩

theorem matrix_linear_eq_lem_488 (j : Fin n) (x : matrixLinearDef_1544 L S) : matrixLinearDef_236 L S j x = IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) := rfl

theorem matrix_linear_eq_zero_lem_1032 (j : Fin n) (hj : j ∉ S) : (matrixLinearDef_236 L S j).IsNonZero := by
  intro hz
  have coeff_ne_zero_of_val_lem : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : MatrixLinearStruct234 L S).iff j).2 h)
  push_neg at coeff_ne_zero_of_val_lem
  obtain ⟨i, hi, hc⟩ := coeff_ne_zero_of_val_lem
  have h1 := congrFun hz ⟨matrixLinearDef_852 L i, matrix_linear_eq_zero_lem_898 L S hi⟩
  have h2 : IsSumEqZeroPred12 L j (matrixLinearDef_852 L i) = 0 := h1
  have e : IsSumEqZeroPred12 L j (matrixLinearDef_852 L i) = L.c i j j := by rw [matrix_linear_eq_lem_1982]; exact matrix_linear_eq_lem_5918 L j
  rw [e] at h2
  exact hc (by exact_mod_cast h2)

theorem matrix_linear_exists_lem_1484 (j : Fin n) (hj : j ∉ S) : matrixLinearDef_236 L S j ∈ (matrixLinearDef_1544 L S).root := by
  simpa [LieSubalgebra.root] using matrix_linear_eq_zero_lem_1032 L S j hj

theorem matrix_linear_exists_lem_1016 (ρ : LieModule.Weight ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L)) (hρ : ρ.IsNonZero) :
    ∃ j, j ∉ S ∧ ∀ x, ρ x = IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L) := by
  have hex : ∃ v ∈ LieModule.genWeightSpace (MatrixLinearStruct156 L) ρ, v ≠ 0 := by
    by_contra h
    push_neg at h
    exact LieModule.Weight.genWeightSpace_ne_bot _ ρ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := hex
  have : ∃ j, (v : Fin n → ℚ) j ≠ 0 := by
    by_contra h
    push_neg at h
    exact abs_sum_le_lem_246 (funext h)
  obtain ⟨j, hj⟩ := this
  have hx := matrix_linear_eq_lem_11082 L S ρ v core_arithmetic_eq_lem_15176 j hj
  refine ⟨j, fun h_mem_hyp_3684 => hρ ?_, hx⟩
  funext x
  rw [hx]
  exact matrix_linear_eq_zero_lem_768 L S x.2 h_mem_hyp_3684

theorem matrix_linear_eq_of_det_lem_66 [Fact ((matrix_linear_mem_lem_2370 L ℚ).det ≠ 0)] (i j : Fin n) (hi : i ∉ S)
    (hij : ∀ x : matrixLinearDef_1544 L S, IsSumEqZeroPred12 L i (x : MatrixLinearStruct156 L) = IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L)) : i = j := by
  have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (matrixLinearDef_236 L S i) (matrix_linear_eq_zero_lem_1032 L S i hi)
  have polynomial_rings_eq_lem : matrixLinearDef_852 L i ∈ LieAlgebra.rootSpace (matrixLinearDef_1544 L S) (matrixLinearDef_236 L S i) := matrix_linear_mem_lem_2780 L S i
  have matrix_linear_mem_of_norm_lem_8 : matrixLinearDef_852 L j ∈ LieAlgebra.rootSpace (matrixLinearDef_1544 L S) (matrixLinearDef_236 L S i) := by
    have := matrix_linear_mem_lem_2780 L S j
    have e : (fun x : matrixLinearDef_1544 L S => IsSumEqZeroPred12 L j (x : MatrixLinearStruct156 L)) = (matrixLinearDef_236 L S i : matrixLinearDef_1544 L S → ℚ) :=
      funext fun x => (hij x).symm
    rw [e] at this
    exact this
  have nz : (⟨matrixLinearDef_852 L i, polynomial_rings_eq_lem⟩ : LieAlgebra.rootSpace (matrixLinearDef_1544 L S) (matrixLinearDef_236 L S i)) ≠ 0 := fun h =>
    matrix_linear_ne_zero_lem_548 L i (congrArg (fun w : LieAlgebra.rootSpace (matrixLinearDef_1544 L S) (matrixLinearDef_236 L S i) => (w : MatrixLinearStruct156 L)) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨matrixLinearDef_852 L j, matrix_linear_mem_of_norm_lem_8⟩
  have h3 : c * (matrixLinearDef_852 L i : Fin n → ℚ) j = (matrixLinearDef_852 L j : Fin n → ℚ) j :=
    congrArg (fun w : LieAlgebra.rootSpace (matrixLinearDef_1544 L S) (matrixLinearDef_236 L S i) => ((w : MatrixLinearStruct156 L) : Fin n → ℚ) j) hc
  rw [matrix_linear_eq_lem_1982, matrix_linear_eq_lem_1982] at h3
  by_contra coeff_ne_zero_of_val_lem
  simp [Pi.single_apply, Ne.symm coeff_ne_zero_of_val_lem] at h3

end
end PureShimura.MatrixLinearNs1452

namespace PureShimura.MatrixLinearNs1452
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (S : Set (Fin n)) [Fact (MatrixLinearStruct234 L S)] [Fact ((matrix_linear_mem_lem_2370 L ℚ).det ≠ 0)]

abbrev linIndepSuppDef := LieAlgebra.IsKilling.rootSystem (matrixLinearDef_1544 L S)

variable (b : (linIndepSuppDef L S).Base)

theorem lin_indep_supp_eq_zero_lem : LinearIndependent ℚ (fun i : b.support => (linIndepSuppDef L S).root i) := b.linearIndepOn_root

theorem matrix_linear_eq_zero_lem_1170 (χ : LieModule.Weight ℚ (matrixLinearDef_1544 L S) (MatrixLinearStruct156 L)) (hχ : ¬ χ.IsNonZero) :
    χ.toLinear = 0 :=
  LinearMap.ext fun x => by
    rw [LieModule.Weight.toLinear_apply]
    exact congrFun (not_not.1 hχ) x

theorem submodule_supp_le_lem : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : b.support => (linIndepSuppDef L S).root i)) := by
  rw [← LieAlgebra.IsKilling.span_weight_eq_top (H := matrixLinearDef_1544 L S), Submodule.span_le]
  rintro _ ⟨χ, rfl⟩
  have polynomial_rings_eq_lem_148 : ∀ φ ∈ AddSubmonoid.closure ((linIndepSuppDef L S).root '' ↑b.support),
      φ ∈ Submodule.span ℚ (Set.range (fun i : b.support => (linIndepSuppDef L S).root i)) := by
    intro φ hφ
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℚ
      (Set.range (fun i : b.support => (linIndepSuppDef L S).root i))).toAddSubmonoid)).2 ?_ hφ
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  by_cases hχ : χ.IsNonZero
  · have hm : χ ∈ (matrixLinearDef_1544 L S).root := by simpa [LieSubalgebra.root] using hχ
    have e : (linIndepSuppDef L S).root ⟨χ, hm⟩ = χ.toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨χ, hm⟩ with h | h
    · rw [e] at h; exact polynomial_rings_eq_lem_148 _ h
    · rw [e] at h
      have := Submodule.neg_mem _ (polynomial_rings_eq_lem_148 _ h)
      rwa [neg_neg] at this
  · rw [SetLike.mem_coe, matrix_linear_eq_zero_lem_1170 L S χ hχ]
    exact Submodule.zero_mem _

def suppDef : Module.Basis b.support ℚ (Module.Dual ℚ (matrixLinearDef_1544 L S)) :=
  Module.Basis.mk (lin_indep_supp_eq_zero_lem L S b) (submodule_supp_le_lem L S b)

theorem supp_exists_lem_16 (i : b.support) : suppDef L S b i = (linIndepSuppDef L S).root i :=
  Module.Basis.mk_apply _ _ _

theorem matrix_linear_eq_of_supp_lem_14 (φ : Module.Dual ℚ (matrixLinearDef_1544 L S)) (hφ : φ ∈ AddSubmonoid.closure ((linIndepSuppDef L S).root '' ↑b.support))
    (k : b.support) : ∃ m : ℕ, (suppDef L S b).repr φ k = m := by
  classical
  induction hφ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [← supp_exists_lem_16 L S b ⟨i, hi⟩, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; ring⟩

theorem matrix_linear_exists_lem_504 (j : Fin n) :
    (∀ k, ∃ m : ℕ, (suppDef L S b).repr (matrixLinearDef_236 L S j).toLinear k = m) ∨
      (∀ k, ∃ m : ℕ, (suppDef L S b).repr (matrixLinearDef_236 L S j).toLinear k = -m) := by
  by_cases hj : j ∈ S
  · have h0 : (matrixLinearDef_236 L S j).toLinear = 0 := LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact matrix_linear_eq_zero_lem_768 L S x.2 hj
    left
    intro k
    exact ⟨0, by rw [h0]; simp⟩
  · have e : (linIndepSuppDef L S).root ⟨matrixLinearDef_236 L S j, matrix_linear_exists_lem_1484 L S j hj⟩ = (matrixLinearDef_236 L S j).toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨matrixLinearDef_236 L S j, matrix_linear_exists_lem_1484 L S j hj⟩ with h | h
    · rw [e] at h
      exact Or.inl (matrix_linear_eq_of_supp_lem_14 L S b _ h)
    · rw [e] at h
      right
      intro k
      obtain ⟨m, hm⟩ := matrix_linear_eq_of_supp_lem_14 L S b _ h k
      refine ⟨m, ?_⟩
      rw [map_neg, Finsupp.neg_apply] at hm
      linarith

end
end PureShimura.MatrixLinearNs1452

namespace PureShimura.MatrixLinearNs1452
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (S : Set (Fin n)) [Fact (MatrixLinearStruct234 L S)]

theorem matrix_linear_eq_lem_2344 {m : Fin n} (hm : m ∈ S) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    L.c m k k = L.c m i i + L.c m j j := by
  have hd := (Fact.out : MatrixLinearStruct234 L S).diag m hm
  have hj : (L.c m * L.c i - L.c i * L.c m) k j = (∑ p, L.c m p i • L.c p) k j := by rw [L.jac m i]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply] at hj
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  have e1 : ∑ p, L.c m k p * L.c i p j = L.c m k k * L.c i k j :=
    Finset.sum_eq_single k (fun p _ hp => by rw [hd (Ne.symm hp), zero_mul]) (by simp)
  have e2 : ∑ p, L.c i k p * L.c m p j = L.c i k j * L.c m j j :=
    Finset.sum_eq_single j (fun p _ hp => by rw [hd hp, mul_zero]) (by simp)
  have matrix_linear_eq_lem_9940 : ∑ p, L.c m p i * L.c p k j = L.c m i i * L.c i k j :=
    Finset.sum_eq_single i (fun p _ hp => by rw [hd hp, zero_mul]) (by simp)
  rw [e1, e2, matrix_linear_eq_lem_9940] at hj
  have h2 : L.c i k j * (L.c m k k - L.c m j j - L.c m i i) = 0 := by linear_combination hj
  have h3 := (mul_eq_zero.1 h2).resolve_left h
  linarith

theorem matrix_linear_eq_lem_5384 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    IsSumEqZeroPred12 L k x = IsSumEqZeroPred12 L i x + IsSumEqZeroPred12 L j x := by
  simp only [IsSumEqZeroPred12, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [matrix_linear_eq_lem_2344 L S hm h]; push_cast; ring
  · rw [hx m hm]; ring

def matrixLinearDef_624 [DecidablePred (· ∈ S)] : matrixLinearDef_1544 L S ≃ₗ[ℚ] ({i // i ∈ S} → ℚ) where
  toFun h i := ((h : MatrixLinearStruct156 L) : Fin n → ℚ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0 : Fin n → ℚ), fun j hj => by
    show (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]⟩
  left_inv h := by
    apply Subtype.ext
    apply matrix_linear_eq_lem_12500
    intro j
    show (if hj : j ∈ S then ((h : MatrixLinearStruct156 L) : Fin n → ℚ) j else 0) = ((h : MatrixLinearStruct156 L) : Fin n → ℚ) j
    split_ifs with hj
    · rfl
    · exact (h.2 j hj).symm
  right_inv v := by
    funext i
    show (if hj : i.1 ∈ S then v ⟨i.1, hj⟩ else 0) = v i
    rw [dif_pos i.2]

theorem finrank_card_mem_lem [DecidablePred (· ∈ S)] :
    Module.finrank ℚ (matrixLinearDef_1544 L S) = (Finset.univ.filter (· ∈ S)).card := by
  rw [(matrixLinearDef_624 L S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end
end PureShimura.MatrixLinearNs1452

namespace PureShimura.MatrixLinearNs1452
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (S : Set (Fin n)) [Fact (MatrixLinearStruct234 L S)] [Fact ((matrix_linear_mem_lem_2370 L ℚ).det ≠ 0)]
  (b : (linIndepSuppDef L S).Base)

def cardSuppDef : ℕ := Fintype.card b.support

def suppDef_4 : Fin (cardSuppDef L S b) ≃ b.support := (Fintype.equivFin b.support).symm

def matrixLinearDef_1400 (j : Fin n) (k : Fin (cardSuppDef L S b)) : ℤ :=
  ⌊(suppDef L S b).repr (matrixLinearDef_236 L S j).toLinear (suppDef_4 L S b k)⌋

theorem matrix_linear_eq_lem_11438 (j : Fin n) (k : Fin (cardSuppDef L S b)) :
    (matrixLinearDef_1400 L S b j k : ℚ) = (suppDef L S b).repr (matrixLinearDef_236 L S j).toLinear (suppDef_4 L S b k) := by
  rcases matrix_linear_exists_lem_504 L S b j with h | h
  · obtain ⟨m, hm⟩ := h (suppDef_4 L S b k)
    rw [matrixLinearDef_1400, hm]
    simp
  · obtain ⟨m, hm⟩ := h (suppDef_4 L S b k)
    have e : (-(m : ℚ)) = ((-(m : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [matrixLinearDef_1400, hm, e, Int.floor_intCast]

theorem matrix_linear_eq_lem_1044 (i j : Fin n) (h : matrixLinearDef_1400 L S b i = matrixLinearDef_1400 L S b j) :
    (matrixLinearDef_236 L S i).toLinear = (matrixLinearDef_236 L S j).toLinear := by
  apply (suppDef L S b).repr.injective
  ext k
  obtain ⟨k', rfl⟩ := (suppDef_4 L S b).surjective k
  rw [← matrix_linear_eq_lem_11438, ← matrix_linear_eq_lem_11438, h]

theorem matrix_linear_iff_lem_212 (j : Fin n) : (matrixLinearDef_236 L S j).toLinear = 0 ↔ j ∈ S := by
  constructor
  · intro h
    refine ((Fact.out : MatrixLinearStruct234 L S).iff j).2 fun m hm => ?_
    have h1 := LinearMap.congr_fun h ⟨matrixLinearDef_852 L m, matrix_linear_eq_zero_lem_898 L S hm⟩
    rw [LieModule.Weight.toLinear_apply] at h1
    have h2 : IsSumEqZeroPred12 L j (matrixLinearDef_852 L m) = 0 := h1
    have e : IsSumEqZeroPred12 L j (matrixLinearDef_852 L m) = L.c m j j := by rw [matrix_linear_eq_lem_1982]; exact matrix_linear_eq_lem_5918 L j
    rw [e] at h2
    exact_mod_cast h2
  · intro hj
    exact LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact matrix_linear_eq_zero_lem_768 L S x.2 hj

theorem matrix_linear_iff_lem_778 (j : Fin n) : matrixLinearDef_1400 L S b j = 0 ↔ j ∈ S := by
  rw [← matrix_linear_iff_lem_212 L S j]
  constructor
  · intro h
    apply (suppDef L S b).repr.injective
    ext k
    obtain ⟨k', rfl⟩ := (suppDef_4 L S b).surjective k
    rw [← matrix_linear_eq_lem_11438, h]
    simp
  · intro h
    funext k
    have := matrix_linear_eq_lem_11438 L S b j k
    rw [h, map_zero, Finsupp.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this

def matrixLinearDef_1326 : PolynomialRingsNs1684.ArtinGaloisNs1828 n (cardSuppDef L S b) where
  L := L
  wt := matrixLinearDef_1400 L S b
  matrixLinearDef_1292 i j k h := by
    funext k'
    have e : (matrixLinearDef_236 L S k).toLinear = (matrixLinearDef_236 L S i).toLinear + (matrixLinearDef_236 L S j).toLinear :=
      LinearMap.ext fun x => by
        rw [LinearMap.add_apply, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
          LieModule.Weight.toLinear_apply]
        exact matrix_linear_eq_lem_5384 L S x.2 h
    have := matrix_linear_eq_lem_11438 L S b k k'
    rw [e, map_add, Finsupp.add_apply, ← matrix_linear_eq_lem_11438, ← matrix_linear_eq_lem_11438] at this
    rw [Pi.add_apply]
    exact_mod_cast this
  one i j h coeff_ne_zero_of_val_lem := by
    have hi : i ∉ S := fun hi => coeff_ne_zero_of_val_lem ((matrix_linear_iff_lem_778 L S b i).2 hi)
    refine matrix_linear_eq_of_det_lem_66 L S i j hi fun x => ?_
    have := LinearMap.congr_fun (matrix_linear_eq_lem_1044 L S b i j h) x
    rw [LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply] at this
    exact this
  matrix_linear_eq_lem_7380 i j h := by
    have hi : i ∈ S := (matrix_linear_iff_lem_778 L S b i).1 h
    have hd := (Fact.out : MatrixLinearStruct234 L S).diag i hi
    rw [Submodule.mem_span_singleton]
    refine ⟨L.c i j j, ?_⟩
    funext a
    rw [matrix_linear_eq_lem_7292]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, Matrix.map_apply, Int.cast_id]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha, hd ha]

theorem matrix_linear_prop_lem_1766 (hc : ∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) : Std (matrixLinearDef_1326 L S b) where
  matrix_linear_mem_lem_2370 := (Fact.out : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0)
  convexMeasureDef_696 i hi := by
    have e : ad (matrixLinearDef_1326 L S b).L ℤ (Pi.single i 1) = L.c i := by
      show ad L ℤ (Pi.single i 1) = L.c i
      rw [matrix_linear_eq_lem_7292]
      ext a c
      simp
    rw [e]
    rcases hc i with hd | h3
    · have h0 : L.c i = 0 := by
        ext a c
        rw [Matrix.zero_apply]
        by_cases hac : a = c
        · subst hac
          by_contra coeff_ne_zero_of_val_lem
          apply hi
          have hg := (matrixLinearDef_1326 L S b).matrixLinearDef_1292 i a a coeff_ne_zero_of_val_lem
          funext k
          have := congrFun hg k
          rw [Pi.add_apply] at this
          rw [Pi.zero_apply]
          linarith
        · exact hd hac
      rw [h0]
      simp
    · exact h3
  base := by
    classical
    refine ⟨fun k => ?_, fun i => ?_⟩
    · set ρ := suppDef_4 L S b k with hρ
      have hnz : (ρ.1.1).IsNonZero := (Finset.mem_filter.1 ρ.1.2).2
      obtain ⟨j, _, hj⟩ := matrix_linear_exists_lem_1016 L S ρ.1.1 hnz
      refine ⟨j, ?_⟩
      have e : (matrixLinearDef_236 L S j).toLinear = suppDef L S b ρ := by
        rw [supp_exists_lem_16]
        exact LinearMap.ext fun x => by
          rw [LieModule.Weight.toLinear_apply]
          exact (hj x).symm
      funext k'
      have := matrix_linear_eq_lem_11438 L S b j k'
      rw [e, Module.Basis.repr_self, Finsupp.single_apply] at this
      show matrixLinearDef_1400 L S b j k' = (Pi.single k (1 : ℤ) : Fin (cardSuppDef L S b) → ℤ) k'
      rw [Pi.single_apply]
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at this
        rw [if_pos rfl]
        exact_mod_cast this
      · rw [if_neg (fun h => hk ((suppDef_4 L S b).injective h).symm)] at this
        rw [if_neg hk]
        exact_mod_cast this
    · rcases matrix_linear_exists_lem_504 L S b i with h | h
      · left
        intro k
        obtain ⟨m, hm⟩ := h (suppDef_4 L S b k)
        have h2 : (matrixLinearDef_1400 L S b i k : ℚ) = m := (matrix_linear_eq_lem_11438 L S b i k).trans hm
        have h3 : (0 : ℚ) ≤ matrixLinearDef_1400 L S b i k := h2 ▸ Nat.cast_nonneg m
        show (0 : ℤ) ≤ matrixLinearDef_1400 L S b i k
        exact_mod_cast h3
      · right
        intro k
        obtain ⟨m, hm⟩ := h (suppDef_4 L S b k)
        have h2 : (matrixLinearDef_1400 L S b i k : ℚ) = -m := (matrix_linear_eq_lem_11438 L S b i k).trans hm
        have h3 : (matrixLinearDef_1400 L S b i k : ℚ) ≤ 0 := by rw [h2]; exact neg_nonpos.2 (Nat.cast_nonneg m)
        show matrixLinearDef_1400 L S b i k ≤ (0 : ℤ)
        exact_mod_cast h3
  rank := by
    classical
    have hcard : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ S) →
        (Finset.univ.filter p).card = cardSuppDef L S b := by
      intro p _ hp
      rw [Finset.filter_congr (q := (· ∈ S)) (fun i _ => hp i), ← finrank_card_mem_lem L S,
        ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (suppDef L S b)]
      rfl
    exact hcard _ (matrix_linear_iff_lem_778 L S b)

end

theorem matrix_linear_eq_lem_8694 : IsDetExistsPred16 := by
  intro n L hS hk hc
  obtain ⟨S, hdiag, hiff⟩ := hS
  haveI : Fact (MatrixLinearStruct234 L S) := ⟨⟨hdiag, hiff⟩⟩
  haveI : Fact ((matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) := ⟨hk⟩
  obtain ⟨b⟩ := RootPairing.nonempty_base (linIndepSuppDef L S)
  exact ⟨cardSuppDef L S b, matrixLinearDef_1326 L S b, rfl, matrix_linear_prop_lem_1766 L S b hc⟩

end PureShimura.MatrixLinearNs1452
