import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet202

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_5566
open Matrix

variable {n : ℕ} (L : MatrixSumStruct n)

theorem sum_eq_lem_209 (R : Type) [CommRing R] (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem aux_eq_lem_12334 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  ext k j; simp [sum_eq_lem_209, add_mul, Finset.sum_add_distrib]

theorem aux_eq_lem_12684 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  ext k j; simp [sum_eq_lem_209, Finset.mul_sum, mul_assoc]

theorem aux_eq_zero_lem_639 (x : Fin n → ℚ) : ad L ℚ x *ᵥ x = 0 := by
  funext k
  have h1 : (ad L ℚ x *ᵥ x) k = ∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    simp only [mulVec, dotProduct, sum_eq_lem_209, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j, ∑ i, x i * x j * (L.c i k j : ℚ)) = -∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.alt j i k]; push_cast; ring
  rw [h1, Pi.zero_apply]; linarith

theorem sum_lem_170 (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ)) =
      ∑ k, (L.c i k j : ℚ) • (L.c k).map (Int.cast : ℤ → ℚ) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h ⊢
  exact_mod_cast h

theorem aux_eq_lem_2301 (x y : Fin n → ℚ) :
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
  simp only [sum_lem_170, Finset.smul_sum, smul_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_eq_lem_209, mulVec, dotProduct, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply]; ring

theorem aux_eq_lem_14309 (x y z : Fin n → ℚ) : ad L ℚ (x + y) *ᵥ z = ad L ℚ x *ᵥ z + ad L ℚ y *ᵥ z := by
  rw [aux_eq_lem_12334, add_mulVec]

theorem aux_eq_lem_10081 (x y z : Fin n → ℚ) :
    ad L ℚ x *ᵥ (ad L ℚ y *ᵥ z) = ad L ℚ (ad L ℚ x *ᵥ y) *ᵥ z + ad L ℚ y *ᵥ (ad L ℚ x *ᵥ z) := by
  rw [← aux_eq_lem_2301, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel

def auxDef_5611 (_L : MatrixSumStruct n) : Type := Fin n → ℚ

instance : AddCommGroup (auxDef_5611 L) := inferInstanceAs (AddCommGroup (Fin n → ℚ))
instance : Module ℚ (auxDef_5611 L) := inferInstanceAs (Module ℚ (Fin n → ℚ))
instance : FiniteDimensional ℚ (auxDef_5611 L) := inferInstanceAs (FiniteDimensional ℚ (Fin n → ℚ))

instance : LieRing (auxDef_5611 L) where
  __ := (inferInstance : AddCommGroup (auxDef_5611 L))
  bracket x y := (ad L ℚ x *ᵥ y : Fin n → ℚ)
  add_lie x y z := aux_eq_lem_14309 L x y z
  lie_add x y z := mulVec_add (ad L ℚ x) (y : Fin n → ℚ) z
  lie_self x := aux_eq_zero_lem_639 L x
  leibniz_lie x y z := aux_eq_lem_10081 L x y z

instance : LieAlgebra ℚ (auxDef_5611 L) where
  lie_smul a x y := mulVec_smul (ad L ℚ x) a (y : Fin n → ℚ)

theorem aux_eq_lem_1392 (x y : auxDef_5611 L) : ⁅x, y⁆ = (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) := rfl

end aux_sym_6671.aux_sym_5566

namespace aux_sym_6671.aux_sym_5566
open Matrix

noncomputable section
variable {n : ℕ} (L : MatrixSumStruct n)

theorem aux_eq_lem_4590 (x v : auxDef_5611 L) :
    LieModule.toEnd ℚ (auxDef_5611 L) (auxDef_5611 L) x v = (ad L ℚ x *ᵥ (v : Fin n → ℚ) : Fin n → ℚ) := rfl

def auxDef_7699 : Module.Basis (Fin n) ℚ (auxDef_5611 L) := Pi.basisFun ℚ (Fin n)

theorem aux_eq_lem_2461 (j : Fin n) : (auxDef_7699 L j : Fin n → ℚ) = Pi.single j 1 :=
  Pi.basisFun_apply ℚ (Fin n) j

theorem aux_eq_lem_10334 (v : auxDef_5611 L) (i : Fin n) : (auxDef_7699 L).repr v i = (v : Fin n → ℚ) i :=
  Pi.basisFun_repr ℚ (Fin n) v i

theorem linear_map_eq_lem_38 (x : auxDef_5611 L) :
    LinearMap.toMatrix (auxDef_7699 L) (auxDef_7699 L) (LieModule.toEnd ℚ (auxDef_5611 L) (auxDef_5611 L) x) = ad L ℚ x := by
  ext i j
  rw [LinearMap.toMatrix_apply, aux_eq_lem_10334, aux_eq_lem_4590, aux_eq_lem_2461]
  simp [mulVec_single]

theorem trace_eq_lem_66 (x y : auxDef_5611 L) :
    killingForm ℚ (auxDef_5611 L) x y = (ad L ℚ x * ad L ℚ y).trace := by
  rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (auxDef_7699 L),
    LinearMap.toMatrix_comp (auxDef_7699 L) (auxDef_7699 L) (auxDef_7699 L), linear_map_eq_lem_38, linear_map_eq_lem_38]

theorem aux_eq_lem_8488 (R : Type) [CommRing R] (j : Fin n) :
    ad L R (Pi.single j 1) = (L.c j).map (Int.cast : ℤ → R) := by
  ext a b
  simp [sum_eq_lem_209, Pi.single_apply]

theorem trace_eq_lem_58 (i j : Fin n) :
    aux_sym_9261 L ℚ i j = ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map (Int.cast : ℤ → ℚ)).trace := by
  simp only [aux_sym_9261, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem aux_eq_lem_9747 (x : auxDef_5611 L) (j : Fin n) :
    killingForm ℚ (auxDef_5611 L) x (auxDef_7699 L j) = ((x : Fin n → ℚ) ᵥ* aux_sym_9261 L ℚ) j := by
  rw [trace_eq_lem_66]
  have : ad L ℚ (auxDef_7699 L j : Fin n → ℚ) = (L.c j).map (Int.cast : ℤ → ℚ) := by
    rw [aux_eq_lem_2461, aux_eq_lem_8488]
  rw [this]
  simp only [vecMul, dotProduct, trace_eq_lem_58]
  have hx : ad L ℚ x = ∑ i, (x : Fin n → ℚ) i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  rw [hx, Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace_smul]

instance h_step_5333 [Fact ((aux_sym_9261 L ℚ).det ≠ 0)] : LieAlgebra.IsKilling ℚ (auxDef_5611 L) := by
  constructor
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have aux_sym_6589 : (x : Fin n → ℚ) ᵥ* aux_sym_9261 L ℚ = 0 := by
    funext j
    rw [Pi.zero_apply, ← aux_eq_lem_9747]
    have h := hx (auxDef_7699 L j) (LieSubmodule.mem_top _)
    rwa [LieModule.traceForm_comm] at h
  have h0 : (x : Fin n → ℚ) = 0 := Matrix.eq_zero_of_vecMul_eq_zero (Fact.out) aux_sym_6589
  rw [LieSubmodule.mem_bot]
  exact h0

end
end aux_sym_6671.aux_sym_5566

namespace aux_sym_6671.aux_sym_5566
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixSumStruct n) (S : Set (Fin n))

structure AuxStruct229 : Prop where
  diag : ∀ i ∈ S, (L.c i).IsDiag
  iff : ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0

def sumDef_47 (j : Fin n) (x : Fin n → ℚ) : ℚ := ∑ i, x i * (L.c i j j : ℚ)

variable [Fact (AuxStruct229 L S)]

theorem aux_eq_zero_lem_1074 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) (i : Fin n) {j p : Fin n} (hpj : j ≠ p) :
    x i * (L.c i j p : ℚ) = 0 := by
  by_cases hi : i ∈ S
  · rw [((Fact.out : AuxStruct229 L S).diag i hi) hpj]; simp
  · rw [hx i hi, zero_mul]

theorem aux_eq_lem_7840 (x v : Fin n → ℚ) (hx : ∀ j ∉ S, x j = 0) :
    ad L ℚ x *ᵥ v = fun j => sumDef_47 L j x * v j := by
  funext j
  simp only [mulVec, dotProduct, sum_eq_lem_209, sumDef_47]
  rw [Finset.sum_eq_single j]
  · intro p _ hp
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [aux_eq_zero_lem_1074 L S hx i (Ne.symm hp), zero_mul]
  · simp

theorem aux_eq_zero_lem_1003 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {j : Fin n} (hj : j ∈ S) : sumDef_47 L j x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [((Fact.out : AuxStruct229 L S).iff j).1 hj i hi]; simp
  · rw [hx i hi, zero_mul]

theorem aux_eq_lem_6946 {i : Fin n} (j : Fin n) : sumDef_47 L j (Pi.single i 1) = L.c i j j := by
  simp [sumDef_47, Pi.single_apply]

def auxDef_13587 : LieSubalgebra ℚ (auxDef_5611 L) where
  carrier := {x | ∀ j ∉ S, (x : Fin n → ℚ) j = 0}
  add_mem' {x y} hx hy j hj := by
    show (x : Fin n → ℚ) j + (y : Fin n → ℚ) j = 0
    rw [hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' a x hx j hj := by
    show a * (x : Fin n → ℚ) j = 0
    rw [hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    have e := congrFun (aux_eq_lem_7840 L S x y hx) j
    refine e.trans ?_
    show sumDef_47 L j x * (y : Fin n → ℚ) j = 0
    rw [hy j hj, mul_zero]

theorem aux_iff_lem_1447 (x : auxDef_5611 L) : x ∈ auxDef_13587 L S ↔ ∀ j ∉ S, (x : Fin n → ℚ) j = 0 := Iff.rfl

theorem aux_mem_lem_1428 {i : Fin n} (hi : i ∈ S) : auxDef_7699 L i ∈ auxDef_13587 L S := by
  intro j hj
  rw [aux_eq_lem_2461, Pi.single_apply, if_neg (fun h : j = i => hj (by rw [h]; exact hi))]

theorem aux_eq_zero_lem_843 (x y : auxDef_5611 L) (hx : x ∈ auxDef_13587 L S) (hy : y ∈ auxDef_13587 L S) : ⁅x, y⁆ = 0 := by
  show (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) = 0
  funext j
  have e := congrFun (aux_eq_lem_7840 L S x y hx) j
  refine e.trans ?_
  show sumDef_47 L j x * (y : Fin n → ℚ) j = 0
  by_cases hj : j ∈ S
  · rw [aux_eq_zero_lem_1003 L S hx hj, zero_mul]
  · rw [hy j hj, mul_zero]

instance h_step_11274 : IsLieAbelian (auxDef_13587 L S) := by
  constructor
  intro x y
  apply Subtype.ext
  exact aux_eq_zero_lem_843 L S x y x.2 y.2

instance h_step_48046 : (auxDef_13587 L S).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    intro j hj
    have aux_sym_8036 : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : AuxStruct229 L S).iff j).2 h)
    push_neg at aux_sym_8036
    obtain ⟨i, hi, hc⟩ := aux_sym_8036
    have hm := aux_mem_lem_1428 L S hi
    have h1 : ⁅auxDef_7699 L i, x⁆ ∈ auxDef_13587 L S := by
      first
        | exact hx _ hm
        | (rw [← lie_skew]; exact neg_mem (hx _ hm))
    have h2 : (ad L ℚ (auxDef_7699 L i) *ᵥ (x : Fin n → ℚ)) j = 0 := h1 j hj
    have e := congrFun (aux_eq_lem_7840 L S (auxDef_7699 L i) x hm) j
    have h3 : sumDef_47 L j (auxDef_7699 L i) * (x : Fin n → ℚ) j = 0 := e.symm.trans h2
    have e2 : sumDef_47 L j (auxDef_7699 L i) = L.c i j j := by rw [aux_eq_lem_2461]; exact aux_eq_lem_6946 L j
    rw [e2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hc)

theorem aux_eq_lem_14758 (u v : auxDef_5611 L) (h : ∀ k, (u : Fin n → ℚ) k = (v : Fin n → ℚ) k) : u = v := funext h

theorem aux_eq_lem_3351 (x : auxDef_13587 L S) (v : auxDef_5611 L) (k : Fin n) :
    (LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x v : Fin n → ℚ) k = sumDef_47 L k (x : auxDef_5611 L) * (v : Fin n → ℚ) k :=
  congrFun (aux_eq_lem_7840 L S (x : auxDef_5611 L) v x.2) k

theorem aux_eq_zero_lem_823 (x : auxDef_13587 L S) (j : Fin n) :
    (LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x - sumDef_47 L j (x : auxDef_5611 L) • 1) (auxDef_7699 L j) = 0 := by
  apply aux_eq_lem_14758; intro k
  have e := aux_eq_lem_3351 L S x (auxDef_7699 L j) k
  have e2 : ((LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x - sumDef_47 L j (x : auxDef_5611 L) • 1) (auxDef_7699 L j) : Fin n → ℚ) k =
      (LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x (auxDef_7699 L j) : Fin n → ℚ) k -
        sumDef_47 L j (x : auxDef_5611 L) * (auxDef_7699 L j : Fin n → ℚ) k := rfl
  rw [e2, e, aux_eq_lem_2461]
  by_cases hk : k = j
  · subst hk; rw [sub_self]; rfl
  · simp [Pi.single_apply, hk]
    rfl

instance h_step_24972 : LieModule.IsTriangularizable ℚ (auxDef_13587 L S) (auxDef_5611 L) := by
  constructor
  intro x
  rw [eq_top_iff]
  intro v _
  rw [← (auxDef_7699 L).sum_repr v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (sumDef_47 L j (x : auxDef_5611 L)) ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one]; exact aux_eq_zero_lem_823 L S x j⟩

end
end aux_sym_6671.aux_sym_5566

namespace aux_sym_6671.aux_sym_5566
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixSumStruct n) (S : Set (Fin n)) [Fact (AuxStruct229 L S)]

theorem aux_lem_13719 (x : auxDef_13587 L S) (c : ℚ) (j : Fin n) (k : ℕ) (v : auxDef_5611 L) :
    (((LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x - c • 1) ^ k) v : Fin n → ℚ) j =
      (sumDef_47 L j (x : auxDef_5611 L) - c) ^ k * (v : Fin n → ℚ) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e2 : ((LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x - c • 1)
        (((LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x - c • 1) ^ k) v) : Fin n → ℚ) j =
        (LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x
          (((LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x - c • 1) ^ k) v) : Fin n → ℚ) j -
        c * ((((LieModule.toEnd ℚ (auxDef_13587 L S) (auxDef_5611 L) x - c • 1) ^ k) v : auxDef_5611 L) : Fin n → ℚ) j := rfl
    rw [e2, aux_eq_lem_3351, ih, pow_succ]
    ring

theorem aux_eq_lem_13044 (χ : auxDef_13587 L S → ℚ) (v : auxDef_5611 L) (aux_sym_6589 : v ∈ LieModule.genWeightSpace (auxDef_5611 L) χ)
    (j : Fin n) (hj : (v : Fin n → ℚ) j ≠ 0) (x : auxDef_13587 L S) : χ x = sumDef_47 L j (x : auxDef_5611 L) := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace _ _ _).1 aux_sym_6589 x
  have h := aux_lem_13719 L S x (χ x) j k v
  rw [hk] at h
  have h0 : (sumDef_47 L j (x : auxDef_5611 L) - χ x) ^ k * (v : Fin n → ℚ) j = 0 := h.symm
  by_contra aux_sym_8036
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 (Ne.symm aux_sym_8036))) hj) h0

end
end aux_sym_6671.aux_sym_5566

namespace aux_sym_6671.aux_sym_5566
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixSumStruct n) (S : Set (Fin n)) [Fact (AuxStruct229 L S)]

theorem aux_mem_lem_2728 (j : Fin n) :
    auxDef_7699 L j ∈ LieModule.genWeightSpace (auxDef_5611 L) (fun x : auxDef_13587 L S => sumDef_47 L j (x : auxDef_5611 L)) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  exact ⟨1, by rw [pow_one]; exact aux_eq_zero_lem_823 L S x j⟩

theorem aux_ne_zero_lem_775 (j : Fin n) : auxDef_7699 L j ≠ 0 := (auxDef_7699 L).ne_zero j

def aux_sym_1644 (j : Fin n) : LieModule.Weight ℚ (auxDef_13587 L S) (auxDef_5611 L) :=
  ⟨fun x => sumDef_47 L j (x : auxDef_5611 L), fun h => by
    have := aux_mem_lem_2728 L S j
    rw [h, LieSubmodule.mem_bot] at this
    exact aux_ne_zero_lem_775 L j this⟩

theorem aux_eq_lem_610 (j : Fin n) (x : auxDef_13587 L S) : aux_sym_1644 L S j x = sumDef_47 L j (x : auxDef_5611 L) := rfl

theorem aux_lem_20227 (j : Fin n) (hj : j ∉ S) : (aux_sym_1644 L S j).IsNonZero := by
  intro hz
  have aux_sym_8036 : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : AuxStruct229 L S).iff j).2 h)
  push_neg at aux_sym_8036
  obtain ⟨i, hi, hc⟩ := aux_sym_8036
  have h1 := congrFun hz ⟨auxDef_7699 L i, aux_mem_lem_1428 L S hi⟩
  have h2 : sumDef_47 L j (auxDef_7699 L i) = 0 := h1
  have e : sumDef_47 L j (auxDef_7699 L i) = L.c i j j := by rw [aux_eq_lem_2461]; exact aux_eq_lem_6946 L j
  rw [e] at h2
  exact hc (by exact_mod_cast h2)

theorem aux_sym_10788 (j : Fin n) (hj : j ∉ S) : aux_sym_1644 L S j ∈ (auxDef_13587 L S).root := by
  simpa [LieSubalgebra.root] using aux_lem_20227 L S j hj

theorem aux_eq_lem_11217 (ρ : LieModule.Weight ℚ (auxDef_13587 L S) (auxDef_5611 L)) (hρ : ρ.IsNonZero) :
    ∃ j, j ∉ S ∧ ∀ x, ρ x = sumDef_47 L j (x : auxDef_5611 L) := by
  have hex : ∃ v ∈ LieModule.genWeightSpace (auxDef_5611 L) ρ, v ≠ 0 := by
    by_contra h
    push_neg at h
    exact LieModule.Weight.genWeightSpace_ne_bot _ ρ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := hex
  have : ∃ j, (v : Fin n → ℚ) j ≠ 0 := by
    by_contra h
    push_neg at h
    exact aux_sym_10642 (funext h)
  obtain ⟨j, hj⟩ := this
  have hx := aux_eq_lem_13044 L S ρ v aux_sym_6589 j hj
  refine ⟨j, fun h_step_47315 => hρ ?_, hx⟩
  funext x
  rw [hx]
  exact aux_eq_zero_lem_1003 L S x.2 h_step_47315

theorem eq_of_det_lem_47 [Fact ((aux_sym_9261 L ℚ).det ≠ 0)] (i j : Fin n) (hi : i ∉ S)
    (hij : ∀ x : auxDef_13587 L S, sumDef_47 L i (x : auxDef_5611 L) = sumDef_47 L j (x : auxDef_5611 L)) : i = j := by
  have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (aux_sym_1644 L S i) (aux_lem_20227 L S i hi)
  have aux_sym_3 : auxDef_7699 L i ∈ LieAlgebra.rootSpace (auxDef_13587 L S) (aux_sym_1644 L S i) := aux_mem_lem_2728 L S i
  have aux_sym_4182 : auxDef_7699 L j ∈ LieAlgebra.rootSpace (auxDef_13587 L S) (aux_sym_1644 L S i) := by
    have := aux_mem_lem_2728 L S j
    have e : (fun x : auxDef_13587 L S => sumDef_47 L j (x : auxDef_5611 L)) = (aux_sym_1644 L S i : auxDef_13587 L S → ℚ) :=
      funext fun x => (hij x).symm
    rw [e] at this
    exact this
  have nz : (⟨auxDef_7699 L i, aux_sym_3⟩ : LieAlgebra.rootSpace (auxDef_13587 L S) (aux_sym_1644 L S i)) ≠ 0 := fun h =>
    aux_ne_zero_lem_775 L i (congrArg (fun w : LieAlgebra.rootSpace (auxDef_13587 L S) (aux_sym_1644 L S i) => (w : auxDef_5611 L)) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨auxDef_7699 L j, aux_sym_4182⟩
  have h3 : c * (auxDef_7699 L i : Fin n → ℚ) j = (auxDef_7699 L j : Fin n → ℚ) j :=
    congrArg (fun w : LieAlgebra.rootSpace (auxDef_13587 L S) (aux_sym_1644 L S i) => ((w : auxDef_5611 L) : Fin n → ℚ) j) hc
  rw [aux_eq_lem_2461, aux_eq_lem_2461] at h3
  by_contra aux_sym_8036
  simp [Pi.single_apply, Ne.symm aux_sym_8036] at h3

end
end aux_sym_6671.aux_sym_5566

namespace aux_sym_6671.aux_sym_5566
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixSumStruct n) (S : Set (Fin n)) [Fact (AuxStruct229 L S)] [Fact ((aux_sym_9261 L ℚ).det ≠ 0)]

abbrev auxDef_5510 := LieAlgebra.IsKilling.rootSystem (auxDef_13587 L S)

variable (b : (auxDef_5510 L S).Base)

theorem lin_indep_lem_50 : LinearIndependent ℚ (fun i : b.support => (auxDef_5510 L S).root i) := b.linearIndepOn_root

theorem aux_eq_zero_lem_1501 (χ : LieModule.Weight ℚ (auxDef_13587 L S) (auxDef_5611 L)) (hχ : ¬ χ.IsNonZero) :
    χ.toLinear = 0 :=
  LinearMap.ext fun x => by
    rw [LieModule.Weight.toLinear_apply]
    exact congrFun (not_not.1 hχ) x

theorem submodule_le_lem_23 : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : b.support => (auxDef_5510 L S).root i)) := by
  rw [← LieAlgebra.IsKilling.span_weight_eq_top (H := auxDef_13587 L S), Submodule.span_le]
  rintro _ ⟨χ, rfl⟩
  have aux_sym_446 : ∀ φ ∈ AddSubmonoid.closure ((auxDef_5510 L S).root '' ↑b.support),
      φ ∈ Submodule.span ℚ (Set.range (fun i : b.support => (auxDef_5510 L S).root i)) := by
    intro φ hφ
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℚ
      (Set.range (fun i : b.support => (auxDef_5510 L S).root i))).toAddSubmonoid)).2 ?_ hφ
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  by_cases hχ : χ.IsNonZero
  · have hm : χ ∈ (auxDef_13587 L S).root := by simpa [LieSubalgebra.root] using hχ
    have e : (auxDef_5510 L S).root ⟨χ, hm⟩ = χ.toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨χ, hm⟩ with h | h
    · rw [e] at h; exact aux_sym_446 _ h
    · rw [e] at h
      have := Submodule.neg_mem _ (aux_sym_446 _ h)
      rwa [neg_neg] at this
  · rw [SetLike.mem_coe, aux_eq_zero_lem_1501 L S χ hχ]
    exact Submodule.zero_mem _

def auxDef_6811 : Module.Basis b.support ℚ (Module.Dual ℚ (auxDef_13587 L S)) :=
  Module.Basis.mk (lin_indep_lem_50 L S b) (submodule_le_lem_23 L S b)

theorem aux_eq_lem_5540 (i : b.support) : auxDef_6811 L S b i = (auxDef_5510 L S).root i :=
  Module.Basis.mk_apply _ _ _

theorem aux_eq_lem_5053 (φ : Module.Dual ℚ (auxDef_13587 L S)) (hφ : φ ∈ AddSubmonoid.closure ((auxDef_5510 L S).root '' ↑b.support))
    (k : b.support) : ∃ m : ℕ, (auxDef_6811 L S b).repr φ k = m := by
  classical
  induction hφ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [← aux_eq_lem_5540 L S b ⟨i, hi⟩, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; ring⟩

theorem aux_sym_3770 (j : Fin n) :
    (∀ k, ∃ m : ℕ, (auxDef_6811 L S b).repr (aux_sym_1644 L S j).toLinear k = m) ∨
      (∀ k, ∃ m : ℕ, (auxDef_6811 L S b).repr (aux_sym_1644 L S j).toLinear k = -m) := by
  by_cases hj : j ∈ S
  · have h0 : (aux_sym_1644 L S j).toLinear = 0 := LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact aux_eq_zero_lem_1003 L S x.2 hj
    left
    intro k
    exact ⟨0, by rw [h0]; simp⟩
  · have e : (auxDef_5510 L S).root ⟨aux_sym_1644 L S j, aux_sym_10788 L S j hj⟩ = (aux_sym_1644 L S j).toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨aux_sym_1644 L S j, aux_sym_10788 L S j hj⟩ with h | h
    · rw [e] at h
      exact Or.inl (aux_eq_lem_5053 L S b _ h)
    · rw [e] at h
      right
      intro k
      obtain ⟨m, hm⟩ := aux_eq_lem_5053 L S b _ h k
      refine ⟨m, ?_⟩
      rw [map_neg, Finsupp.neg_apply] at hm
      linarith

end
end aux_sym_6671.aux_sym_5566

namespace aux_sym_6671.aux_sym_5566
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixSumStruct n) (S : Set (Fin n)) [Fact (AuxStruct229 L S)]

theorem aux_eq_lem_2929 {m : Fin n} (hm : m ∈ S) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    L.c m k k = L.c m i i + L.c m j j := by
  have hd := (Fact.out : AuxStruct229 L S).diag m hm
  have hj : (L.c m * L.c i - L.c i * L.c m) k j = (∑ p, L.c m p i • L.c p) k j := by rw [L.jac m i]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply] at hj
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  have e1 : ∑ p, L.c m k p * L.c i p j = L.c m k k * L.c i k j :=
    Finset.sum_eq_single k (fun p _ hp => by rw [hd (Ne.symm hp), zero_mul]) (by simp)
  have e2 : ∑ p, L.c i k p * L.c m p j = L.c i k j * L.c m j j :=
    Finset.sum_eq_single j (fun p _ hp => by rw [hd hp, mul_zero]) (by simp)
  have aux_sym_7858 : ∑ p, L.c m p i * L.c p k j = L.c m i i * L.c i k j :=
    Finset.sum_eq_single i (fun p _ hp => by rw [hd hp, zero_mul]) (by simp)
  rw [e1, e2, aux_sym_7858] at hj
  have h2 : L.c i k j * (L.c m k k - L.c m j j - L.c m i i) = 0 := by linear_combination hj
  have h3 := (mul_eq_zero.1 h2).resolve_left h
  linarith

theorem aux_eq_lem_6380 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    sumDef_47 L k x = sumDef_47 L i x + sumDef_47 L j x := by
  simp only [sumDef_47, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [aux_eq_lem_2929 L S hm h]; push_cast; ring
  · rw [hx m hm]; ring

def linearMapDef_53 [DecidablePred (· ∈ S)] : auxDef_13587 L S ≃ₗ[ℚ] ({i // i ∈ S} → ℚ) where
  toFun h i := ((h : auxDef_5611 L) : Fin n → ℚ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0 : Fin n → ℚ), fun j hj => by
    show (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]⟩
  left_inv h := by
    apply Subtype.ext
    apply aux_eq_lem_14758
    intro j
    show (if hj : j ∈ S then ((h : auxDef_5611 L) : Fin n → ℚ) j else 0) = ((h : auxDef_5611 L) : Fin n → ℚ) j
    split_ifs with hj
    · rfl
    · exact (h.2 j hj).symm
  right_inv v := by
    funext i
    show (if hj : i.1 ∈ S then v ⟨i.1, hj⟩ else 0) = v i
    rw [dif_pos i.2]

theorem finrank_finset_eq_lem [DecidablePred (· ∈ S)] :
    Module.finrank ℚ (auxDef_13587 L S) = (Finset.univ.filter (· ∈ S)).card := by
  rw [(linearMapDef_53 L S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end
end aux_sym_6671.aux_sym_5566

namespace aux_sym_6671.aux_sym_5566
open Matrix
noncomputable section
variable {n : ℕ} (L : MatrixSumStruct n) (S : Set (Fin n)) [Fact (AuxStruct229 L S)] [Fact ((aux_sym_9261 L ℚ).det ≠ 0)]
  (b : (auxDef_5510 L S).Base)

def cardDef_98 : ℕ := Fintype.card b.support

def auxDef_11862 : Fin (cardDef_98 L S b) ≃ b.support := (Fintype.equivFin b.support).symm

def auxDef_12183 (j : Fin n) (k : Fin (cardDef_98 L S b)) : ℤ :=
  ⌊(auxDef_6811 L S b).repr (aux_sym_1644 L S j).toLinear (auxDef_11862 L S b k)⌋

theorem aux_eq_lem_13494 (j : Fin n) (k : Fin (cardDef_98 L S b)) :
    (auxDef_12183 L S b j k : ℚ) = (auxDef_6811 L S b).repr (aux_sym_1644 L S j).toLinear (auxDef_11862 L S b k) := by
  rcases aux_sym_3770 L S b j with h | h
  · obtain ⟨m, hm⟩ := h (auxDef_11862 L S b k)
    rw [auxDef_12183, hm]
    simp
  · obtain ⟨m, hm⟩ := h (auxDef_11862 L S b k)
    have e : (-(m : ℚ)) = ((-(m : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [auxDef_12183, hm, e, Int.floor_intCast]

theorem aux_eq_lem_1305 (i j : Fin n) (h : auxDef_12183 L S b i = auxDef_12183 L S b j) :
    (aux_sym_1644 L S i).toLinear = (aux_sym_1644 L S j).toLinear := by
  apply (auxDef_6811 L S b).repr.injective
  ext k
  obtain ⟨k', rfl⟩ := (auxDef_11862 L S b).surjective k
  rw [← aux_eq_lem_13494, ← aux_eq_lem_13494, h]

theorem aux_iff_lem_343 (j : Fin n) : (aux_sym_1644 L S j).toLinear = 0 ↔ j ∈ S := by
  constructor
  · intro h
    refine ((Fact.out : AuxStruct229 L S).iff j).2 fun m hm => ?_
    have h1 := LinearMap.congr_fun h ⟨auxDef_7699 L m, aux_mem_lem_1428 L S hm⟩
    rw [LieModule.Weight.toLinear_apply] at h1
    have h2 : sumDef_47 L j (auxDef_7699 L m) = 0 := h1
    have e : sumDef_47 L j (auxDef_7699 L m) = L.c m j j := by rw [aux_eq_lem_2461]; exact aux_eq_lem_6946 L j
    rw [e] at h2
    exact_mod_cast h2
  · intro hj
    exact LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact aux_eq_zero_lem_1003 L S x.2 hj

theorem aux_iff_lem_1281 (j : Fin n) : auxDef_12183 L S b j = 0 ↔ j ∈ S := by
  rw [← aux_iff_lem_343 L S j]
  constructor
  · intro h
    apply (auxDef_6811 L S b).repr.injective
    ext k
    obtain ⟨k', rfl⟩ := (auxDef_11862 L S b).surjective k
    rw [← aux_eq_lem_13494, h]
    simp
  · intro h
    funext k
    have := aux_eq_lem_13494 L S b j k
    rw [h, map_zero, Finsupp.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this

def matrixSubmoduleLinearMapDef_4 : aux_sym_7836.AuxNs4060 n (cardDef_98 L S b) where
  L := L
  wt := auxDef_12183 L S b
  aux_sym_8744 i j k h := by
    funext k'
    have e : (aux_sym_1644 L S k).toLinear = (aux_sym_1644 L S i).toLinear + (aux_sym_1644 L S j).toLinear :=
      LinearMap.ext fun x => by
        rw [LinearMap.add_apply, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
          LieModule.Weight.toLinear_apply]
        exact aux_eq_lem_6380 L S x.2 h
    have := aux_eq_lem_13494 L S b k k'
    rw [e, map_add, Finsupp.add_apply, ← aux_eq_lem_13494, ← aux_eq_lem_13494] at this
    rw [Pi.add_apply]
    exact_mod_cast this
  one i j h aux_sym_8036 := by
    have hi : i ∉ S := fun hi => aux_sym_8036 ((aux_iff_lem_1281 L S b i).2 hi)
    refine eq_of_det_lem_47 L S i j hi fun x => ?_
    have := LinearMap.congr_fun (aux_eq_lem_1305 L S b i j h) x
    rw [LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply] at this
    exact this
  aux_sym_5874 i j h := by
    have hi : i ∈ S := (aux_iff_lem_1281 L S b i).1 h
    have hd := (Fact.out : AuxStruct229 L S).diag i hi
    rw [Submodule.mem_span_singleton]
    refine ⟨L.c i j j, ?_⟩
    funext a
    rw [aux_eq_lem_8488]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, Matrix.map_apply, Int.cast_id]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha, hd ha]

theorem aux_lem_23484 (hc : ∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) : Std (matrixSubmoduleLinearMapDef_4 L S b) where
  aux_sym_9261 := (Fact.out : (aux_sym_9261 L ℚ).det ≠ 0)
  aux_sym_8728 i hi := by
    have e : ad (matrixSubmoduleLinearMapDef_4 L S b).L ℤ (Pi.single i 1) = L.c i := by
      show ad L ℤ (Pi.single i 1) = L.c i
      rw [aux_eq_lem_8488]
      ext a c
      simp
    rw [e]
    rcases hc i with hd | h3
    · have h0 : L.c i = 0 := by
        ext a c
        rw [Matrix.zero_apply]
        by_cases hac : a = c
        · subst hac
          by_contra aux_sym_8036
          apply hi
          have hg := (matrixSubmoduleLinearMapDef_4 L S b).aux_sym_8744 i a a aux_sym_8036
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
    · set ρ := auxDef_11862 L S b k with hρ
      have hnz : (ρ.1.1).IsNonZero := (Finset.mem_filter.1 ρ.1.2).2
      obtain ⟨j, _, hj⟩ := aux_eq_lem_11217 L S ρ.1.1 hnz
      refine ⟨j, ?_⟩
      have e : (aux_sym_1644 L S j).toLinear = auxDef_6811 L S b ρ := by
        rw [aux_eq_lem_5540]
        exact LinearMap.ext fun x => by
          rw [LieModule.Weight.toLinear_apply]
          exact (hj x).symm
      funext k'
      have := aux_eq_lem_13494 L S b j k'
      rw [e, Module.Basis.repr_self, Finsupp.single_apply] at this
      show auxDef_12183 L S b j k' = (Pi.single k (1 : ℤ) : Fin (cardDef_98 L S b) → ℤ) k'
      rw [Pi.single_apply]
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at this
        rw [if_pos rfl]
        exact_mod_cast this
      · rw [if_neg (fun h => hk ((auxDef_11862 L S b).injective h).symm)] at this
        rw [if_neg hk]
        exact_mod_cast this
    · rcases aux_sym_3770 L S b i with h | h
      · left
        intro k
        obtain ⟨m, hm⟩ := h (auxDef_11862 L S b k)
        have h2 : (auxDef_12183 L S b i k : ℚ) = m := (aux_eq_lem_13494 L S b i k).trans hm
        have h3 : (0 : ℚ) ≤ auxDef_12183 L S b i k := h2 ▸ Nat.cast_nonneg m
        show (0 : ℤ) ≤ auxDef_12183 L S b i k
        exact_mod_cast h3
      · right
        intro k
        obtain ⟨m, hm⟩ := h (auxDef_11862 L S b k)
        have h2 : (auxDef_12183 L S b i k : ℚ) = -m := (aux_eq_lem_13494 L S b i k).trans hm
        have h3 : (auxDef_12183 L S b i k : ℚ) ≤ 0 := by rw [h2]; exact neg_nonpos.2 (Nat.cast_nonneg m)
        show auxDef_12183 L S b i k ≤ (0 : ℤ)
        exact_mod_cast h3
  rank := by
    classical
    have hcard : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ S) →
        (Finset.univ.filter p).card = cardDef_98 L S b := by
      intro p _ hp
      rw [Finset.filter_congr (q := (· ∈ S)) (fun i _ => hp i), ← finrank_finset_eq_lem L S,
        ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (auxDef_6811 L S b)]
      rfl
    exact hcard _ (aux_iff_lem_1281 L S b)

end

theorem aux_lem_20429 : detDef_9 := by
  intro n L hS hk hc
  obtain ⟨S, hdiag, hiff⟩ := hS
  haveI : Fact (AuxStruct229 L S) := ⟨⟨hdiag, hiff⟩⟩
  haveI : Fact ((aux_sym_9261 L ℚ).det ≠ 0) := ⟨hk⟩
  obtain ⟨b⟩ := RootPairing.nonempty_base (auxDef_5510 L S)
  exact ⟨cardDef_98 L S b, matrixSubmoduleLinearMapDef_4 L S b, rfl, aux_lem_23484 L S b hc⟩

end aux_sym_6671.aux_sym_5566
