module
public import Proofs.Matrix.MatrixIdealEnnreal2

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249

attribute [local instance 2000] Pi.Function.module AuxStruct26.mod

def AuxNs165 {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance h_step_17365 {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (AuxNs165 ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance h_step_51463 : Module O (AuxNs165 ω W) where
  smul a w := aux_sym_47 W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change aux_sym_47 W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact aux_sym_324 w
  mul_smul a b w := by
    change aux_sym_47 W (Algebra.leftMulMatrix ω (a * b)) w =
      aux_sym_47 W (Algebra.leftMulMatrix ω a) (aux_sym_47 W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact aux_sym_10662 _ _ w
  smul_zero a := map_zero (aux_sym_47 W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (aux_sym_47 W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change aux_sym_47 W (Algebra.leftMulMatrix ω (a + b)) w =
      aux_sym_47 W (Algebra.leftMulMatrix ω a) w + aux_sym_47 W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact aux_eq_lem_4112 _ _ w
  zero_smul w := by
    change aux_sym_47 W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact aux_sym_2933 w

def aux_decl_679 (κ : Type) : (κ → AuxNs165 ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem aux_eq_lem_13880 (x : κ → AuxNs165 ω W) (k : κ) (d : D) : aux_decl_679 ω W κ x (k, d) = x k d :=
  rfl

theorem eq_of_matrix_lem_180 (t : Matrix κ' κ O) (x : κ → AuxNs165 ω W) :
    aux_decl_679 ω W κ' (aux_sym_47 (AuxNs165 ω W) t x) = aux_sym_47 W (aux_decl_305 ω t) (aux_decl_679 ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [aux_sym_9294, Fintype.sum_prod_type, aux_eq_lem_13880, aux_sym_9294]
  change (∑ i, (aux_sym_47 W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (aux_sym_9294 (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem matrix_eq_lem_124 (t : Matrix κ' κ ℤ) (x : κ → AuxNs165 ω W) :
    aux_sym_47 (AuxNs165 ω W) (toAuxStruct4 t : Matrix κ' κ O) x = aux_sym_47 (AuxNs165 ω W) t x := by
  funext k
  rw [aux_sym_9294, aux_sym_9294]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem matrix_eq_lem_146 [DecidableEq κ] (a : O) (x : κ → AuxNs165 ω W) :
    aux_decl_679 ω W κ (a • x) = aux_sym_47 W (aux_decl_305 ω (a • (1 : Matrix κ κ O))) (aux_decl_679 ω W κ x) := by
  rw [← eq_of_matrix_lem_180, aux_eq_lem_12521, aux_sym_324]

theorem eq_of_matrix_lem_49 (a : O) (t : Matrix κ' κ ℤ) (x : κ → AuxNs165 ω W) :
    a • aux_sym_47 (AuxNs165 ω W) t x = aux_sym_47 (AuxNs165 ω W) t (a • x) := by
  rw [← matrix_eq_lem_124, ← matrix_eq_lem_124]
  exact ((aux_sym_47 (AuxNs165 ω W) (toAuxStruct4 t : Matrix κ' κ O)).map_smul a x).symm

end aux_sym_9833.Field
